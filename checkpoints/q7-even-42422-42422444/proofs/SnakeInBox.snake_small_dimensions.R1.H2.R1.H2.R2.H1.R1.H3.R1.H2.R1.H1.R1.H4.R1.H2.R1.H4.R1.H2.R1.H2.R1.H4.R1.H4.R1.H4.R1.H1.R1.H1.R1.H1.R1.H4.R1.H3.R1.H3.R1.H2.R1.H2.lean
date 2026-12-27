import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s38106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125354795368459) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 100067102130230) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035271) (lf 112162669314124) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 936825693676273676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 110511187435657) (lf 112162669420620) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981531652230) (lf 126454307094630) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 954875279242330188) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 1044923084546768918) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 119855223881739) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1053968763756265512) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060294) (lf 125352782200932) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3359031) (lf 122056528658464) (lf 3359031) (lf 3359031))) (node (node (lf 13745439023113) (lf 8043600154838469885976) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564857) (lf 1053968768185483366) (lf 1564857) (lf 1564857)) (node (lf 195719848542276) (lf 7674638242969750470664) (lf 195719848542276) (lf 195719848542276)) (node (lf 3441003) (lf 972874282441408560) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597573) (lf 100059182333963) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 1053942378832674870) (lf 2214797329) (lf 2214797329)) (node (lf 58829979623499) (lf 125356808732772) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 7969669061156398088212) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206973497100812292) (lf 12483387512) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102815948431523) (lf 126455380754472) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912791199888) (lf 1053954470507790412) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 126452293746699) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 100067101769782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426767385) (lf 5903624711100845686792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 828759099465662500) (lf 3211591) (lf 3211591))) (node (node (lf 101715094462601) (lf 7527172385566955733016) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235342531) (lf 102266796179510) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 972852292208853000) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375481) (lf 972886383511928902) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 116559775957003) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1026930676673052744) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 918844282663174216) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 999890386673778708) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 1026932871938015243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 128655343566888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 8634112170965712289876) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))) (node (node (lf 5704425477) (lf 102265051611160) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 1026930677746794568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 7969669054559328321544) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244369) (lf 7305703377987562766374) (lf 3244369) (lf 3244369))) (node (node (lf 7969822190145161576584) (lf 8634031073187070640152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 954863185017077814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 6124985642184786214924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539327) (lf 1044953873557159998) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 11543830654) (lf 319495) (lf 319495)) (node (lf 125355869642914) (lf 1053958871507091540) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758972044) (lf 1026930674257133640) (lf 13758972044) (lf 13758972044)) (node (lf 206716307161176) (lf 972858889278619668) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302663) (lf 116557561593940) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 112157702848552) (lf 11879702699) (lf 11879702699)) (node (lf 14967054547) (lf 1035947768579670106) (lf 14967054547) (lf 14967054547)) (node (lf 3457321) (lf 792721499911225376) (lf 3457321) (lf 3457321))) (node (node (lf 30238650343447) (lf 1053925882802274328) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 1035944474071318612) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 7969732104954111623176) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 7674737338654227218470) (lf 3440993) (lf 3440993))) (node (node (lf 8043492070650799079562) (lf 83570937692184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15503777987) (lf 918844287629230152) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098570) (lf 6493974566855176880140) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1053925885017407512) (lf 1044949476047454278) (lf 1053925885017407512) (lf 1053925885017407512))))) (node (node (node (node (lf 155655) (lf 128653330300939) (lf 155655) (lf 155655)) (node (lf 10805829783) (lf 116559776546900) (lf 10805829783) (lf 10805829783)) (node (lf 128106595147913) (lf 1053958873520357460) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324303) (lf 7969885229540465754124) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900803497552822404) (lf 119859250413575) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786663433) (lf 128653330415722) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 8634058123372137234508) (lf 7583965263) (lf 7583965263)) (node (lf 3260681) (lf 7969741119849947774998) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 125351842578439) (lf 11879456909) (lf 11879456909)) (node (lf 450611) (lf 128650377510952) (lf 450611) (lf 450611)) (node (lf 1108007568620961942) (lf 126451891175526) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162431) (lf 8781541979780278698016) (lf 3162431) (lf 3162431))) (node (node (lf 48929945346057) (lf 819738703118647320) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416589985) (lf 128654404092010) (lf 12416589985) (lf 12416589985)) (node (lf 128108474425509) (lf 891813890416492552) (lf 128108474425509) (lf 128108474425509)) (node (lf 3285391) (lf 1044953872617635888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 116557292929064) (lf 1204363) (lf 1204363)) (node (lf 10805829785) (lf 109963646304328) (lf 10805829785) (lf 10805829785)) (node (lf 113813212455107) (lf 126456320360550) (lf 113813212455107) (lf 113813212455107)) (node (lf 1657386792661942320) (lf 720657308803399700) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 86321394720901) (lf 954873077803057159) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361715875) (lf 11543756840) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 112158642667596) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 936831191234412566) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 128650914381835) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 112162669690956) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307448473) (lf 828743704423596040) (lf 119311307448473) (lf 119311307448473)) (node (lf 3342663) (lf 1044931881579446308) (lf 3342663) (lf 3342663))) (node (node (lf 119307817394325) (lf 900803495874592792) (lf 119307817394325) (lf 119307817394325)) (node (lf 46734143692867) (lf 8633977046484216512566) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777095) (lf 1044943974328483848) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473785) (lf 127556906319946) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630683653) (lf 125355869110283) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 109961632743496) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8486457146985404858440) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 792714902841458708) (lf 2023543) (lf 2023543))) (node (node (lf 385055) (lf 1053954470104891403) (lf 385055) (lf 385055)) (node (lf 96768634421388) (lf 918844280247222312) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 1053958868554301524) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 6125057710773940551712) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670547) (lf 1035913686403563544) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 109962706485320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070927) (lf 6125039683181291503624) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597))) (node (node (lf 10404368998033136959498) (lf 981868289167409176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027628456416746422278) (lf 981884782781349942) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266164902) (lf 7010429357724455305228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 112159246352395) (lf 127556636950596) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1026940572277702746) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 1035937873511891016) (lf 5436465223) (lf 5436465223)) (node (lf 210015244697662) (lf 8781541973183208931348) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1695903) (lf 116557293273172) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1053958868151468072) (lf 11745452199) (lf 11745452199)) (node (lf 16577716441) (lf 1053962167626055770) (lf 16577716441) (lf 16577716441)) (node (lf 3260715) (lf 891813892027105312) (lf 3260715) (lf 3260715))) (node (node (lf 10256632915856673923078) (lf 102266125352984) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1432213954964602910) (lf 116559776301140) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15504023779) (lf 7305658325498614562824) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 1044953871946547238) (lf 3375461) (lf 3375461))) (node (node (lf 88521223397517) (lf 100066027552808) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 1035937877941076040) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 1044926382410612748) (lf 131407411962027) (lf 131407411962027)) (node (lf 83572212826136) (lf 999913480042184778) (lf 83572212826136) (lf 83572212826136))))) (node (node (node (node (lf 286739) (lf 10470121584) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 128654404452458) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906121) (lf 1026940574290968666) (lf 128107668906121) (lf 128107668906121)) (node (lf 110621361578709332299202606) (lf 1044953870201716748) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 221195) (lf 126456320548966) (lf 221195) (lf 221195)) (node (lf 1333091880732508168) (lf 10470015096) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436448785) (lf 8634103159368411021388) (lf 5436448785) (lf 5436448785)) (node (lf 3195149) (lf 7674638250666331865110) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 1053968763756265483) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 8456634408) (lf 12550824099) (lf 12550824099)) (node (lf 8120901717) (lf 128651317084266) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1044953871543894048) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 954865385785163800) (lf 48930482233353) (lf 48930482233353)) (node (lf 104465954111648) (lf 11543756912) (lf 104465954111648) (lf 104465954111648)) (node (lf 15369781412) (lf 127555697967112) (lf 15369781412) (lf 15369781412)) (node (lf 3441009) (lf 122058542874686) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 9060679720) (lf 1597587) (lf 1597587)) (node (lf 10805780625) (lf 125356809093220) (lf 10805780625) (lf 10805780625)) (node (lf 129206375243971) (lf 128655343730794) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 999887088138846228) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 1035937874518523976) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 100063611633704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1745107) (lf 8634058127770183745620) (lf 1745107) (lf 1745107)) (node (lf 3162391) (lf 8781541974282720559126) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 9060679792) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 126456320852070) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619183690) (lf 7969660047360073564168) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244363) (lf 936838887815807012) (lf 3244363) (lf 3244363))) (node (node (lf 101715631349897) (lf 8043699234030272217112) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412161093) (lf 8633995060882726027318) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1044949471886704648) (lf 128108608413863) (lf 128108608413863)) (node (lf 3219847) (lf 1071975470918910040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 128654404042763) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1026932875696308300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 954873080621727816) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8523800679) (lf 936849887495585812) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 112159246712908) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 109958679560232) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 116556689178708) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293473) (lf 6494001599448057430048) (lf 3293473) (lf 3293473))) (node (node (lf 117108525670533) (lf 85772108546072) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 1026932876770050124) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623041104) (lf 7305631303900850290696) (lf 23623041104) (lf 23623041104)) (node (lf 3359067) (lf 936849888703545382) (lf 3359067) (lf 3359067))) (node (node (lf 102814874558611) (lf 1026904285441196056) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106338197510) (lf 1035927977907241014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249700) (lf 7674512144379207122956) (lf 15638249700) (lf 15638249700)) (node (lf 83572212170776) (lf 972891874627551300) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 22541666230281) (lf 100064618807350) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553286) (lf 119857237393498) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1053952272424058952) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 8781587009179482718228) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 1035947767908483083) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 1053962166686400552) (lf 16040452263) (lf 16040452263)) (node (lf 16577667223) (lf 119855224127578) (lf 16577667223) (lf 16577667223)) (node (lf 3211569) (lf 1071957877122252832) (lf 3211569) (lf 3211569))) (node (node (lf 100615985504407) (lf 981879286968041496) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325087) (lf 119858311069786) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 1044926382142177288) (lf 15772475619) (lf 15772475619)) (node (lf 3506533) (lf 122058140155952) (lf 3506533) (lf 3506533))) (node (node (lf 87971467575444) (lf 116558702215208) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535120453641) (lf 109963646058568) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139946) (lf 7969786150348663422988) (lf 130857656139946) (lf 130857656139946)) (node (lf 12483526791) (lf 1044953874765119568) (lf 12483526791) (lf 12483526791))))) (node (node (node (node (lf 1106053) (lf 10470088830) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 918834390011314230) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874296258696) (lf 119859250659418) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407344877742) (lf 6493929535256949604372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 12483354736) (lf 1269899) (lf 1269899)) (node (lf 1342130966160039946) (lf 112161729380392) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 114912724066449) (lf 8634112166567665778764) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326221) (lf 936849887629803542) (lf 3326221) (lf 3326221))) (node (node (lf 7674638256168252833928) (lf 126452897874022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 303125) (lf 954863188104085558) (lf 303125) (lf 303125)) (node (lf 66526426865689) (lf 630578719186059272) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 101715094462613) (lf 1053944577587494936) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033746499) (lf 954865387798429750) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 7674701293364533772296) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359091) (lf 114361557975108) (lf 3359091) (lf 3359091)))) (node (node (node (lf 872488965) (lf 109962706608200) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 12483526776) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 7822338331533634011208) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 6493992585651732906004) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112711552835717) (lf 109960491892808) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 116560715481128) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 8634103163766457532500) (lf 1794259) (lf 1794259)) (node (lf 3293463) (lf 1044953870872805398) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 8456699915) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 12483657854) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 828744803935240200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440973) (lf 1071978768111616036) (lf 3440973) (lf 3440973))) (node (node (lf 6789122479188201341064) (lf 918817894920978456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 46734412128261) (lf 8486457137089800208438) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408255) (lf 936853181466968126) (lf 3408255) (lf 3408255)))) (node (node (node (lf 738671712145571973) (lf 11543863408) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 6778331173) (lf 112160655999052) (lf 6778331173) (lf 6778331173)) (node (lf 114912724082829) (lf 981894678385999944) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 1071957876316946452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 1035944471588290644) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 981896874993221672) (lf 7449468971) (lf 7449468971)) (node (lf 118761551708308) (lf 1026940569324912730) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260711) (lf 1044926383752790048) (lf 3260711) (lf 3260711))) (node (node (lf 954846693886673028) (lf 918817891967893528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104466155454618) (lf 112161729740876) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 1071957877524906022) (lf 3490139) (lf 3490139))) (node (node (lf 120407194820755) (lf 1035911484695953432) (lf 120407194820755) (lf 120407194820755)) (node (lf 13893181639) (lf 1053942376819408950) (lf 13893181639) (lf 13893181639)) (node (lf 15638233288) (lf 8781316788803793485836) (lf 15638233288) (lf 15638233288)) (node (lf 954846692946640920) (lf 122060286918724) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 79791760605864921497911300) (lf 100064014286859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 125354795466852) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 8412670172889455689804) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 119855828107354) (lf 2214731785) (lf 2214731785)) (node (lf 62125695639569) (lf 1053967664244621352) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577716423) (lf 1053967664647323748) (lf 16577716423) (lf 16577716423)) (node (lf 3391797) (lf 1044939577892519968) (lf 3391797) (lf 3391797))) (node (node (lf 12282224791) (lf 94568201519128) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 1053967668673855588) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442787) (lf 828759097586614280) (lf 15772442787) (lf 15772442787)) (node (lf 3424615) (lf 7969849220534656024624) (lf 3424615) (lf 3424615))) (node (node (lf 1302559) (lf 128653330300968) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1035940076964331596) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999)) (node (lf 109961632350219) (lf 127558248759384) (lf 109961632350219) (lf 109961632350219)))))) (node (node (node (node (node (lf 155653) (lf 126454307283046) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 12483657884) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614601) (lf 981901279482298452) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 972854491232108556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 684626317392527492) (lf 116560715481095) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 126454307160166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 954875279644983372) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 119856096591962) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 126451354222632) (lf 11879686289) (lf 11879686289)) (node (lf 999917878626533526) (lf 125352782266468) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3408183) (lf 1071944679626932256) (lf 3408183) (lf 3408183))) (node (node (lf 48929945346069) (lf 8486322012608304431128) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819243169) (lf 126455380836454) (lf 12819243169) (lf 12819243169)) (node (lf 195719848542244) (lf 7969786148149640167432) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457387) (lf 7674737344151785357360) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204359) (lf 12483354664) (lf 1204359) (lf 1204359)) (node (lf 1297054836638023696) (lf 100066028027958) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 99739700883462732043010058) (lf 125356808798308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 1044917586854330388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797105876965343236) (lf 12483354750) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129204227498147) (lf 128654404042792) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912791167120) (lf 1053954471044661324) (lf 114912791167120) (lf 114912791167120)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455))) (node (node (lf 5570224147) (lf 126453166358630) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578646) (lf 100067101835318) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 6051198663690790535176) (lf 14564368585) (lf 14564368585)) (node (lf 3227975) (lf 7305703376888051138596) (lf 3227975) (lf 3227975))) (node (node (lf 119307280507017) (lf 7822320290746845429784) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161633475) (lf 7822320307239519846454) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 127552476184584) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408249) (lf 127556637884486) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 119858310889479) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 1035937875927810120) (lf 12013838499) (lf 12013838499)) (node (lf 8634058123378647646346) (lf 918844283200045128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 1044926382947483668) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 1035940071326973963) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470564) (lf 12483166248) (lf 96768634470564) (lf 96768634470564)) (node (lf 1744981) (lf 1035944470044786772) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 936849887898239002) (lf 3244315) (lf 3244315))) (node (node (lf 10182981044251920580612) (lf 900805697582202904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1035937877001551944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060489244826) (lf 1044917586049024008) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342673) (lf 7453277330577507614758) (lf 3342673) (lf 3342673))) (node (node (lf 7969822190145161560200) (lf 954846691403137048) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 8486484158687564480566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 6272559594774731063308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 10470121479) (lf 8781623061066245931070) (lf 10470121479) (lf 10470121479)))) (node (node (node (lf 581639) (lf 11543756811) (lf 581639) (lf 581639)) (node (lf 125355399856260) (lf 116558702444628) (lf 125355399856260) (lf 125355399856260)) (node (lf 13960323212) (lf 1026930674659786824) (lf 13960323212) (lf 13960323212)) (node (lf 25233924184) (lf 1071938082557165588) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433735) (lf 116557293224020) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 112158239719464) (lf 11879702695) (lf 11879702695)) (node (lf 14564352199) (lf 1035947769116541018) (lf 14564352199) (lf 14564352199)) (node (lf 3162411) (lf 7305703374689027883040) (lf 3162411) (lf 3162411))) (node (node (lf 84022336846697872777953286) (lf 83570400231448) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672815) (lf 1053958872580833364) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181492323) (lf 1044925282630533128) (lf 7181492323) (lf 7181492323)) (node (lf 3473761) (lf 7674755353052736733222) (lf 3473761) (lf 3473761))) (node (node (lf 8043618172539944263818) (lf 83571340345368) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15503843527) (lf 954873084648259656) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545429098538) (lf 7305631306099873546252) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 83571944325144) (lf 1044953874094030918) (lf 83571944325144) (lf 83571944325144))))) (node (node (node (node (lf 155659) (lf 128653330571370) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 119858311430234) (lf 12819112095) (lf 12819112095)) (node (lf 128107668971721) (lf 116560715710548) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438324271) (lf 8781541968785162420236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 900803498022609030) (lf 119859250413579) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786647049) (lf 128653330464874) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448841) (lf 981896876469731404) (lf 5436448841) (lf 5436448841)) (node (lf 3293449) (lf 1044926383081701398) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 125351842578443) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 128650914381864) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568218308758) (lf 126452293828710) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211583) (lf 7969930276531855818784) (lf 3211583) (lf 3211583))) (node (node (lf 18143619751945) (lf 819738703521300504) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515697) (lf 128654404157546) (lf 1515697) (lf 1515697)) (node (lf 15571132642) (lf 936849886690279432) (lf 15571132642) (lf 15571132642)) (node (lf 3309935) (lf 8781623053369664536624) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 126453166161960) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 112162669559884) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410416455883) (lf 126456320426086) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723467824) (lf 7305631310497920057364) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 95117487743109) (lf 954873081225707592) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 1026920777309929512) (lf 129205167055019) (lf 129205167055019)) (node (lf 5704933443) (lf 112158642733132) (lf 5704933443) (lf 5704933443)) (node (lf 3227925) (lf 1071939182068793366) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 128652189565034) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 116560716202068) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311240331416) (lf 666607516205088776) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490121) (lf 972878685588357156) (lf 3490121) (lf 3490121))) (node (node (lf 101715094446217) (lf 900803496411463704) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530236715075) (lf 900819988549009462) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777063) (lf 7674755336560062316552) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506553) (lf 972891881070067792) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630814725) (lf 126455380754443) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 109961632792648) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 8634031099575349706824) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7305703368091958116372) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 1053954472319729740) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1053958869091172436) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211553) (lf 6493992592248802672672) (lf 3211553) (lf 3211553))) (node (node (lf 86321931657349) (lf 1053928084913078296) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 109962706534472) (lf 12416639129) (lf 12416639129)) (node (lf 14967070879) (lf 6493974564656153624584) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 101166210383910) (lf 3473749) (lf 3473749))) (node (node (lf 87421711769747) (lf 981868289704280088) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217785703672605851654) (lf 1026920778115612726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 666609715228344332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 126452897726475) (lf 1071965570347876420) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1035947771532460122) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1035937873914544200) (lf 7449747535) (lf 7449747535)) (node (lf 210015244632126) (lf 7674755343157132083220) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1695919) (lf 116556688949259) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 116555749425192) (lf 12819226795) (lf 12819226795)) (node (lf 14967054487) (lf 1053962168028708954) (lf 14967054487) (lf 14967054487)) (node (lf 3309867) (lf 972878685319921696) (lf 3309867) (lf 3309867))) (node (node (lf 10256632915856606773254) (lf 900814493675225112) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719070564040734) (lf 1026940573351444570) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 7453232278088559411208) (lf 15772459235) (lf 15772459235)) (node (lf 3391845) (lf 1071984265803972646) (lf 3391845) (lf 3391845))) (node (node (lf 86322065875085) (lf 12483526696) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1053952276450590792) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 7010555458514021908492) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571944439832) (lf 1044949476315889738) (lf 83571944439832) (lf 83571944439832))))) (node (node (node (node (lf 548883) (lf 10470088824) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 11544002672) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766045382) (lf 1035947773545726042) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407411994831) (lf 127558248136716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 126456320278539) (lf 352267) (lf 352267)) (node (lf 1333091880732491784) (lf 100067101294632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7583965257) (lf 1026932872743518284) (lf 7583965257) (lf 7583965257)) (node (lf 3244301) (lf 7969786155846221561878) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 1053968765970890854) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 8456699944) (lf 12550824083) (lf 12550824083)) (node (lf 5973385241) (lf 128651317149802) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8781623044573571514400) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454868) (lf 981886983549435928) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1597507) (lf 11543756920) (lf 1597507) (lf 1597507)) (node (lf 15571132580) (lf 1071957875511640072) (lf 15571132580) (lf 15571132580)) (node (lf 3457393) (lf 127556101013566) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 8456044555) (lf 1597603) (lf 1597603)) (node (lf 725166411895472272) (lf 126456320720998) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314784459) (lf 12483231856) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 1044923084412551188) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 109960223391816) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 100064014286888) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14698586323) (lf 981901274516242516) (lf 14698586323) (lf 14698586323)) (node (lf 3211543) (lf 8781559988681230073878) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 8053981195) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 128655344107626) (lf 105015642841255) (lf 105015642841255)) (node (lf 190221619183642) (lf 1044916486537379848) (lf 190221619183642) (lf 190221619183642)) (node (lf 3342667) (lf 7674755351953225105444) (lf 3342667) (lf 3342667))) (node (node (lf 119307817394313) (lf 8412634115505134338072) (lf 119307817394313) (lf 119307817394313)) (node (lf 55530505183301) (lf 918834387058524214) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 8781587002582412951560) (lf 131407143526599) (lf 131407143526599)) (node (lf 3416479) (lf 15571075256) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 11543642119) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1035940074951065676) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 8634058121173113978952) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523800631) (lf 972878684514615316) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 112158239719435) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 109959216431144) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 116556689244244) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162407) (lf 828753601639006240) (lf 3162407) (lf 3162407))) (node (node (lf 702645114753925252) (lf 94568200863768) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911211163) (lf 1035940076024807500) (lf 105015911211163) (lf 105015911211163)) (node (lf 23623041056) (lf 7674566185375712411656) (lf 23623041056) (lf 23623041056)) (node (lf 3391835) (lf 972878685722574886) (lf 3391835) (lf 3391835))) (node (node (lf 120407060603027) (lf 1026904285978066968) (lf 120407060603027) (lf 120407060603027)) (node (lf 113812943986883) (lf 1035927978309894198) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108541542600) (lf 7969660049559096819724) (lf 128108541542600) (lf 128108541542600)) (node (lf 819738704125280280) (lf 122059749982276) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 40134926082057) (lf 100063611633675) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 119857237442650) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 109959216758856) (lf 14027448523) (lf 14027448523)) (node (lf 3227907) (lf 1044953870738587668) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 1035947770391609434) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 119854284357672) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 8634112179761805312100) (lf 14967005383) (lf 14967005383)) (node (lf 3244337) (lf 855771894694527008) (lf 3244337) (lf 3244337))) (node (node (lf 10671562903) (lf 1026915283241828376) (lf 10671562903) (lf 10671562903)) (node (lf 12819292335) (lf 119858311135322) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 8781397851398063046664) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 127555698294832) (lf 3539301) (lf 3539301))) (node (node (lf 87971467575436) (lf 119857237147688) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964745) (lf 954875283671515212) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857655943338) (lf 1044931879968833548) (lf 130857655943338) (lf 130857655943338)) (node (lf 12483526667) (lf 8781623070961850581072) (lf 12483526667) (lf 12483526667))))) (node (node (node (node (lf 1138821) (lf 10470014987) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 954863187030343734) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 119859250708570) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1076488969238724782) (lf 828744804740546580) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1400971) (lf 12483166219) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 116559775957032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912791199944) (lf 1035940071998275660) (lf 114912791199944) (lf 114912791199944)) (node (lf 3162383) (lf 972878684648833046) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 126451891093515) (lf 1204243) (lf 1204243)) (node (lf 169328146415636) (lf 981884785868357686) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120901705) (lf 7305541231908302716936) (lf 8120901705) (lf 8120901705)) (node (lf 3260741) (lf 7305658340891777351716) (lf 3260741) (lf 3260741))) (node (node (lf 119307280507029) (lf 102264782848024) (lf 119307280507029) (lf 119307280507029)) (node (lf 6644359235) (lf 1035930181091246134) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1044939576281907208) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 118759604551748) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409359877) (lf 112161729380359) (lf 1409359877) (lf 1409359877)) (node (lf 3422855203) (lf 12483526782) (lf 3422855203) (lf 3422855203)) (node (lf 129207314768067) (lf 8043699260418551283784) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 1044925283435839508) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 109960223506504) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 119859250413608) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1026937270790029396) (lf 1728707) (lf 1728707)) (node (lf 3326231) (lf 8781623039076013375510) (lf 3326231) (lf 3326231))) (node (node (lf 1677893651) (lf 9329164408) (lf 1677893651) (lf 1677893651)) (node (lf 135802505322647) (lf 918844286689706056) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 675614715459846152) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457357) (lf 1071984265669754916) (lf 3457357) (lf 3457357))) (node (node (lf 7969714099905612644488) (lf 918817895323631640) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 55530505150469) (lf 8634031089679745056822) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441023) (lf 7674737351848366751806) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1105927) (lf 11543830648) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 112160656048204) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960323274) (lf 8486529204579442917448) (lf 13960323274) (lf 13960323274)) (node (lf 2023607) (lf 1044939577087213588) (lf 2023607) (lf 2023607))) (node (node (lf 1302667) (lf 1035944469373550603) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708308) (lf 1026940569861783642) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309863) (lf 8781397864592202580000) (lf 3309863) (lf 3309863))) (node (node (lf 954848892909928580) (lf 954846689523728408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155389082) (lf 112161729790028) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 1044939578295173158) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 1035911485232824344) (lf 120409073901723) (lf 120409073901723)) (node (lf 127007486189767) (lf 100063612108854) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 8781325796003048243212) (lf 1925227) (lf 1925227)) (node (lf 981868290710913048) (lf 127557845057604) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 79791760605869320014209030) (lf 109963646132296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 819750800901554310) (lf 125354795532388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 8486457149184428113996) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023))) (node (node (lf 3288473609) (lf 119854821228555) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842846736) (lf 125351842578472) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14966907031) (lf 1053967665184194660) (lf 14966907031) (lf 14966907031)) (node (lf 3473717) (lf 891800691847757856) (lf 3473717) (lf 3473717))) (node (node (lf 6715326495144419672198) (lf 94568201568280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 860289795624386718) (lf 125355869208676) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 792708305771692040) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457383) (lf 1044939578966261808) (lf 3457383) (lf 3457383))) (node (node (lf 2214846491) (lf 10469900328) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 1053954475473846348) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 972878683977744396) (lf 62129856929895) (lf 62129856929895)) (node (lf 112160655638539) (lf 1071984269159415896) (lf 112160655638539) (lf 112160655638539)))))) (node (node (node (node (node (lf 286725) (lf 126454307012619) (lf 286725) (lf 286725)) (node (lf 4228112407) (lf 109962706780232) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906183) (lf 1026937275756085332) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826438324327) (lf 1071933684510654476) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7379382255801213173892) (lf 116560715898964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 126454307209318) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 8412697194487219961932) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 7453232285785140805654) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 1035953265466703883) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 126451891093544) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568621060246) (lf 1053968764158951526) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3424567) (lf 7453376406470775062560) (lf 3424567) (lf 3424567))) (node (node (lf 18143619768329) (lf 8633895965198249279512) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564849) (lf 126455380901990) (lf 1564849) (lf 1564849)) (node (lf 1603336999258325028) (lf 1044931879700398088) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 7969885249331675054128) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335431) (lf 109960223064104) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 100066028093494) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291179273090748661770) (lf 125356808847460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713616) (lf 6493974571253223391252) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9887797105876965343236) (lf 12483280907) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167038635) (lf 11543642152) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912656949392) (lf 1053954471447314508) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326223) (lf 8781505945485701529622) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 128650377510919) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 100067101884470) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 6124985639985762959368) (lf 14564368537) (lf 14564368537)) (node (lf 3260743) (lf 7453277329477995986980) (lf 3260743) (lf 3260743))) (node (node (lf 119309428007063) (lf 8412616101106624823320) (lf 119309428007063) (lf 119309428007063)) (node (lf 15235375299) (lf 8412616117599299239990) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 7674737322161552801800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424633) (lf 936859785516154954) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 119858310889483) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1053952274437324872) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 918844283602698312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 828759098391920660) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1035940073810214988) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 12483231784) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933972369477) (lf 1035944470581657684) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277083) (lf 122058139975706) (lf 3277083) (lf 3277083))) (node (node (lf 86321931657363) (lf 954848893110747160) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 1053952275511066696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489179290) (lf 7674539163777948139528) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375445) (lf 7969786164642314584102) (lf 3375445) (lf 3375445))) (node (node (lf 1269787) (lf 954846691940007960) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 981884781841825846) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 6493920523659648335884) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 9060024331) (lf 936857579513495620) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1122439) (lf 11543863422) (lf 1122439) (lf 1122439)) (node (lf 125355869642884) (lf 116558702510164) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 8634112164368642523208) (lf 1695823) (lf 1695823)) (node (lf 210015244697710) (lf 7674737328758622568468) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1695879) (lf 116556286296075) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 112158642372648) (lf 12819243183) (lf 12819243183)) (node (lf 14564352151) (lf 1035947769519194202) (lf 14564352151) (lf 14564352151)) (node (lf 3195179) (lf 7969786161343779700768) (lf 3195179) (lf 3195179))) (node (node (lf 10256524826167014998022) (lf 83570937102360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 116559776186452) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913024067) (lf 828753600028393480) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 1044949473899970598) (lf 3490145) (lf 3490145))) (node (node (lf 8043618172539877081226) (lf 83571340410904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8486430125394151096454) (lf 981894682412531784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545428901930) (lf 8781370831999322030092) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83571944390680) (lf 8781623065464292442182) (lf 83571944390680) (lf 83571944390680))))) (node (node (node (node (lf 286731) (lf 10470088816) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 125355869569124) (lf 14966595743) (lf 14966595743)) (node (lf 119311039013001) (lf 116560715776084) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438291535) (lf 7969930265536739541004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 119859250815066) (lf 1138699) (lf 1138699)) (node (lf 1333091880732508196) (lf 10469965936) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62127843418185) (lf 981896877006602316) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 7010555464011580047382) (lf 3326217) (lf 3326217))) (node (node (lf 10805715081) (lf 125353654681700) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 128651317035048) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 126452293894246) (lf 1777753) (lf 1777753)) (node (lf 3244351) (lf 1044949473497317408) (lf 3244351) (lf 3244351))) (node (node (lf 48930482233365) (lf 900822190256619544) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515681) (lf 128654404206698) (lf 1515681) (lf 1515681)) (node (lf 127558718603428) (lf 972878683709308936) (lf 127558718603428) (lf 127558718603428)) (node (lf 3375473) (lf 1071984266475061296) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597579) (lf 128649974317067) (lf 1597579) (lf 1597579)) (node (lf 10805813401) (lf 116560716070996) (lf 10805813401) (lf 10805813401)) (node (lf 129206509478091) (lf 128655343616106) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 7674566191972782178324) (lf 974947) (lf 974947))) (node (node (lf 112709673787525) (lf 981894678989979720) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167022243) (lf 1035927976698888232) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704933395) (lf 8412697198885266473044) (lf 5704933395) (lf 5704933395)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 10403111059) (lf 128651317035019) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 119859251085402) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 7305577260705321746440) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 127555698196516) (lf 3162443) (lf 3162443))) (node (node (lf 119307280490633) (lf 900803496814116888) (lf 119307280490633) (lf 119307280490633)) (node (lf 55530505150531) (lf 900819989085880374) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 7969930263337716285448) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539321) (lf 127557308973136) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9463472261) (lf 128654404042759) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 954875281658249292) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 954873079682203720) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 101165002424340) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 112159246647372) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 1026930672914726952) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522516036) (lf 1053958869493825620) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244321) (lf 7305649331493499338784) (lf 3244321) (lf 3244321))) (node (node (lf 117108525703317) (lf 85772108431384) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416630936) (lf 954875282731991116) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 828750301493461000) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133))) (node (node (lf 102815008792731) (lf 981868290106933272) (lf 102815008792731) (lf 102815008792731)) (node (lf 12027736542807803314182) (lf 1026920778652483638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608659657) (lf 7305577262904345001996) (lf 128108608659657) (lf 128108608659657)) (node (lf 85772108619800) (lf 936859778536783940) (lf 85772108619800) (lf 85772108619800)))) (node (node (node (lf 1122313) (lf 1026920777309929483) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1053962170041974874) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1053952271484534856) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7969930269934786052116) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 1026940571136852058) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 116556286296104) (lf 16040452267) (lf 16040452267)) (node (lf 16577667271) (lf 119854821408858) (lf 16577667271) (lf 16577667271)) (node (lf 3326251) (lf 122058140024864) (lf 3326251) (lf 3326251))) (node (node (lf 100615582834835) (lf 918828892184739864) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325111) (lf 1035947772606201946) (lf 12819325111) (lf 12819325111)) (node (lf 15369789635) (lf 7674593206973476683784) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 127555698245674) (lf 3424613) (lf 3424613))) (node (node (lf 88521223348365) (lf 109961632350248) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 109963645943880) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 792710504794947596) (lf 129207851638955) (lf 129207851638955)) (node (lf 83571339624459) (lf 1044953874362466378) (lf 83571339624459) (lf 83571339624459))))) (node (node (node (node (lf 548899) (lf 10469965835) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 11544002680) (lf 12819095703) (lf 12819095703)) (node (lf 972891882211819656) (lf 1053962172055240794) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411994799) (lf 1071984264059142156) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 614411) (lf 128655343566859) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 12483657768) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 1026932873280389196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 8781442895090918227990) (lf 3260685) (lf 3260685))) (node (node (lf 14027071633) (lf 126451354222603) (lf 14027071633) (lf 14027071633)) (node (lf 837769598262853778) (lf 102266796605494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 8456700016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178821) (lf 127558248300576) (lf 3178821) (lf 3178821))) (node (node (lf 88520954929301) (lf 1026922979823222808) (lf 88520954929301) (lf 88520954929301)) (node (lf 4765294659) (lf 900822192269885494) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 855758700554993672) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1071961177267748926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 12483657739) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 128655343976554) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 12483281008) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 8781370836397368541204) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 109960491827272) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 109963645616168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916739) (lf 981901275053113428) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 1044949472826228758) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 9329115248) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 12483657840) (lf 105015642841239) (lf 105015642841239)) (node (lf 190221619118106) (lf 5903633718300100444168) (lf 190221619118106) (lf 190221619118106)) (node (lf 3375437) (lf 1044949473765752868) (lf 3375437) (lf 3375437))) (node (node (lf 119309428072601) (lf 8633995044390051610648) (lf 119309428072601) (lf 119309428072601)) (node (lf 55531042054213) (lf 918834387595395126) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 1044953869933281288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 130857454469230) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 11543830640) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969251) (lf 1053954473460580428) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495237412451287052) (lf 981894677446475848) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 122058139926548) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 112158642372619) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 109959619084328) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 8486529214475047567450) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211559) (lf 7305658338692754096160) (lf 3211559) (lf 3211559))) (node (node (lf 7822122132367603810436) (lf 102264782258200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 1053954474534322252) (lf 102816351084699) (lf 102816351084699)) (node (lf 23622975520) (lf 7969714090555602108424) (lf 23622975520) (lf 23622975520)) (node (lf 3440987) (lf 122058140074022) (lf 3440987) (lf 3440987))) (node (node (lf 120409073885339) (lf 1026904286380720152) (lf 120409073885339) (lf 120409073885339)) (node (lf 13490512067) (lf 1053942375879884854) (lf 13490512067) (lf 13490512067)) (node (lf 128108541542600) (lf 999880490532110348) (lf 128108541542600) (lf 128108541542600)) (node (lf 102264783036440) (lf 127557308121156) (lf 102264783036440) (lf 102264783036440)))) (node (node (node (lf 79790579942186610048679940) (lf 100064887242806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 1035953269090599012) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 109959619412040) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 127558248202260) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 1053962166686400523) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 119854821228584) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 1035953266137808996) (lf 14967005335) (lf 14967005335)) (node (lf 3309873) (lf 7305766425083811184672) (lf 3309873) (lf 3309873))) (node (node (lf 12282175639) (lf 1053936881006100504) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 119858311184474) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 7305676339897124077576) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1071957878195994672) (lf 3359079) (lf 3359079))) (node (node (lf 86321998758028) (lf 125354795368488) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933703852101) (lf 981896881435787340) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207784521898) (lf 101164465553420) (lf 129207784521898) (lf 129207784521898)) (node (lf 12483526795) (lf 1071978771064406096) (lf 12483526795) (lf 12483526795))))) (node (node (node (node (lf 1204357) (lf 10470121598) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 981884784794615862) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1035953271103864932) (lf 1663051) (lf 1663051)) (node (lf 131407344681134) (lf 7305586274501646270484) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1663115) (lf 12483354744) (lf 1663115) (lf 1663115)) (node (lf 102816082665643) (lf 119858310889512) (lf 102816082665643) (lf 102816082665643)) (node (lf 941365585509941392) (lf 1035940072535146572) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 122058139942934) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 126453166309478) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1026920782142144566) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 7674476113383164837896) (lf 5973286937) (lf 5973286937)) (node (lf 3342661) (lf 7969741127546529169444) (lf 3342661) (lf 3342661))) (node (node (lf 88520954929289) (lf 102264782913560) (lf 88520954929289) (lf 88520954929289)) (node (lf 13624729795) (lf 1053944579600760886) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 891787497708224520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424627) (lf 15570763844) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 112161729380363) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 918844285615964232) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 8486421118188385828936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 6494001592850987663380) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 954875276826345479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 125356808634408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1026937271326900308) (lf 1728659) (lf 1728659)) (node (lf 3408153) (lf 127558248218646) (lf 3408153) (lf 3408153))) (node (node (lf 5704425491) (lf 85772107841560) (lf 5704425491) (lf 5704425491)) (node (lf 135801968320663) (lf 954873083708735560) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490125) (lf 828755801064947750) (lf 3490125) (lf 3490125))) (node (node (lf 7969822190145161576596) (lf 8412670144302153367576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042021381) (lf 954863184077553718) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473791) (lf 7969885257028256448574) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 11543707659) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 1026937273742819412) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968260748) (lf 8634103157169387765832) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161176) (lf 891794094777991188) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433739) (lf 1053958868151468043) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1035940071326973992) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 1026940570264436826) (lf 14295908500) (lf 14295908500)) (node (lf 3326247) (lf 7305676353091263610912) (lf 3326247) (lf 3326247))) (node (node (lf 954848893111279748) (lf 1026904284635398168) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 102816283967642) (lf 981901278542774356) (lf 102816283967642) (lf 102816283967642)) (node (lf 7181475939) (lf 7453223270889304653832) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 891803990382641190) (lf 3375457) (lf 3375457))) (node (node (lf 120409073868947) (lf 1053925883205468184) (lf 120409073868947) (lf 120409073868947)) (node (lf 15503794375) (lf 100064014762038) (lf 15503794375) (lf 15503794375)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099)) (node (lf 1035911486239457304) (lf 130857453862980) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 84122371432581) (lf 112162668904455) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 125354795581540) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 8634031101774372962380) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 119856096542810) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660497424) (lf 125352379449384) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16577716375) (lf 1053967665586847844) (lf 16577716375) (lf 16577716375)) (node (lf 3506485) (lf 936836688792551456) (lf 3506485) (lf 3506485))) (node (node (lf 1253401) (lf 7527091320773662916632) (lf 1253401) (lf 1253401)) (node (lf 12819308721) (lf 125355869274212) (lf 12819308721) (lf 12819308721)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 891809487940780080) (lf 3359083) (lf 3359083))) (node (node (lf 2214846487) (lf 10469965864) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 112162669199436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574827) (lf 127555697999884) (lf 69826572574827) (lf 69826572574827)) (lf 116558702633044))))) (node (node (node (node (node (lf 548869) (lf 128653330300935) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 112161730035788) (lf 10805829787) (lf 10805829787)) (node (lf 119310502125705) (lf 1035944475010842708) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 7674737324360576057356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 900799099506311300) (lf 116560715481099) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 128653330350186) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 8486484170782192386124) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 1053967664244621323) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 126452293746728) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 1053968764695822438) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3522871) (lf 7674737335355692335136) (lf 3522871) (lf 3522871))) (node (node (lf 48930482233367) (lf 819738702581776408) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564833) (lf 126455380951142) (lf 1564833) (lf 1564833)) (node (lf 195719848296484) (lf 101164197117960) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244399) (lf 7674755358550294872112) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597575) (lf 109955994943499) (lf 1597575) (lf 1597575)) (node (lf 10805829789) (lf 100066028142646) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 1053968769125007462) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317723713584) (lf 828750302298767380) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1207006482650996746) (lf 918844284206678088) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 102816082649251) (lf 11543707688) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 112158240014412) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 891795194289618966) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 128650377510923) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 109963646435400) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564270233) (lf 6493920521460625080328) (lf 14564270233) (lf 14564270233)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511))) (node (node (lf 88520954912905) (lf 8633977029991542095896) (lf 88520954912905) (lf 88520954912905)) (node (lf 1017928978064261315) (lf 8486403093894271664182) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 135805726957799) (lf 7969885227341442498568) (lf 135805726957799) (lf 135805726957799)) (node (lf 3449251) (lf 122059348181066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 125355869110279) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 109961632677960) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8412670170690432434248) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 7010555462912068419604) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 647185) (lf 1053954470104891399) (lf 647185) (lf 647185)) (node (lf 95119165653132) (lf 12483280936) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369429) (lf 1035944470984310868) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293467) (lf 127555698114586) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235091) (lf 1026906487148806168) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 109962706419784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410617757850) (lf 6051252706886319079432) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391829) (lf 1044931881713664038) (lf 3391829) (lf 3391829))) (node (node (lf 1270031589404983306) (lf 954846692342661144) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630151028807) (lf 981884782378696758) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 828743704692031500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 109960223064075) (lf 972886377069330500) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1237127) (lf 102266796335158) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 116558702559316) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 1035937872975020104) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 999907978860085268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433759) (lf 116556688949255) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 14967054535) (lf 1053962167089184858) (lf 14967054535) (lf 14967054535)) (node (lf 3244331) (lf 1044931881311010848) (lf 3244331) (lf 3244331))) (node (node (lf 10256632912558071889926) (lf 83571339755544) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1432179319744348190) (lf 116559776251988) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6913024035) (lf 747672309497905160) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 8781587019075087368230) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 11544002600) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 1026930678686318664) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83570936971275) (lf 1071984267951456326) (lf 83570936971275) (lf 83570936971275))))) (node (node (node (node (lf 548875) (lf 10469900299) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 126455381196902) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035209) (lf 116560715825236) (lf 128107132035209) (lf 128107132035209)) (node (lf 110620845065368920025317422) (lf 8781587004781436207116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 106507) (lf 125356808634379) (lf 106507) (lf 106507)) (node (lf 1333088032240467976) (lf 10470015088) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7583965261) (lf 981896877409255500) (lf 7583965261) (lf 7583965261)) (node (lf 3178765) (lf 7305703369191469744150) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 125352782102539) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 8053981224) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 128650914431082) (lf 5973385289) (lf 5973385289)) (node (lf 3309887) (lf 8781587015776552484896) (lf 3309887) (lf 3309887))) (node (node (lf 48929945329673) (lf 918836588766134296) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450145) (lf 11543707760) (lf 1450145) (lf 1450145)) (node (lf 127558718603428) (lf 122058139828232) (lf 127558718603428) (lf 127558718603428)) (node (lf 3408241) (lf 972881985465417790) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 128652189450280) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 119859250954330) (lf 10805813393) (lf 10805813393)) (node (lf 120410282221763) (lf 128655343681642) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 7969714097152671875092) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 1026930675532202056) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 100063074762792) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 8486484175180238897236) (lf 6107586579) (lf 6107586579)) (node (lf 3326229) (lf 7969885235038023893014) (lf 3326229) (lf 3326229))) (node (node (lf 12013723795) (lf 128652189614186) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 125356809224292) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 7674512142180183867400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195211) (lf 1044939578160955428) (lf 3195211) (lf 3195211))) (node (node (lf 119309428007061) (lf 7822338305145354944536) (lf 119309428007061) (lf 119309428007061)) (node (lf 55531042021443) (lf 900819989488533558) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 999913475612999688) (lf 135805324288167) (lf 135805324288167)) (node (lf 3187075) (lf 127557845844056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 128654404280426) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 981896879422521420) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 954873080219074632) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 891813891221798932) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 112157702848523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1053952271081603112) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522515988) (lf 116556286525524) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277089) (lf 1044925284241145888) (lf 3277089) (lf 3277089))) (node (node (lf 117108257235077) (lf 85772108496920) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 981896880496263244) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973352481) (lf 720650711733633032) (lf 5973352481) (lf 5973352481)) (node (lf 3539285) (lf 909828290939273254) (lf 3539285) (lf 3539285))) (node (node (lf 120407194837147) (lf 8634103130781108699160) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027736546106405347334) (lf 1026920779055136822) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108541542600) (lf 7453151215494289850380) (lf 128108541542600) (lf 128108541542600)) (node (lf 83571943735320) (lf 972888576092618820) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 22541129293829) (lf 1053942375476805643) (lf 22541129293829) (lf 22541129293829)) (node (lf 88859811120682653817520134) (lf 119857237327962) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1053952272021405768) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 999913476418306068) (lf 3187075) (lf 3187075))) (node (node (lf 1187857) (lf 1035947770123173978) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 116556688949288) (lf 12819226791) (lf 12819226791)) (node (lf 14564253847) (lf 119855224062042) (lf 14564253847) (lf 14564253847)) (node (lf 3178801) (lf 127555698163744) (lf 3178801) (lf 3178801))) (node (node (lf 10268893331) (lf 954857689203769368) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 1053962171115716698) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 7969741112153366380552) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 972878686393663536) (lf 3457381) (lf 3457381))) (node (node (lf 720662262378037388) (lf 112160655638568) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852103) (lf 109963646009416) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 7305703363693911605260) (lf 130857656139978) (lf 130857656139978)) (node (lf 12483526663) (lf 1071984268219891786) (lf 12483526663) (lf 12483526663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470121592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 11544002686) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747592) (lf 119859250593882) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877774) (lf 5903633724897170210836) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1155211) (lf 12483166215) (lf 1155211) (lf 1155211)) (node (lf 1342097980609806346) (lf 109962706092072) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912858317001) (lf 1026932873683042380) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453))) (node (node (lf 14027202705) (lf 126453166243942) (lf 14027202705) (lf 14027202705)) (node (lf 417813) (lf 918834391085056054) (lf 417813) (lf 417813)) (node (lf 48933972287513) (lf 5460866824533992112136) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195205) (lf 1071984265401319456) (lf 3195205) (lf 3195205))) (node (node (lf 84122774184073) (lf 1035930179077980184) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 918836590779400246) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 7305766411889671651336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506545) (lf 108863999754308) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1089541) (lf 12483657867) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 12483526768) (lf 2617548835) (lf 2617548835)) (node (lf 129206509461699) (lf 12483281016) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 6125057704176870785044) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 109960223457352) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913991695749628042) (lf 112162668904488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916691) (lf 981901275455766612) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 8781587010278994346006) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 9060728952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 12483657848) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 6493929528659879837704) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391821) (lf 1044953871812329508) (lf 3391821) (lf 3391821))) (node (node (lf 119309428007049) (lf 918817894384107544) (lf 119309428007049) (lf 119309428007049)) (node (lf 55531042086981) (lf 918834387998048310) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1071984263790706696) (lf 127008828350631) (lf 127008828350631)) (node (lf 3383707) (lf 891817184522174526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 11543642123) (lf 11074183301) (lf 11074183301)) (node (lf 2751766533) (lf 112160655933516) (lf 2751766533) (lf 2751766533)) (node (lf 1495239061920055308) (lf 981894677983346760) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023655) (lf 127555698065428) (lf 2023655) (lf 2023655))) (node (node (lf 1433745) (lf 112159515197516) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 14497259730) (lf 8634103167064992415834) (lf 14497259730) (lf 14497259730)) (node (lf 3227943) (lf 7969741125347505913888) (lf 3227943) (lf 3227943))) (node (node (lf 954848893111279762) (lf 900803493189976088) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 104466155454634) (lf 112161729675340) (lf 104466155454634) (lf 104466155454634)) (node (lf 193519952724000) (lf 1044923083607244808) (lf 193519952724000) (lf 193519952724000)) (node (lf 3473755) (lf 127555698212902) (lf 3473755) (lf 3473755))) (node (node (lf 102815008776339) (lf 8634112137980363456536) (lf 102815008776339) (lf 102815008776339)) (node (lf 127007083520195) (lf 1053942376416755766) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638249672) (lf 1044916486805815308) (lf 15638249672) (lf 15638249672)) (node (lf 900803497418096664) (lf 1071971067906097220) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 79791760533807327459983364) (lf 100064618856502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 1053967667600113764) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 109959619477576) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 119855828041818) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688745) (lf 119855223881768) (lf 62125695688745) (lf 62125695688745)) (node (lf 14161600663) (lf 1035953266674679908) (lf 14161600663) (lf 14161600663)) (node (lf 3375413) (lf 7674701306558673305632) (lf 3375413) (lf 3375413))) (node (node (lf 12282159251) (lf 94568201453592) (lf 12282159251) (lf 12282159251)) (node (lf 105015911309487) (lf 1035953270164340836) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 7674611221371986198536) (lf 15772442819) (lf 15772442819)) (node (lf 3408231) (lf 7674701315354766327856) (lf 3408231) (lf 3408231))) (node (node (lf 87971467526284) (lf 126454307012648) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120437257) (lf 1026932877709574220) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 891813890684928012) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 109961632866376) (lf 1071984268622544976) (lf 109961632866376) (lf 109961632866376))))) (node (node (node (node (lf 1335429) (lf 100064618266664) (lf 1335429) (lf 1335429)) (node (lf 2214846489) (lf 1035927980323160118) (lf 2214846489) (lf 2214846489)) (node (lf 50033081294923) (lf 1053967669613379684) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 7674521155976508391444) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 12483231755) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 125355869110312) (lf 129204361732267) (lf 129204361732267)) (node (lf 941365585509941392) (lf 1035940072937799756) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244303) (lf 127555698081814) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 126452897923174) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1053942379906416694) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901657) (lf 5534689829625983565832) (lf 8120901657) (lf 8120901657)) (node (lf 3162439) (lf 1044926384021225508) (lf 3162439) (lf 3162439))) (node (node (lf 101715631349911) (lf 102264782962712) (lf 101715631349911) (lf 101715631349911)) (node (lf 14161600707) (lf 102266796113974) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 936823494653018120) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3252619) (lf 936857586492899398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 116559775956999) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 954873082634993736) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 8633995070778330677320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 7526974222789667537028) (lf 954875276826345483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 126456320278568) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1026937271729553492) (lf 14698569923) (lf 14698569923)) (node (lf 3162395) (lf 1071984264730230806) (lf 3162395) (lf 3162395))) (node (node (lf 5704458261) (lf 94568470216728) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 981894681473007688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 7674521149379438624776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833))) (node (node (lf 7969822186296669536392) (lf 8486457120597125791768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926090784102505085681668) (lf 954863184614424630) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506559) (lf 8781587032269226901566) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 11543863416) (lf 188423) (lf 188423)) (node (lf 94569074278532) (lf 1035944472997576788) (lf 94569074278532) (lf 94569074278532)) (node (lf 114362968260748) (lf 1026930673720262728) (lf 114362968260748) (lf 114362968260748)) (node (lf 25233924214) (lf 936830091722784788) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 116557293158484) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 1053954470104891432) (lf 7449600047) (lf 7449600047)) (node (lf 14497259668) (lf 8634112174264247173210) (lf 14497259668) (lf 14497259668)) (node (lf 3408169) (lf 7010555469509138186272) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 1035911484024356888) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 1026937274816561236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778806339) (lf 7674584199774221926408) (lf 6778806339) (lf 6778806339)) (node (lf 3408225) (lf 936839987327434790) (lf 3408225) (lf 3408225))) (node (node (lf 6862900449933387776138) (lf 1053925883742339096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13893165251) (lf 100064014827574) (lf 13893165251) (lf 13893165251)) (node (lf 61030076604459) (lf 8781343810401557757964) (lf 61030076604459) (lf 61030076604459)) (node (lf 1035911484024225803) (lf 7969930297422576746566) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 110511187370117) (lf 112162668904459) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 1053968767111741542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 954875278705459276) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567))) (node (node (lf 3288604689) (lf 119855828156506) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 125352782102568) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577519767) (lf 125352379547748) (lf 16577519767) (lf 16577519767)) (node (lf 3522869) (lf 972865486348386336) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 7822239225953552613400) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308705) (lf 125355869323364) (lf 12819308705) (lf 12819308705)) (node (lf 55531981545509) (lf 7453277314084833198088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391851) (lf 936845484885573680) (lf 3391851) (lf 3391851))) (node (node (lf 4228128799) (lf 10470015016) (lf 4228128799) (lf 4228128799)) (node (lf 119311039013063) (lf 112162669264972) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574823) (lf 1044939576550342668) (lf 69826572574823) (lf 69826572574823)) (lf 119857237549146))))))
set_option maxRecDepth 524288 in
private def p38106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ba8b5c11708ea03b28b4c11722cf11dc076516582f6007488c4083832e020a356c7890d59458e3118494a2c3024c882515f8e3e1a0a33bc05d012a19dc8aa50e1a1c2033a858c2d52161438e390872f8f621cba391c09b05c203b2220c09d08811a7e06790e302c91a6e067869b0d3e1ebc3cf86830e4601dc00383c8888b02742224b0396062c243028b10a2bb01a417180eca2b3080c0489158a2b70c7c36d515982420c7c8825151a2a21112052c03901494556233805d073245528abc05d22ab0fc41e5514fa29e033a8a9c73f0929454601380eca29f1a7c34380788d4b1a94067514d80ba06140b2514b824a056a8a4c5df084d44be0c2912ea1db1a6c067426584ca09b23cdc7b30f3618e285fc18501f20a2416786db80ba43b43ad86db04d6004400290bea1db017434586b921d943868708270a28f1ad436150c5802e033c86286708dd71d6c37550c78136431a8a2c2030122451238cc79f0e311ca63888728a0a307b4828514586ce071c387875b0d8d450e02a82bd2283090412f469d8d3a033a89fd109044544f611f90d4a277017407880a100ee44e63438692a26f04840b150a780d2429a89ac4a909990a5e0498296a2670a34898c6e10f5144be02e80f903fa088c0b186b50d991ba63c486e8a25b1d0c38886988d2f1bac3ad8696a257192c3835129929604fc530512785c609ea370c7950dc144963a985328cfb12a428c867ca14f0b8c85344a5894a154a891c64b0cbd44863dc87538f661d4a88fc553223b129433047a58f4e1e92351c6a3019d1d1e3d98746a23708441bd47b58f6e1ed484846a98d521ec43425119821a0674041511788f203b288ac4850a99437608290dca22708fc12f511180ce0854197817aa21f018435086d9019e183413946e38f5e1b8a82bc05120ad443611e859b04e5442e3cf86d6a2131b34343c79f0d0d440603082892201441e0c28222a20b017c06790e302d5440e074837aa093013c8245101807601d2348c7b10d2143fe8038768a16f18e485b87688dcb1ec437250e1a1c21b5a877c06121dd43f60fd90fb819e028c34d87af0d1d437604b804d01791b4e2fe8a848cf317f45c146778e52033c33c86a48cdf1b4c36d866f0cee1a0c39390dca1f31a7c06750dda1ba01e287bc39521eb033c1e5869f21e71e7c39150f18db61d6c39350ef847a09b24eec9d913c618144ee50ed80ea000c0b150eb80a240aa17ec2fd019d1bc605082fb0d221ec437850e9813a439e23980eca1bf437c06746b58f3e1ad2872c9630bfa259a871c6b521c31e7c34f50df8d4241140b142fd8d460bf437ac6770de9437600383ca8d631ebc35850db82fa020a86cc05f007a03e40c290d780ea42b606790ad0d0543561778069065a09ea869c7890d8942ee85d86d2a1a308040b150cf85de0d12866c5cd04c5432e3d786d2a193019404146c18f621b02863c241056d1c7e3d7871ea18b1ec434e50c38446033c85686c883c702640f150c1824a05ea35bc6b70f121b6285fc16300ea42f635890bb8f5e1a0a85cc7b10d5142de3db8798a077027481d50b58cee1b6a859c7b90eff1ecc3bf42658db6033c33b86a284c3098400f826483cb02640f250b1847a09aa0f2c12d03c942be06786ef215b1ebc34d50ab81aa035c1bd50a980d20bbc853c23f04f502260328088a14b01a4177823f04f91e4e3de86270cf719ec3c950a38c961a0433350a1804200cc12f509f821e0c1284ec48708b5426e04c81e4a013192c80450998a1a1982383c51b0926418a33fc67f0e0d425e124824b0c8d19f6267874d0cc219f43d546818d021ed284ac1750689424e0588462a123192c334508f8f461be63d986f88d031a043d08660a11b192c330508ba07a00d2844c749099d421e32986688e031edc38050858aa21d1c3d9875ea10705340f85081896214940a684d8a0ff0f841d3507d8952133a83dc30904d20c823cec79d0c711d263d387488ea31edc3a850798c721d543d3879ca0ef0d641ad8311056141d601780310af541ce12782ed056141c611780b103e541be17582aea0db0ba4158506b877e005c38a87af0cd941a6219845aa0cf199431290658f6a1edc3c650638cba41862a884a58f4a1e9c3b0449b89360364252505f848609041ae505d86b20d7404d824105d60ac282dc4fb09e604da82cc065021e020a82bc0650822022282ac12902a5408e1ce9022a0a7027423d839d088941460ca812502a5413e0a9802f04c51c263d78708a09b03640748232a09701ac32b83e4a093019408681a70109411e39290458f121ada821c3e52083168c2d68646a07f037c0728034a07b090c12286468a07195c281806b08f60f9281dc47d088940e60da852aa06f019408a81b3081a021281ac48501d940ce31d86410a0940c60868209033a08ca817c10d00ca06c4041502d835214aa815c065081e021a814c4770945409e032810f010d4096173861ea047027423d843c8a13142431e8502a04311dc25180d50a99406e23a901aa03f083423b854ca03b019423a840307c9406e20184a2a033193c80bc51f0cc1405612382aea02710842f250118cbe160c807c7a30ed71ecc3b5500d884214da805c5bd1ff9402632f86670f42401e3db87b4a00b04d40f050038a36198a800c64f0cc13ffe25a84b700693ff612382e90505) (ReplayFast.packedGroup 6 0x422625490890ea94956449821d0a22248432581d503e6014c33081391242192c3e5808d012a024c3d187a10e8e1dfc80384cf0cd2129c31983610a8e0d640948311006a10ec2f38910a4a714442a952518f461982927c75f0ec21d1c3d284cf0c5e1982926c15109b9492e2b7856d006949262438550a48f14442678139248b07dc231821d090e155a921c53711e1490615285f0a47f06bc0f8523d854a0d5a91dc73b0ead48e604a808f246548de04a8093245948d63d28780a467123c22952318eaa48be3d28660a45b15742f3522b895214da88dc2eb06a6446a914c0610e4e43cc85a90f9001a09b2913c09508de1cb2912c01d04bd1b2e11186cb0141488e02b8262a4431a44390521f8796457c03c4deb85a60b7c6f5521d841a04548b3521b8082017c07980a10f3e4866358868ea42f0b441b352158ae217ba909c2d10d461c3c1b3521181ea113402280a2a41f00fc1f683cb241b457c03b520b809a02fa904c54909721502903c20f025a077a902c53b2009480e06c80d7234a15c430e520189ca15028ffc19902f547f6102831f02c547ee0bd84eb038547e6093820703ce077a8b5c2d5047a45aa8d7c0f7008a46ba8fbc1df03c604d42a051f580a21044043518d881a022a2dcc579231916ce2d985b90c8d47ce2bd8646873f0e841cf8646a3e31ca41e451ef87ba26fa8f6c47507c947ae3bc91e98eaa14c28f3c4a90a6147962038084a3c7019c10a80eca3c300e41fb844f23bf01dc8eed1390145476e02b81250332054a8ecc21702f5475e08791a0a3ab0684888801d2191474e2b5858aa343013c8d051d185ce0c128e7c411037945de0339176a39b0b6487c51cb85ae1afc37191cb00220a6a8e5c203038d4726185835ca38f0dc407651c585ca08648b451c3843240d28e0c61f0c3a46fe2b885f4a37b148c8ddc4b109ad46e61ca83c88d971a4436551b7890a469219dc33b066a191a81ac2f3206946d62b585f4a3671aac34951b18d7e07228d7c44f014540ae088902aa35b411400b51ab88ea12728d4c1070945469e39686a50d061ca403c80070791454e3969152a34b0bcc30f51a38996050a82fd05f04bd46860d590c8a17742ec858519f8d0e01e28cec0512191466e1ca83caa33308548bfc12502f545e634a86cf044545ae05086970535434603a90bd21a1456608681a722af013c864514d8eca15428a4c0f500861bc289dc1150939443e254910d876213321a3c65b06810cfe19f863f068d43f687883ca8de3023c37850fb811e43ea132c06104c9438603090e0a1db0b7488750d981e643f2821c06b208519de23686768cdf018c33750bf83fa4362281c5030a091b1616b86c4a09f0b4417f47b7812a45223d9c2db22b11ec6031910c8f5f023c89d47a780ae413a3cfc1fd22fd1e76035916a8f3307f48a6479583fa42fa3c5c46922ad029604780a48f13015c12f407980ba01e203ac05d00e901de02e807680f7017403d41c78122071a135c06104d5072604881c8879b018c1e643cb80c60f2a050c08f0141109604a84248793018c1e443d180c60f421e7c063079d09be030826e84e70184139426d80c209b2138c06104e105ae02f816a82cb017c0b2416780be059a0b4c05f02d1058e02f81628847025421140a3811e028a053c08f014d1e0e24784508537024c14d4427812a109a14cc0930531020e03380828efb067c8bc47798f4e1e723b6c7a70ef11c163d387048ecf1e9c3b647378f661cda339c79f0ce51aae3cf86aa8e5b1ebc876466d8f5e19b2389c7af0e591bfe38986fe8ecb1d9c3b247598ece1d623a6c7670e991cf63b3873c8e571d9c395477b8f2a1e0a3bac7950ef51cee3ca873a8edf1e543b746398f6e18e23adc7b70ef91d0e3db87748e231c443a1471d8e221c7238bc75b0f151b3e3c486ce8ce31ec433846758f621c5a31cc7990c71005e33a80168ce719cc00b46718ce2005a336c66d002d430607c805d2181465e10182d706cd42c603090b0a1a3048402f90d0a31f07ec8c75195820a0134864512780d2449a88cc065223141ce04d9072a0db026c836506f813641ba82ac05720a9406e088901aa3270454814443d813a10f2061c0970185030604b80c0a01701a4805427b80d209ea21fc09d087d110e04e8442850701a4141427f80d209fa13ec06904f90a060348280856f026c15b42af81360aba158c09b05610ace04d82b2a02b026c80a42b581360ad21f2c06b07c905ee033817a810b0194042408b80ca022a05fc097017d02f604b80bc810f01940435005813240120f0c09903c1077e04c81dea04f014481350eb822243aa7fec0691ff94646033804d223144fe0338209033e05ea860d13f00e906561048067032a43028c7c091023e071a8c6c5770069462e27784d6a20303ec880518980ce08240ce817aa30f0b4407f82faa2cb019c104819d22c91b1604982030d8a071a86dc04d020a019486d51378406018418f91368d8b1b1414d51858a9a1ba625c85468d8b1ba4362470f8eb61c3a36bc6d70f3e1c328c1c2050db51cce3888732a303014482c4083809e020a35fc7af0d7d45fe08e817f02c545f604c821322d145ee12c9010a2f301a4104833102f545de10480eca2eb08fc131517382e6141a8b8c3dd0a0d45be0328051010d1a8624085ca819f1a84067516d80a2)) (q (ReplayFast.packedGroup 6 0x4f161e086750d094f0e2ad8580a78321a413488249a5b0fc41fb8e5c9a5734b41f48d2aa763019c03293b0a77f0fc41fb8f96a77b04fc269520f872a483a7a0c06b00d201946b48f1b9e360a2c7a04d83850a0a1c6c153b781ca03840358067276e15329ddc06b00ce12c428353b98cea0efa9dbc4b90a0d4ed66c681871a714ec671393b11a52019c03293b382fe34e29d8c0671c4e01946a64e279c4e06140c58e1a9c4f389c0c08e78a75f09cc35b816aa75b34fc0bf8d2e9ddb0614776514da29a1efa6c2c2851b094eae0ea81f09c3f06140c58e1ea6db4db43e653a9910a04fc3ea53a786160d229d2c1851dd13c8614482871e414e8e0358069269b15a42e348f1a69a23c29d0c0e501a6128a9cfc41101154e76344872507e20f240038076a42f07fc90b539b859e0992337c66f04d94e6615b939786160d629cac39507d60f229c9c23727230b74136538f89ae05628cfd19f0e814e36026810501094e2e38c8730a71340fc1f2538789060f929c2c5b125cd14ee29d909aa54b425c13d46eb8dd6071c001801125491bae36390d30dd61a5414b800501414a9616692a4a7070804090816aa7030e94323537f803e054a9bec53d20454dee16a827282bb07ac0ae5379840a05aa9bbc42b24114dd60828086a6e7015c2c8537183e64dbe0fb812721354db609f87fca6d701a413e802b01d94da63d1876b0b014d9e326865ca6cb12c49b1c65b0c8d4d860278088a6bf18d418d535d876a4d6e2ae8580a6b312e42a089210a154d5e1d98580a6ab4d543b785830c5a18d432f908fa11e0c6a9aac6fb0f520c6c318865ea6a34d44319862f0bc24d4e8598664a6a349e4298534f84b20c6c37d86fd0ede1d342c18633099d4d3628783b51185132631984c90b094d2e0f981f100a603029a4c43308c14cce2b49332a68f1cf43b853458cb614029a1c55d0ed21d6c2f053418bf6158c2f0533f81760b128dfc09d013646fa99ec2f50c4d4cee6b28f4b07da3d3299ccf3d1e9e177c7ac53378ece1e4299ac6f906354cce2e6858aa6631234312532f813a02642a2532da00e199a995c0970052006c04c815903e94ca62fc8666a64f025c00d809b0056098c163532587164c8e04b809b0589219e3b786fa8feb228443388370fea4c44129932102720c2418d86ff0f5a4c7a990c097013207d298fc64f0cbd4c7632b9170a63715742c153198a2641f298bc09d01324c4a98ac4210bcd4c4e2598546a623025c04d82c6a61f006c986c02b04bd4c2e01c80748b43168432353098cf61892983c01b0056098a982d3050cbd0c8e32783230cc24c1633f87aca607128c22f5301813a026437452ff8072477a97ec09725f702640f952f9812e026411681eea5ef1de43dd52f581ba034418252f385d2091c13e52f1a17a058a977c2e325cd4bb65738ad707662b2a126c24d049e191a975c647049e0d72974c093059a1a8a973c23f04f9109e236839907a2438c21352e5822e1282971c061046e19b2970c46f0732166c1e852df8b360f3a96ec1210d3d4b6e02992d6a5b306240b44fd99fb2153c78052d782120aec06052d584220d4c0ef52d38ca2199a968c113041603b2967c113259b083407652cb9f360fdc7d552c985c20ae4963c241055d4676086919ca58b37f40208e568f6b1ed43d052c3895214ca960c587257f403c32f52ad80ce4ab295ec4b90fbd4aee2ae8584a57348d42f152b78c4e4ad633d87a8a5671d243c052b1a41a0f22957cdd3031236e2956c06b0a114aae08a81071ba14aa61f883cea54f015c0ac52a581421a5c14b52a38b7a0a0a950c5df08494a7e869869501454a7689c80a0a537119c34f51a38092468a94cc09b05d603b294bc5f120a54a56177827a8d530fe426586a900ed4a4e08e81211b751aa63548142a52304cc84d528f8c46132c5b2469f80be1a7a946c201038e451c0b2528b8ae64a2632c86468daf0b5c11e831f04e61b5c1b55287860602cc1625285859a08e414d528381d6036413e801f010d4a0631182fe924311ec490527f86a641ba93ec5e324f70d8414a8356a4f31d643df87570ef617f42f0862d0cc949de08480c0a4eb0db418583568c1318243325273817607da938c4490aa149be8038664a4db123c833526b8ab6160a934c55324cf1d943df52658972150a0aec12703bd055e0ae801d02ad498e2fe8666a48b12cc26b524382161282490c39d07c9246e3b387808f971f2c48d49158216030246dc6430b21230e3a3876b0b0218cc266484b8e8e1332402c4b309b91f2e49087a30e6e1f2c461923912291f2e49087a30ea61f2c92188db0a221eac3b2884b100a02ec92252618176497e0ea81f4a487490c26e525d8cb6142a84cc65b06852486490864b21324972482c90524a549763e589210c96198428888db24b712c426c52598cb605d41a15255854a0d72929c5fd0bc944762b585ee922310cc2a049058eb61cd2478c75f0aa1224e28f90628fbf07542a147cba23a236c3e5851f0fbe420440247cba23a236c09c89210c961f2c0468091012a19743d187a10df21d4c3bf9007248614d433488f106c220140a48151112607542a38359060e190c188831b006a094c21d8911246e164448252438122025425384b324854476490864b0a22447409c851124ae23c492992551009495e04880952456) (q (ReplayFast.packedGroup 6 0xe541e653c988fe0bb42f5861a8cdf4f243375431890a50be10c854ca6f708f49bd542d9f523ed42ef8f6ca5770edc95d47c987e21f22a15d42918d617ec63854298bfe17f463254278cb215a42e05425876e0ed4564529d80724a7229dc1350a7540d603281052069508e35b8168a84301342079374a83b08dc16d826aa4170414905541b940e28341db8a08a83312cc2a1541381ee11ac87d540b8aea00d2340c64b0d0150261cb84490845501e1ae837aa7f716a49c353ed8222103c042506d848e41b294ec0f1253a01d2791c32f22353c6e78d82891e454e7e086939e9e6311f479853e18aee10c42f753df93ce0964506433d813a019c19e8337212e191c1d28034a3ff049419591fe8c3308fc14146178c2e03ac30c53d9854a0b0a9c8c5ff0cce1eec382876d064218d42ce53698c76190484b91fd85c609f28a3d147039144061fa844f008a11a41ca93950e4219d428983bea173043c9cf4ed58c9a156c9b4865e9a8b351432f480d8a221f922e4c59b27210ea62e483a927be019ca0383ed07e23aa22e4c80d1daa17241f3852b1e0b04e49eb4edd9dba1eaa425c4a910951a0634086649c0308dc7004efb8de60bea774c53d03c136ae0fe80ff0d3d354612f8590901b4f7c1d48ee900ca3c14a048ed51b5617244068efb036a35440be811d217247f418f86b90e1e485a85cc06507023662365c0f30d953c161c58daa9df701a4032940b1acd3ba69ef83a907e20fb42e48ed51b5606d40be80691dd23d7c1f683f1023a0e2ca0e8f7e9dd30fb40358dae9dab0f9c07280d309463b549f683a89dbb1d942ab4ed58b9204e49fd925b0a1e504a766c645069136ae03293e127be362c1d48d8787d2361a1d4d419075201ac1f38daa87530e341d44de3a7ae40e23e4cfc907ee3f821d4c06b28363ba41d4838b1dc50ea62e4941b283201ac0338e7b023a04e49ec80691daa4404341868521721a4407d803b00b6050ca108f071df60ec41d480a3282e378c76e91431d9a4b8c04a87c908b23c12a10c06b090e0fdc6d7541ba7be506ca0c85c9031601ac0348067101a3d847568f83023a5072a0fc68b0dea0beaa0ed1010d061ac43cc541b87164f7c035880d1f3d3c8e1438f22a833019403583e7274220346d25417812608f4338541581e6028aa09c51b11c550460a186ab0d8546ce02080f32365503e32084dca81b4f5c2954d5180d601946a7cd4f1aa60fa46a8540b87d235b2a04cd7b07d23602a03c06700ca34ec69fc3e91a7d501695a8624a8070c7c3ca54018cae142a9ffc5690b154ff63d48662a7f308dc135472b80d6019c320863b0a150ff639583fca7ef191431f850a9f2f4fdc6c483f91f2d4fde1f983eb1b0d4fb61f683f327d70fc47e853dd81f60a24167872d0d3e1a0c0018074a73708f413250ef85aa43ba77ec7b522453806142939a9b6707549cb4daf9df60fc477e4daba77e4f726afc65d1a8b18e43d045c987ce03940698065101a38042e484a31a5d1b1639290f3208a43e400581648b93380440683e701ca034c03580650b92128c6d245c9a7da4fac700880d07ce4fdc9fc86c527fa166c2e446c587ce039407180e101a601a403380650046006401284a31b5e35b469f8d5f1b5a36cc95384d509d236c4131834d0bae16242ca86470a9a1874193852d0bb636642138dab0a7a17ac6a28d77024208f436253fd81ca034c0348065094635b22e4c5f9101a38049f583e701ca034c035806900ca006401285c9094636bc6af8dad04c6175c27485890b9517262fc880d00d601a42e285c8a7ef203470083e701ca034c03293f7035e38049fdc06501ca034c1f3880d094636b29fcc0e501a60f9c0328e01101a4fde2518d8aa7d738041f380e501a6128c9f553f58ad216329f9c6410c76141a6c2cd851ae11cae39587aaa7d70194406825307ce36c49f4c5d90bae4f9e2b485909e6314f42a64e01901a0f9c034806727c24f9c9f581af1e624fcc1f68e0127423d7c9f48ea8a1b3024486c4e01835e039407080d300d2128c77e8f5f071208cc0f682871efe4fd470053f3835e039407080d300d601a49f984a31ec23c1c1438389046607b47c18e0727eb0b3c8a453f381ca034c035806900ce128c7b08ead27d30a1c0c287ce9e634f9c9f583e727c206bc40680e501a601ac03480671e620fb41a6831d07160e342518f611d5a3c1c3ca8f829e630f9c4068f3127ce4fac1f393e1035e14ac28693e9101a009491185890aa20d343af93650df20c1c18d4f3181ca034c2518f30a7e30b6c8ad53eba7d60fcc1f6880d07ce039406984a31fa14fbe865826ca7d74f9c9f593ed8a36143c28e88e30fca053440953eb901a0f9c07280d300d64fb29f4c80d27d24faa9f6c4a31fbd4fae1f380e501a601ac2518fe0a7d320341f380e501a60fb42518fd48b934f9448c45c58b9218ec2e253e7901a0f9c07280d300d64f9c2518e64a7cf20341f383ed2742397a9f2d0610cc54f8e1f68f98a7c320341f393dd07da3e649efc3e727414f7603593a11f3d4f6e3588162a7b301ac0338e7b030238aa9ebc4b109b94f563258664919b10cc2f7480d8916124c24388cd101a21549e9c0bb08c54f462528662a79f0e6421152dd84024b729e6c7ab043a1d942a951b3814646cc0a153cba77e36229e4c015000a487a9e3c03f00ee) (ReplayFast.packedGroup 6 0x2e1aac0d5810b22094c32f87a30df23c1418d5589a8aa3f4cac48b732b1a2dc2ac9c50d280a1982ac6c5fd083a448c3d187a90efe19eca31862516da124c9998b3eab13515420e9351171e5234590955b170615a4184859104a6448c3d187a50df2558c18d86452ad955de14a9576aa9740f412f548da4ea5234220954b08855606320958ca91b54dc93a948d01ae03ac22283a3074a135cac0858b28ff102c2515461838a14da7e9ca112aaa51fc5b1958928c20e8c3ef8441171211cc5bc8b55091e0edc7e95589a8fe213cac481d528b610ac2a190710c8a0d641b89298ab131074ac48b8aa8c3110ca30945aaaab2844aa1947f2b2610746658ce92aaa344aac9d47f083a56265b18b6f29ae2e32a3fd58928fd54f693a836d2a793b7676e865ea8ff51fc5c54bd98c96193c5ec547fa8fe135c2868b890cc61eac3b291bd168a56462498550a8ff10743228b6f171a51fcab1558f97122e348958b44ab1b1374321856f074a55fc222812701d211ccac081e0ab171d4c29b5589a8aa2842ab0cce32ac233c2ac3c259154d56168368356ab0702dc231558188c607ac26e557f86ba0d6417582b0aafb122c2a8557b9ea20a246c5557986164d92abbc36106b555d63218356aae7403c32e4a93a2f62a4aab8cb250c9e45ec554556f8cae191aab6c13909b955ae29484d8aad31e043b6859caacf12ccab2c05709b9558e3aa87bb0a6a530ea619090aac31814a3190b325a55236a4682b0aabf4184846555da57e4d6aa3cd47928c5556ea3190b32aa5556611681f6aaaf0edc1da8c3ea91b15bca465555a9ae2e2aaa9c6050ca21992aa8d22f0e7211426afc3091abd553e1db88c2aa9b0a54163554b81d600cc1585529838a0d6a85bc29524e9131e1db855d063254a495d84c7216d552612c8aa8aa8f007c89347438e861e82aa2c55b0c9a4042aa1c1d50a8619043229541a0ba1642a9fc53f0c8d54f68369450aa77193432f538187464e02a9ccb93170a518e2b186050bc15186a3094631e4a07540f981f5045a0562a9bc30b06da0d62a30c02f00625182a9ac055017d54ce17a82c2aa630bd4162552f874a15eaa96d24f0aad54ae12c926aaa5319843d1876b0e8e1324266552784b22ba2a92c6570b81548e1ce847b087d54863228358aa3f0d74a8ec35704220782a8dc0b9058954661d18135207e1112a8bc47309ae12d42598444aa2b4f4ca89c4730945536606b80d929b1544632b85caaa1f02747ff84d6aa1b052401a550b888a11cc23149a58a36147c4d2550980621112a83c7810ece4d6aa82c3a9117522de1d488b6aa074fa42c9550181d205eaa7fc22d24e553f60888086a9f700c40108158a9f302ec923c511248e198aa7bc02f213553d609f94f386120c6aa78c49901d9538e01394e2a9df12ec01a467d827e19f2a76c175289553ae3ad878ca9d30d5432354e7844a03b2a72c1cd03e5538e0728444a9c30e9422252478f461eac3a38765248d537e08a81f2a9bb479c3ac87bf0cc935162b1864d1a891dc63a68770a9b7093c120858ca9b30adc0198444a9af192c288923123cd5356a5d94d3a8fe1eeaa68c5ff2145533e1a194cd841e04b40f054cb8c6e133aa64c1150945531e23f861ca98b1e8c33152b3a566133aa61c361038a0d62844d08923cd53063bf94bf8f1e1892a5ec4930c4952ee32885ff0cc952e62ae944ea96f0a142ce54b3a9663322a5ac379068552ce2ff8cc0a96317f43028c66a95f17f43028cc2a95b04fc4a854ab8ea614c2a54c0350626529e25e8646a94b12f40bb925ca947230c3d151538206454aa50c55d22f5527e9658d8ca93b1d443ae549b8042098aa4cc51109a5525e09f8998a92b009407182b6a9270c0c16454918bf6331a3dac7b50cc1523e2fe8680a91b09042c8548ba85231b2a44c0e30069521e2fe90a2a90b12642315483a4a617f43bd87bd0ccd520612e8590a8ff1e94891547d8bfe4b4aa3dc34b067d51e691a9366a8ef143c2888c60a8eb192c8085473a46a494a455c3a9115551c612382e9056d3f66176861c9cdf0ea43fb4e318a1a39bc2a78fd9099638c2737cfd3099639ba375c2d10dd547ee10b91fa8de303d4378546f81fe02829cec0fd27394a0608192808daf081436b467781fa19da3e4c4870f9140d604b9034a8db010c051541780c2505a9a8c5fd26a14b7e23892dea5a30b94968528d82424a32a35c117060951a602080a0a3c303dc8f0546785ae0a5a827c0ff209d1ede23787b68f630b643d847af80721ebaa22c249288950262339408a73f06cc9cf4f3184263cc2774c2131dd151960209414a5470bc495151d5821e47523cfc05f0f3d029607880a48a77084c29d53698b4a4da29bac04d26e948161099204a0e717a4839501585d24052792cf250182518e00f802128c30ac4075843ea8bf166c337545d83aa1512a2dc1d528b3150c322835c9e4b035c06c82b1006610fa6bfc48505da03b26aecd7f1aba0a247924d7f850a0a1c6bf5457891e1542a2ac1d52831514e11f827aa8a30c2c1a0544f84b2160aa26c62d0bcd512e2938508a8930b8c1405447805e0074131469b8d36000400792b0a88b0ca413f5443847e09faa20c72d001e0f22a1fc43d236950f691a8660a877190c2e354398c564ad4331543781f619baa1ac6450689444e0289112a867)))) (q (q (ReplayFast.packedGroup 6 0x170a5aacbd917122db45aa527196c62da45a68fa716c9163e2e6858ea47711f421f51e9ab024ad49b34fa58ad256fa5b6c48f20c51d8609f931887730c8c1dc876116e52c6ea92884385e209ea3b0cb5917263e945c543b990ca0c8c91d876116ba2dbc8f48b1b0612193c28886610f42401c3d1877f0e8e1be44218845169e2dd49388633095612b45b6949906360ee4a2685fd16e151362f1866705ae50f611c86730dce0a5a5b6c4a716ea04fc4b885272aa62db42b485cd07ba195ca9285070a0205cc88a52718f36158c917d33316d947a64328b5d0a222dbc185927516ea0a54836864b23d2129c319928916da1814a1e85e2a3d3192c288866106da1e8c3d08747099e04fc18b89710c720d2c2b194510cb22db280bc241202d1d8619187612b6d212e336871507811d8628884a9289a56f43b0842129ae2c94327922f23d11d862888bd9171a48bc33087610f4649c4425544d8a2212a4a9b9275038a0a54aca8b8d16b6108480687550eae48bc3bd944ca4e3144493894d6ab830d2c92c55bf87ba5492adbd5b710ca2d8c2108b6926a22d92adbc8651699567e08f95b8aaa3193c831549da10a44d291dd49d06462194adb955116e62e2c5ac923b16915546288955116362cfc5a7864f2b3d554628895bd2b7e2c945a58b8d0c9e0ec424584212aa156fe288864b29ae48bc21087612afa2d12adec4a90a222c5c5ad8b550612193caddd4d7245e19843dd87a30cca17743cd55b9838e434c00b55b796d22d345b38b3d2b5f192c28d959f8916418a91dc4210762122c8f3923b08a15276191949d10ca2d9ca9b95b7038a0d2c95c8b7317162d64acf8b48a93b0c8ca4e9537038a56baadbd27520da56d61b695b38cb65142acac5112b2956be28886630f461ea43a9867b2b5e2e345ad8b752b6312a480655afa5862dbc5b88b4f2b5b123ca9455958c9648c2a4ec865064654dc0e28b6316ba2d3459e84210916146ca4e556189ea191a944c5692511555621094d6a46348c496152b98a262712395d2b90cbd0c8e19195ab0b22417c05b805703e90c8e0ea948706461cac2c55487804202dc810432386461caca4355398a363142a68c51f138d521e2c8914104be4e4618883569fa7194c9c84e318a1e2eb25e1c3090c9e0c82191c3230e5707440e681d5013215bc2b6903f0e565402191c36d06de07340ea80990b22094c12f90a9004a00cc81080b103d603b4aca832307c65442191c5d707b2125c22d838706463cc47188fd286473cc420e836d06c207540e295551fa60c8cab084a90a6e1d5c3bd953886472f4c33187a30df21d4c9158bc306120c8c18d815f027e512ca434bc3978a2f0ca688bc8ab2b5654a63845aab57190c2b7957e938b26ac28789c4aa87036caa15303812e027406880df26051f5e1d487d6ab53538c1ab42a7804a094415380ecab4f0264015957eab4b045484951839d363d4c6c68f6f1ca63e3c16d831f030203ec8c14bd38c96193c3268bd2a90f19743d1875324562734a4389c8ab47128c22d559f8842122ca4e559b8ac617ec2f1549d8aa2527429a472b8a9a1caaac9c2e102120c12a86c35906b6026ca71550b8132026c1ad5501a9c600d40e8957ea9c70c441898034a91b03ac06c8304a803414c22095010a154086a858460a02f0b841584d51874e00d261dc35720e6191a432c86509660754a2a84dd02a2135c2748c3b2afe190c6a84fe98bfa123c80b4b818bfa4f52432cb8110c93e962109351171d30ee188856f0c8d2e06a008b811f4a12c426b84e709d2148c7f4902118762dca810d0212b254b4e2109350a04313740a881490c964b4c2109351291a215442c8569074e566a7f4c4b109ae148cac78b8a9f4b116c8de902097032e04432cb93171a50047f4886117222dd45ad8865091e1084258908109ae13742918151093654347d2957906993fa6a0294010cc61eac3b28fe8a80b14348dd4c3b98762dc47d3c5fd091e538a61dcc8b1f4e30ec2fe8493280a4232acec48b168d4b4e5ab8707167549f62b1860524fa4b4aaa0c51f0a3642044d34b8197022dcc5c0940117165504ac9cb8f26a210845ac554188b63fa424387630cf62e3ca94c5fd0c49453631783610bc614cc14a95289fd3116c23084870aa2143426b84df0c8219140f5954097035004325959f17022dbc5b88b4f0bfa123c7f45017a29a4f527f4c4b12b26135a7d3c51f210226c25c0c64b17023e9c2fe93510e0e4f542108b3b0f7656843d2901712d93e9e5ab8421291a15a4abc8fa716ae568c7f4848b2b3a2d1aad1c49b2b3b56841a64b819712563c5aa848f2b3a2e042b49579163e56844ba851f20c24062ad0c14d0a52137aacec64b2b3955660a69558ab3f500422d84870c96567c32f87a10f56401c3b2955327aa15442fe851b17064ccc5a3559f8c962e24ac79333170256762ff9066aa1b19042b7856d2a1a1372acdc0350622191aaccc56f0ad24e22acbc1c52019565623c86172666128aac6c7910f4a197aac4d2b7224556062ff8624a8030274a00847d1e621534aa1c0e7043241da7e9cfd3083a5004aa18b6516ba4d445b454e3a80a448aa46d3512ab62e0aa00d45529c6414c7e9841d2b122e4c5c8948d164a0c2432795810882110c0748033006200841d1950f09ba14340a6866102f61e8c3bf93412802) (ReplayFast.packedGroup 6 0x7542a383130f421eac80387650cd2154c1b0821d06b641dcae481f301c61822305c64b2b750a9e1918679038e065c840860b0646065c0e382a716d62dfc32586610f42401c5c08b828cf30a9c0e3819706462dfc22a8b6b0c9630ec5af460b8a3e25ca22ac51116bd071e1918b7d032f065c0e38455237a563a22ac1971715071e0cb8455038e14445b141c790b60c2c22a819717b2182c5b78b8d10a221345b18b1f0952357c330855f0ac21e8c3d087470ea6401c89a84cf258642441de813d038d182e42d819708aa4c0432281d50a8e0c2c5ec8313171a213c33087a10f56401c3b290910aa60d8410e835b2b9207cc304d5d91e49071e10195b8832f216c18583130622190c32293fd032e2454a058a93038e523c59041c78aba192c6af8661291e1e8c3d087ab0ea61dfc8038765246e2dc4257860927aa42442a985510c1619e40ff810110b2215442981c695271574ab84915a7fa157448a851116d2192c8bd8a9a922b065c9fe855d10b60c2c82e8a930aba192c8bd8d5f291e2a6c2548b70838f033c86981c70a6a1074926907f0069218616f811f2289131eade9400832f4ff442d830b06260c4431f864503aa151c0cb84dd02a2131c28693bb2a1d131e0ea8547083a1574aa19081260225ec4308b252a1e00d480c8523085e1e8c5a58b5b0ed64d5a0cbc1d510b619142a3841d257a15242a5930127fa0c2c189863f098e143428d851f0a224edc8f7822d2bb207c40f995230296141c48a8197082a2cf28f7c17b1346271c283955b23dd131e0ea86450a8e107418583132aee131c549c55d164a192c54944c783aa19142a3841d060e193c330950116d2218426395d916b555deae4821d045e154c3af875d0efe401c916829506b60d841b7909110c203b2aa1c64b0cc254063d187a10efe401c91695772121502e28684d6a0bb41745b453fd88aa216c1858b231726194c8de8b8f169217f42499066a29b195c32389758ae6502a4b8c1d506b1216e42d89710a3e14448a6897521022d8a8a6c85b12e2144428f850d0aba4534325917b27fa420454d54c3a9a62e029fed1bb12dd453642d89710a3e550c840897a92e325c442d914d27fa192c33092310c6645ec55153fd971a453642d855d229a192ca47917b15492e0e32593fd094e12a45b286612b4e1e8c3d0877f200e215493e909117060d8432b8357249a0934a808646a7fb192c9188660a29b453442d52eb895248c63d187a10ea6401ca61853298771ed41b08359038a48c24b8c85b054e30ec84092eb0a3e25c2975c2a716de0a9c42d855d2bca3ce69fe858298770a9c5b7885b2a86192c1538c3a898f19843d18747076e131c2694c3b8aba45ec54e47b58c961ed242dc32308aa57cc29684b110b60db493a95370cb609840e6824d18760ac4075854d17262e2c55382591e7217f45c7485b89622e4c97581c517162c8c2ae865310b60a541ab83610cd21ee43de87530cf614d42ef91bd171e52f45a452eb86b20d749758361052a192432b86690f721dfc5c58b850c0a5772af9cb73054f569c15355ef8a1a496aac2c52324b5550e22a8b69171a14448a6d549201d41765ba84a91abe2c9222ad5ef16ce2e4c5c5855d20ba19141858b2308aa2dcc25487790eaa1e043dd914d171d11565c5855d172607543ef85472a86152420e845506b60a5442dd0b3171d115642f885b06c20dbc84380ed0f7241c4117873716b207cc1db809f08a941765c58b9320ba2dcc25495f3038a4b0c3aa87570eb21d243bd87bf0ec249f44bc8b850ef22c8c1b6834b0cb256123bcc3090ca61de2af9d53706b22c8c1b083090ca64bdc843505d90be0a9e0ea835d20ba55fc83681d506ba093c019835906e24af425c85490a8e0a9c838843eabe312ec2b9956ea2434b0c8909086a16717f458b90b30bc557be1918b7cabdb1c4c34753fd8ede4ff2a83d5072bb9403e80786629abf193c6af500fa01e4c6aaf5c3b7076a3102af4c2950bcd4cb6996878cab0b0c2cac29450abcf02dc0fb5151813a4542aecc1d5085e5764a7155e584b22a72af1c1c503e123c628788f090cf0c6c433944ea4d349a433455e1abba42cc33555df8c5e14ca8a6c55d0bfa19ac8a68664abbb15742f146798c0a19e2975d2eb2afd576e21794e2abb3052c05b81f491e3124c47855018ae65402aebc10d03ed57562b186550bf6574e134859caba306640cf81f0a9e3125ca78531383aa4c4aae7c42108a157361db91350ee2161a7e7c5050a0e12042a6444b87623f447e7844b1c05572e2468450ab9307c40f9805302b1571e2499438ab8b1474627544da89a154284ec41d2139570e25d83d5074d56f623e8440ab6f12ec32355ab8bfa5622acec41d08b556563bf900724f95546247959caa4b0ec4245850f293951363b28796a63317ec64f5271891e122c626523fa0da3fa6196835696ab06d491f486586c251f21dcc48f2aa10c8e19183b903aa54dc4328b8b16b22e4c5c78b23091e2c5c3dc87bf0e6e1d942aa821d03e612e404f8547083a114a58bc5fd0ca61992432c86507720754a9b832324e214445aa9319162e193c33087a10f56401c3b28b810aa2123c5ad4b17962e3fa4592531996aa56ac5908b9116ae193c33087a10f56401c3b2908727aa554c2a883610bf22e0c245835b06b22d1c836863f0b9a)) (q (ReplayFast.packedGroup 6 0x8c00c815b02b208b40be883104d2237c40183250cfe1f04a5d893091bf246449b80e501c601a403289310c3e17fc6b948038752246449b80e501c601a440189310c3e17fc76d489980d2019c0328e891ade3b5c401c0f903fa088c36686870d6a01dc00181648b2f195c32d864909d2200c48c88710612238c03580690046006445b85270fca056444e859711f24af44094597827e1d842548e411cce165c3a248038c92143433083a909d2195c32d880311fe23bc44c88f711be149c45948df8f461d1c46f87610fc5226627492bd113123be011801902b60ea407080d30fee149c3e6c2330f9a0d349d848038752236445885270fba19f44778891257a200a47fc6490a1a19843d0900711fe52ec47448ff8c92143433087a1200e0ea4274965f0a4e599445187eb10324af433e88feaccb192428686612cc71e84b30d0072975597ea5d88baacbb148c9dd4d57830205fc6ab565b8c8618ec1a24d899aca166c6c45659861648f2b2bd5dd04a60a54161540fa81e1642b2ad241054a55d2a37c04128dd4e76234939ca5030b4c940565182fe5942a36c0bb08c140d610c9034a8d303d4a3652e181e651a286fc05f21bd484e0ff92128d8b017c36250f18b364b848788270aca7166c87e85c8aca307f4b03564f87ee00fc03b564d8db21a2403a800504d94ac60c2939d07e241143cc801300064ac296ec09125b9592e028908aac930c0c18080ecac8f013c04256458ed6161ab21c5f90c49590608a9116ac7f0b9c967563d8a22146c625563b9ca636340c08e9aac730b241638301056d58de15c837d06b5524e0579492ac6b039c074861cac6717c480a85caac63025c04e8460ac5f24848f6845aac5b05dc1a255bbaae256eab15c63d0c7e04dab0dd4e3006a05140e884bd2c3558a608280c0ac2315b42c5422b81aa08acb0846eb81ea1baaa44c0dd291134de0c5817f1a6d589e321863b0685482636086849c6315042a39209042603b25d1cba31c6158962b7825b0b19536ea6d82b6ac47081c84d562183ee07cc09392a6abe74c04af9561f806a0744a86561d89760e9ab0dc16f026d58661859094a53b3634795929d050e3d4aadbc65b2b6d585e79b8db5050e3da29d9c5111155389e7138d4d276634a2b0ac4b509b9529e32b94a6ac27026404d835ca9ef53dc1575611a13607cab07c21906b15836ab893629717074c5c5536389724d8ab05c2e105ce17c2b04c6430b1556f6107812d02f54896108909a9c5f00bc9124e218a2256f26a0c56d0b2134c66a08e2f1a6206147105607823a059273fc511132135066aa8d41031639fa6aac17f03023552b02c2eb056d580e2ef829aac030e8c21e55ff8c8216425d1c51b174519e632286430cf147be334908723dd57f66c68f6f05123d4aafdd3b7255957e6177827cabef12041f255f59e2236d47c48eb90f2a3da20e5c1cb03e2082409b4f83887644726c0cd811efe0fb47c155f3806a576e26081d32bb648ec2a355db8a82150c21f81d3207d576607695c58a96073c2a14ba3974614445d64f218cb255c43234d79807601da6accd791ab23c8478c55bd8a362f8aaddc65b294d56e62888b3caae30c34ab855a78656191aac7cb492aef143c5b354e789e213943234d79a9ce35e2ab8c30f0069550e23b849c904b0ea4412553985e209f2a82c5110a3e268a9eec06127b94ae631784cc938b4ae4ae289c4aa03074c2a354e785160a146b24225839e08940f854d39b223dcca5fc2891ead51660e58145044a07baa05c65b097a0c3c323526da4da1444a9c421b82e6086a84ac65b2129500605d845ea7fb05d419f529d9b1a4a746fd53a38c8a0d02718ce31177d2e662888b98a4db31dc2878cd2a3df19445e84d799e7e3c846bc469b80c61a6a8e3c1cf0a8d41de0bc925ca0bb04a409586469e4b04d43234ea98456539a0d4c1f3035207d2753c12f0a0d2e0e2458b829a7702bc0f94b8b8982150a2cbc5970c712e0e1d8850f1fa12346a6993d4804f15ac15285f10bea11fc04e85f924ea2d8c5c1863f1d4e009c0ea94591a760d6c8e188d10a1a2e2a468c93711a224c4438865324d9009e0138ea7854a15ac2fa85f108fe2d8c5c1863f013a02eca40933f0862538c81293a30b9a128c2314b8b96c617e40ea945906b6470c8db93a30b9a1a04a824027854a15ac2fa85f108fe2d8c5c183130c7e191493a809d204610f4013858b1abe0d6c0e680ed06020b140f48391069a0a945b18d5f06b6073407686150bae149c15292751715357e1b791c69a772d8c0ea945906b64edc8e14c3b839a0d6a5c5c501122a141c0b9854c970702741ae8357039a07541b780ed004e10f45bcc385267d2d8e057830305892c862fe90668c1318249314b1fa2f62baa2e1c6570b852a4e7548d3b07e23a9a48ac50723b21402426c645249a0754426485b8aba4d5a42cc64b0c9e2f7241cc3a91071213e14a884e90ab07542a348538c7a135a427c41d0bcd213632293172bb6151a33cc3a729c5182e2ae85e08c1349ecaee43238bfa4adc84641c7876e071a153c76b297d071e1da8c42832f0c8c0cb8b79054e1914304940b0646071c0cb8b7f0c9619843d0900717022dea304c323054e0c1c0e3819716fe182422a8b6b16be12a430546098646071c0cb84550646065c0e382a716fe4c0432586610c8a) (q (ReplayFast.packedGroup 6 0x39aeb3c8e6b089a3742b3cc44f0892373a8cfc0fd233e59e2ba2c18502d15d0e01083e4ae83047486f52ff81e24bfab9fc72f084959e62249678a25b44b424a573d8d3e1b1400983c8ae773cb47ab82871b215ce61ae821106ad25264a4813f14bd5cde32185e9280d5cd612993d8ae67153498080ecae6306dc8c6572f8222591ab96c4cb07d6268ab95c3f107d2368ab94c10f036e022ab93c4b12add58de04c834b2c6e1fd2a1dc48f0aad470631f86430b81248e8e085f2922f18fca1d48f3835a0552462c9171226248c47992d31189472604d809923915c9604e809b0be95c8e87983caad6f1ca4b5b5721806600c418a56e18ad25b820efc031097e151c0ef8540ae3f02cc164811708c555ceab9935aae3b08b40a69272ae375c6c15095a8ae3700d40ee950cae3310bc230484d83aa21340f9838706b15c5e18992a6ae2b15ac01882a5062649048da835d08fe077421e5713813602748da5517854a4f64a74c2c7021202faa70c56f04b61642a2ac0bb27a651b4a8b847328aa4084a7084b52c22102c2eb84a3022a045c32b81f329d20b12a2ad3d3017651540ea81f3237a464ab88c42d08b55c3e17985f0a34b11fc8d2570d891e26e289cd13901495c2e21685eeae135a2cb74570794fa5c1612c89feae0709644fe534788ae4d1c2c3570183aa54dab7fd15f1fb1127e22c810b08e6127ab7ec3192a895bee1529274adf30b3c13656f7802a09b2b7ac69128c95bce38f8714ade30814b0356ef81fa593aa3bd4771979311ea3b8c46937f147c4df56ed827e299276dc0491db542be08190aeadd719641a456e98b8654441ee85d8adcf15c42f855d38caa574ab72cf571d3e0c7c7c9472b8ac617ec395565785ea595ab71c5f12dc35a2c2e556df85de4a92b6ec3a30a721112b6dd05d00695b664619250ada7191c2e590972da55b5e2ed842108863f32b6ac2a106b95b4e177833304f556eeadd8034ac7f1214b1f56d188665172b07c48508fa485278fc2132c1d361625c96009ac73c7c6c28d629e3f3c7c14482871e513c7e78f828b1e8d5b3e27292a4ad9b08fc91156cbad260a2ca0f56c989625b1e32d81750a0d4e2e1cb842527160f02b14c04d2c515b16597825915295b0e2fe85e2aa7f54fc1ae56c1854a0d6c1ab864302663ba42fa56ab890a5aaa77dd10b1df55afe2ff865120cd590604d82ed2c815af621783a6a74718f49d156bb847e0ce494a545f88e2517a9e2c03f072e11349e296b981e201e2b5bc1ff02021a92b5acf2d1ee60a147ab55dfa00e1d44aef8664ad67372c6e08dcd08e208dc1ca83eb2ca55ac61f584cb147d5636ac6862aad5f096458e5693807a5a4ab56c03d00ed5aae179861ca76b4ed40c881851d355aa67178152ad4f0a24b2656a580720282b51c12102c95a8682e8152ad3f093415751f784220d4c8fb47dd83fa06143ee569d848e16ac13e569b8a5a0782b4cc24d20dd5a5e2d28646ad2b0c7c0b45693851601d270cc03900ed077e10981de9a6f386469b8d26ad230ce419883909bbb024c0488ddcad1f11ac2388e06a15f0b4c85792808d331c7434c518d82224632b46c0510b16098ab45c24705d209eab44d45300a2035c8645687809e0562b42d22907965a0e007801504c95a069b492ef0b2159ce2358550a35b0c94b39805f235959fe21985468c031804332567d85e20a02b3dc175038159e623384948b8f15cc1f085c6acef19343028664aceb19042a18547074a48eab39c321064a08140b252f7a5ee19a2b38c47d087925be28f851112dd59be5b3851312f10a9e2fe82a726354cde31293370b0159b6114966b86ea0e42b34c7750f790ff61fe865caccf10ec2a05665897a141a87fd47d21fe49aab2fc34b045a0e42b2bc55d0ede1decb2b8582a98353042f0524388b2490aab5c59b1f4550de1679436aa431dac3a3858728f70c6426853cda43a11d428053c185560a740cb50e7840e026408a90e6a2c7040c8b152ad83d607828a7c05d229d486684b827ea41300ec08f80f90392482403b51df88d24e528b3c11100ca08648b3510981360ba40764fd988da0e641e44f8f87f211348ef4eed825a3ba2354c03b0d513b6e1ca83eb09960efa76bd46524321e7a744c40d0222550a733c5eb1fb138660c581851c3139062b585f09ae73d4c18f8f8e923f07fc3ee48ff81f601e247bc571248123be822816491bf0754a9048d985b60d9a458ce9d1dda363a44cc41d0bdd2246034806728f522160a6956a8ffb17e434047e38b361a023eec0f90446442403b47c187da3f522cbc5970f8246f445b47c18b2e195c1d487c1237a22c23e0c5970c7a46f41d488bb09ae5994459467f843a200a2cbc0e501c2165c956854d0cae192431f806700ca008c00c867f0f821f8c48f88d90fba144440187b5043a0d840dd889112e2056a3f1c7fd0fb21fac28886810bfe1f8a3fec3a90ffa196c31f806b00ce01940118019037604e40ad88850a22493c44c8551090e10549e0488591d23bf41b0897111091ff610e864910061f6411687fc9007144488f47c18cfe165c324806700ca008c00c817d0a3e056433093cd1a6119fe07280e10b2e4ab42a6863f01a6019c03288e30cfe1f043f2813f0a2634c444e8e5306fe25c411947c180ce01940dd822d102519fe32d88710612195c48c89370c92) (ReplayFast.packedGroup 6 0xb1abedc1f905be11c46ea82131b764a4c04890deafb3375c68b80f901ce4e149738dcd0b2a16ac6ec84712faf483c6e557d5ad16024c6e157d3863a09eabc0c5b11bad5b762f896dcaefb0b646ec82cd1b8a5ed4b56577b85a20b7c6e28dd9022e11e48ae539fad16370a8b2d02f1b7a1044bca502f9bae5df46e69781273e374c81784691baa37442079192a05f372c8178dc12d3a4e54bbd87271b7242d48b2819d063a4674be98dbeaefb1024bbe57d3846e09ac1429780aefb0434bbe57558b2a0ba46e1805f2f5643cc6eb85b11b9a5d541e853af840a017c18f93af21f24414885801104e54ebe005800d275d4e0e16582e305ca37046e4823d063e09cc35b9382a2a7188c8a957d19bb2035c23584711ba237346ea83dd20515f3e160828b152d5f360fe81ff1b720ce46e457cb822e374423497c1af663732b56c10f1a2e044c6de81171ba203bc06b97c11b825ab4be2827caf8f42f4ba256ad81de043c68b81131b7a5f046e080d72d5a3734be3827cad5b044c6de810f1a2e06140fe809300ba045c6e880ef07e25ab46ea86830d0e1cb4bd582d91b925f268db8dd8af8f03bc0878d17022e37440898dbd2f823704124824b1cf25e52be2c4691b9a5f0e27c8dd4af8306140fe828727e25efea0b8dc6af7b05f40c297bb82f636e2bdcc2cd2d955edebb98ffd2f6b16ac6eb57b389f63752ba9d7a91ba15d46bc78dc4a03b371c89e8dbe91df153c36cc4e71ba50a5e16e811111de5d4c6e68475052e5ecc2ca901d2ea2375a14bc0650daa1b64372904502d2059418f92931b9245bc10892991b7e0a5c6e157b3a72645bc6df575385ba166cba9974dae9a372aba9c7250e4e411485a81652ca7004413648ef87ce100c6e68dcb072a11c4ba696530e4a004447754239b7207f4a119695881e375aa11cdcb0222021c8b794231b7e3734142974d1b8e3714392837d208a5a546e4542380a236fc1428dc52ea636e46e3810f011606c46de81fd02fa5ca46eb823700424fec6ec82dd2f2a37441be91ed1b92165418f942304e55ec620485b125060f92bd7c065021e03b2bd6c1ff05a21cb2bd5c09305ae43e2bd4c4011bad5e9e1438dc706623702bd2c0752f4700fc6e557a1840a5e7e6e383311b715e5e9749796af3313ac6dc57978202018c23380952f323714b4e979721f207f46ea8db90a9e5e762758dd2af37121430e57998a9e374c20897291b8d5e5e8798fd8af2b153c6e9569d85960b3416782d31b863704b4e8dd8af27068c6e957919b8a0a2c940578f86fa371abc4d789003e5e36043978b8812375abc4c24b049239e408681111ba65da46e85167a2ce3752bbdd02f1b820b3c086939f1ba6372c6e381b122da022c6df840f046e0a146e891df0e4e42d413587b1863e1ec2817d77b1bb20bc42d5827d003e40babbdd77f1b8a5dec08690c9021a372c2388065004201446df97891b824e7c0458dd307ce103c9ca8dd10e4243cc31181030dca1d0424a84471cd63754106847d247644242ed92851b855e26142974d0b361c9c85a9392af0f103c0455785890a3752bc1c0fd00f15e066e2977f8712371abbec08b2ef706c46e3502fa05e371a974c3e91b951e1e9f58dc1047e040c3c390f30e2e11c403197770b2a4bcc9738dc305de4ba46e482051b7209fcbbcc3311b8d5ddebaa878aaa8f551c0435775a8a636fabb9c32d1b8d4e6e049939aaee3024c04a8dc31b9e11cc94c576fa1d6375abb6c2850512375c6df8d1727d643ac6e853eb9bae5d8468b8dc727d645b4bb5cdd32ed3153c6de57678b3611c4879910b079600542e457659ba65d8e0db8dc6aec3040c16e828907e2517a8b3c46d08d2373c6e8809d22cd5d7e29e9052887f183c22385db087d5d766e4837f1b8d456e6dc92af22b55d6e8db8dc904063cc46dd575988d25d643c390f32eaa0f2abacc47d013a01a40fc82d30c4611a430785db2eb20f2c879874122c6111c91d8f31006236ec10181fb040237246de8db905de0ce4076823102f55d661c9903b0a7a36ec10181fb1b920e1c6de575780de371abaac3951b955a3e1458dbea41b0854906817b09d600746e983ef07e6374468b93ed1bad48366e38f238342069468b83f31ba501be0378dbd227e04b46dd82030f630dfc6e4406f83f207ec0ff8dbb1baa372427a84fd00de5b7c6e0406f89f63c8c6e18dcd2b7a068468b81a51ba60fcc0be84f509fa0264033806f1bb20bcc8e1837b06a2480c323406f80de4b7c003920c80df11c42cd823d01260b74030965307960a24390872721e6371485a87b1063a01bc87c968f033e36f40ff941786fa3722037c0f900de36f4a0b811b227d5a3eade8dbb03f647561c48dbca1fb375cba983e71b9610242078dcd2d1e166c1ca90fd23a95d4e08796b7ae9e022a8eacdcb021e024c16e80610b361ec42388395063a45946de8dc723aa06846e4808b07ce103c1e596b71ba15d46010902aae9f06846e3574d8b360e5423883d0852f08e414b53eb836e415a2d0c5a70b4136b605781f69b4336b49f58da09b5b0fa41f68dac938b2714a82c51b2a0925164a28511129d5d2e1458f368e8b577c3a24e7989da138c32344f989e613e484b4d4d9dd635340c48e78ae9340045e75747972614445b44e178312063c0c88e16a20f03e4883566f92de59bab3cd5712131))))) (q (q (q (ReplayFast.packedGroup 6 0x17c2dd8001000e000c01e81631b7e1aec35a92ef0e5216543c58dcd0b7a376420bc46b05be43e219ec28911fd01666e58dcd072a11a4031809d07ce16ec10a847d300a3764bbf8dbd00b2019408797af22ba1c8c1728dc11b8637242cd81ff2e465eaa02cc09d08fa60146ec977f1b7a37346e58487042a345c20b8415241e16542cd8dc125de0b8c8ae93691b7e0164979944904fa370c01796ad2dba0cf46dc520f88d216ec907580588fa37346e58487042a0b9cbd78415300a5dfc6de5805842a11f417397af1a2e11a42dd98070b2a483ec02920eb00f11a403185bb279246dc6e18dc9012607fc16b90f90d0e593cc02c1852f315da68179768b00716546eb84110bad5aceb599764b003103c4778dd4a22f0b9c88b57ff850a5dbc6df57fb872a11c41f5859507961ca4346803f2ff236f4bfd8dc12efe5db46e257fb807e0e5423883eb0b2a0f2c394868d21e6018c28697fb1b8a03ec14580771b7e4abc89e83311b925a2c03797ab1b855fee1f5803f23aa5fe607c819100ed43de1f490f6ac070b64b0157f3a5e63702477c11120511b1636283c8852f0a5c0108dd7205640bc4778dbcafe33744bb5d02f2ed50a5eafb82972fd75e046e04297a05e36f414b88ef91de3742bf4cdc90702371a14bc4fb052e37649fd8dd6a84742d49bd4297a05e36f46dc81fd28460a5a1b5d0450d125f6210acdd5042a373436c836b1ba237541069768afcf0b6c9d757e5830e374abf1d0f90d0e5f66b278dca8b7703f408085baaf4f10146eb513787d246e210ad13706d6374423482151b8207e4bd38dd32fca36f40808dd50432084c6e48dbb25260b6c18f809121be05f40c28d172fb25f862088dd6afb3035404557a786d6374423482151b825e9c6de902f040e082c68b8dbb1b9203f43d957a7aff60dae6eb836b1a2e51ae2079788a83b0684045436bafd60dac89bcdb9042e3752876c4a30816374a1b5cdd701d203541b5947f2fc10dae10a8dc106d644dc6dd82131ba90dae10a8dc1063e0b6c0fc80e901ce1ae4822870f216a507414382891b7e37146e3946b07120ae46de8dc306d603e4049823d26f643b42ca90251bb1507610a8dc1063e07e407393f1283a42c407d8dbf1b86371415c946aaf1303a4b7bc0d509455b3e12682b6a3a35e8c03c50bf81fe03ec2ddcdbd205e345a10ad0bf042a345cbbc97e6842b42fc07382152dee5f846ec8dc706620a042dd96ce842b5e8c85f82091b7a03e410a8dc92f4e039c03a86830dc6474413d968b046a519c6e151d1aef242febd38db92fb23764bc48d1723a25bdc85f97e2af1336e406a902f1b7a375cbf99788afb75dcc6e45789afce5f646ec8db92f125f6c6e6578981ce5e2496cc5b104f94746bec8dd91b725e9c0fc80e71a2e5bdcbf180f923a2374c96c90450d1201ec03a83f3007a375c6e693851b7d5f66bf880d5003e5f6486497632ff15f66bec8d171b7208740c291d103765fa2becc23f048e0924bd38dbd040e082c1af8dc707120b0454a51d19a2e5e9c07c81852fb23764bf8823f1b7e00f403a86830d161ac437a97ff23a23722bffc1f904224a4c0b257d99a2e0614bef97ff007a5f646df57ff830a5e9c85f80f903f25ffc03a800b25e15ffeb7b805d2f4e07e407c90bf21a2435c6dd82df04223722bfcd7e7205e5fd61a581bcafcf40bcbd380e704f65a2c1248dd50432084c0f7835f13d55e9e06a80e72fea36e4bf397a72ff209ec00f974fae9e4322bfcd7f52f3d5f9ebfa8db901aa039c0be97e71a2e432400f977904f55f9ebfa8db901ce5bdc6ec8dc72fce0cc4a2957f5aff25fd468b97a7030a5f8abfec6bb0e520f3abfcc0d501ce09ec00f823f2ff205f48648d172dee5f9c6ec57f981ce09ec124824b003e0354bd3902f010e36f4bfc8e790806374cbfdc54f1ba15fe607382812f6a3734073827b003e0354bd380872d16370c04981f91bb211c416c8dd707ce40bc6de840f1ba20404b9e57f5afea40bc6de80d51bae16ac2d88dd91b9a5f6cbf9c17d030e022c2088dd2afb7035418e902f1b7a5f6c6e8840f2fe6022abedc1012fb65faabfbc05104c615a4b4657f581aa039c13e8281003e4324bf9c34b1b8d5f762388dd8af4f039c68b97dd25ce0a046df97a72fe636e2beecdd71a2e16542d585b11bb2373423897dd1b7208246de80f92fad5f766ea8219041a5f72bf9cd171b8e0a2c6e2838906fa5f76bee8dbcafe3039cbf7d7b504f95fb6a198dcaafd35fa4bf5cdc904323752bf4cd17047e5f9c123824906c25fa46de820706be2552bf4cd17047e5f9c6df803d01f201d434586f523a3461c8e857e79b7e0a2c8e8cdd723a23712b7bd7e12dee5f8ebf28dbcadef375c07381851b72371cb7b8dc106620a0413d85af09ca425ab7bd7e3030a36e42778dcd01f207e402e82151b920b7c1078dbb012243e488590f32fce4b7c1e880732ded5f9e2cd84ef1b995f961068dd4afc75f7cbf0cdd5042e4ababefc4711b9a5a562738dd4a17f0c74b458dc305b2024c073827b047e36fc00f828103f2035485f80872f120f9c6e684712e7a0404b4a8dd0a17f345c85f8dd708e216c46e657dd9a2e039cbee831d28a6371c6df828b07163712beecdd71a2e03e46e480e72fb236fc1458dc523a23764bed8dcd2f8716c4be1827ca3a303542d591d125e6) (ReplayFast.packedGroup 6 0xc7c14492d1aea237228aec0c7019612542ca80711b7213f408d8165208a5934bf5505b9b924a646e1504380e236e40118029042a410a24ac0312efe0f9424a9752a087471408b8dc922ba0c7c6e0449580625dfc1f283e700e236e40118029090e16ec6ea84e72086345c957905b019607f410282011b7a37246dd92d11b8a372cb27868d0e224dec24a844726fa39aa9bdc6232f9143f601f85bb233e12546e7844726f9416e6ea84e700e2410c68b92af0b7636e408d836b02c9410e6ea84e72ed51e763d88dc08d6f372cb278d1682cf5dfc00e904320b637440b394fd1a2d059eb4a86b71b8a42fc018904307ca165425e904b00e213f428292af02ce4114b5397ea8d6f416c6e8803120860f940118029042a1adc08b879d222e5f4282dc03120860f942ca80711b7213f42dd8dd509ce374c8ea8d1721fa059c95783fb1b8a1ae4822905b216a1a246e08077000a09ca8ead02f052e061c6de50fd9baa139c0388167208a4abc3449378a08701c487e90450d125e2c68b91d51b82416c6e297a91ba2410c9bcd0bf2fb1416e01782150d6e0b8c82d51d5af16345c87e90450d121ae485a83e709fa45548ea8dc5018e1ada8eac0711bae101420092af2fb237428aac289067a001413550fd80e236e487e81fd1baa36f48178d1702cf01c46dc811b09ce4abc0b350fd80e236e408d81630d8e345c821d7a7255d1b1e81784072fca36f235bc0711b72017c27e811b0062410c17182e505c237046e48dc3040a024c36390f90b763744bd483e50b2a4de435b937aa08701c46dc84fd023600c40118029042a03b4bd780ef0226345c6de818503fa058c86f9045012200043448dbb00ee04cc09a9042a0b75ab46ec85bd04f9413e171802f2fa51b1e35a816a8c3b44141e3c31d04fd04c6363870f063e465a038d7c1003a187406b80711bb20bc46e082e71b8a413c1768dc30262371c11e84fd04da416c68b8061217e45540968dbb012243f4342869d078e5e8c19e50fd8c3a01c46ec82f305da37246e182f11b8208f43729466a0b70684864504f85125d3c68b41318c3a01c46ec82f11b8201840968dbb05da370c11e82e71b8a42fc8aa80eb012213f408d80310daa442c37286c121f20a6c0e4846d0bb64fb2038d1550c3a04b46dd8091026204bc27e904f1b8a0b841718dc31b825a1403890fd1a2e371c6eb905b2082373282dcdc100c211c434e819f81f24752038d6850daa18748278dc505c63704030812d1b760b941708dc3047a04bc1af9155012213f482d869d2d2e37342cd85c921fa371c68b80f900e236f40cf8996ad2f18748278dc505c637040309155025a36ec04884fd2d0a416c34e85bb1ba203ac01897a907c95a160968dbb0c3a413c6e282e11b860b8c6e0823d22aa03ac27e811b00621b94360829b0392176c2ef93ed8a5a11146e7504fa09e3704017812f0262375c6e3833104fe48362d79696a09f187406b801d209e0a24bb68d172f1a3732827d04f1ba9380685f859b1c0236fc9f5976f1ba1410e1f390431bad413e82784712419413e1338061217e455430e80eb025a36ec0488131025e13f4018801d0d461bd485a96851b925d9c68b902f1b7a413c3118dd71ba243ac20793ed1b7e410cb595767a2aa01840968dbb012213f487c84fb1b9a5d9c1f9979cad0b0bac6e1823d0b92483627d8dcca2ab187407580d7025a36ec27e8023005203140fd82031baa36f46e491c3205e4b441778dd91a2e37146e0828909f63734a2f976107ce128c6e8461daf82602c6ec98110052008c10a915501da03bcc048dc90c3a37040968dbb09fa166c23896851b7a07ec9068dd4ad0b03bc81792ab25d2517c68b520d81224384b42831d241960468aa98091b9218746e08131025e00c46eb98111b9a410c2049792b02360246e4861d1b82602cc088dd8b01745546eb8131025e168430f57939a2e0a24ba85155a2aa16ecc055155b01237248aa8dc7065e01ba8aac4653012372430e8dc100c204b46dd809109fa007435190f9216a43ccbc28dd922aa11ec2398dcd1ba2166cbc980150b926046bb69750af27119406c83cb0f160f9c1f78d172f2602128aac12d1b76024427e84650c3a370403097851bb243e487980d93012372400e8dcf1baa120423b8dcd1ba2166c1cc91550796345c1f3920d02da0212c04d8092f0a6024098812f302216846eb58118c3e6022c07c0230052085407785bb01da11e46e85809804600a410a9809301b03bc2dd80ed3017374423b8dd4b01337640968dbb040618746e08061012213f482d90f921e65eccba68dcca0b704bc09684711baa416c6e6461daef21872c03c5b70b7e191abf7c5a51bad5f6e017827c8c3b00bc13d44fd89fa0b2c017827b09fa18746ec82df2fb5187627e82cb005e5fba27ec2cb1b820b746ec98070c3a370416a8dc305b63724c048353006200a4011801d29c60b746ec802f0bd2375425e94a909fa04dac04cdc1059e371410a80290596601c16d8dc9004603b416a8dc3005e0c0c83758079b820b74c02d7851bb15efe1be8dc4af6b0dfc6de577f89023752b91c11709455b7618f97bead5b11ac238846f1ba237346e7809d0f3943060c281fd000643029b4c2050d0e017c2dd97ab1b861a0c005872d05b63704bda92f2a5df08140c297c7241f16ecbec48ff840a)) (q (ReplayFast.packedGroup 6 0x18666e085c985e216ac9b544fd8f3a374c08a90bf08f217243638dc30d061b8c30c8dc105e213f23cec11508f251fa363d02f1a2e474430ec3f91b95186603890cb21620c7489f87b11b7117268178d17022a11e410a809b05da59048bb806b0752373430c92af00f6457c2e4461988164e822e4cfd91b9e4f242d1c5952fd913f610a80690b564424973861b1b8636fc2ed9284892b01747fe86191b8636fc04982d7007a435a14bc2e3052d059e08b9116826336f468b813102ce0f1e6e2819f8716371a098c16b042a04c4173916882d701c4015801b005a02746e78dd708da37342d484012711059e034806b1b823734a01846d1b92373c7988166826336f468b8dc502d637041e3831d1b7a345c09880cb08ca08542a6819f0a5a4a4c6dd91472e890f1e68b8131030a031c06694532d9636fa0cfcf311b9e11b46e685bd09f209f20b3d29302ce36ea0b5d4032fd1059e06594310a5a451c3cc413185e20bcc6e094031b9101c60b38dcd026236ec038846d1baa3cc46e74071826236ec0388db909fa046c0118029042a37540b5819f1bb20f1c24280ed092a3744955917d022236f46e28d17030a36aa24ac5a3092a36f22d1c5a302d6067c6ec83c71baa172430e8dc102ce37340388db900be13f40118029205e58fc9748d171b8a469c36387270e5242d4346915502c201ea363c1671b9a18746e092e90052008c0cf8dd91baa58fc6e285a3205e345ca1b859500e236e427e805f02d617241e391a71fb25d6c6e745a3833e376430e8dc11baa008c01484951b7a40bcb1f8d170512371224ac16b033e37641e38dd50b92059c6e680711b7213f408d801d03fa4ac434f84951a2d067e6ea816b0b9204c46dd81671b9a01c46dc84fd023600740118029042a067c6e2917d1ba2168c6de81fd2562345cbd7810f08fa43246e7817d012a1a7a2d1c16b1baa067c6e280711b7218746e085c909fa059c6e6859b275e168a0cfc1671b9a18746e0859b1baa05ac2e480711b7213f401180292eda067c0fe8dbd205e487468b97611ba105ae30e8dc102ce37340388db909fa05ac3638dd90b364ebc6e482e505d637146e1976d21de1b74394974c82d703ac30e8dc11baa059c6e680711b72046c06285bb217e37446e2904305ce0b840b58dd91b861ae42cd94228d8f18746e080711b7213f408d82f305da37246e18205063e458230ec6c70c3a0b8c6e290bf00e236e41778dc9040a5d5230ec6c705d2370c04984fd05c6371485f80711b720bbc6e48205023600bc30e46c7826236ec09a8031003a008c014802f04f609f4bf78f208d830fb46e545c9804600a410a80ef0b7603b423b8dd08b470e0c6e443c7826236ec018802f012602546e183c71b9d12560be81871ba65f8404443c788fe17ac15b81dd0889067e914968307a104c624a8dc900521b1c6e28131004608543ce80ed078e37640cf8dc100e207140b38dcd1b7200c400e85a308da11a48b38dcf2556345c6de8795063a399c2e445a3892a372401481310046085403881c5006200742d1831d06f6538c36045a3812201c46dc82010d8e371485f85a2892b1b1c24a8dc48d8f0f1c6ec819f1b8201c46dc82010122059c6e684fd0236008c014821505ce603c3ce80ed2f5e044c08b8d171b7a37440c284691b8e1b1c86f479d878e60122e4c37b29c6501a2d1c4fd0b45125609890bf033e37040388db90f66059c6e680711b72008c014821508ca11a40768dd102224aac68b94031b7904c61e38dd9033e37040388db90402046c10a82f305da37246e18131039214b488a8dd4878f067c6e080711b72080404881671b9a13f42cd8471078e17246e290bf1c02125468b831f22ba37222e4c3c702ce37340cf8dc10b3601c46dc82e12706370a1e3c3c702ce3734238819f1b82166c0388db90402024402f84fd0d461a9485a87290f3a3714bb685c9002a0f423cec0711b72067c6e096dd09291b1e18f9416892b059c6e6847100e236e410084fd0122017c35287290d4642d40cf8dc10b36046c86f90e104e65db400a82371b8a0f2c6df83e700e6409c68b43c7804600a410a980c833f00bc0cf83c7217e47f46e243c7838a067c363802f0f3a0ba41778dc31b920f1c24a479d833e5f6a363c1671b9a01c401784711bb20bc4141830f0d8312f409b419f805e067c1778297aee609ea0cfc071038a58ac0178dd7052e16ec85f8dd11b8a449cc00830f0686067c68b429780e236e42ca8dd70b5637642d2829702ce3734238820109fa02442d1c11b220912560388db90122080427e805f0d461c3c8cb429782ce37346ec847100e236e4100809100be13f408d8031005e0c748278dc5217e09ecb45869d0d4a03ac3608729039214b42f884451b9e0e641e8416782ce01c46dc879d1b820c7c6e48dc7052e07f4bda42978f3a370427e86c7092a165414b8d1700e236e40b3831f1b9245746eb84950b5a168c0b3831d006200740118029005e0854a54837aa2bb0b941758dc51b8642fc144939a8f3b5e0424a4297af1645740388031003a0a5c043808901b2412c25e97630a091b1e0388db9003a1e7468b86c70f3a345cbc582971ba945760388db9003a1b1e0be86c701111e760b3831d00e236e4017937d22ba4abc0c297df1b8e36f46ec92a30f394df624a816700e236e46eb85b11b82) (q (ReplayFast.packedGroup 6 0x345c6eb85b11b9624842e98dce874301e46e88dd709e20e846e644f180b2345c2d884f91ba90e866e580591a2e0f1c6e38dd7217e16bc16582f11bb20f9c33b8dbf00f23744235805d078a0e5420a83a128860cc46dc8e0121e60f221d0c0591a2e017403882150b2a16943c581bb21e638046dc40798b5e0bc46ec82cb078e42fc02c8d1707420f9c33b8dbf00f2375c6e38401081637346e98dcb2ff613c203cc3e705e2376485f80591a2e375c2008dcd1b9611c41ca803f00f21a0c417c71f07911ecebd48dcc8cef00f4145941f00f10e866eb85af05d2370c1788dd9078e19dc6e685b123da24841d08dcf0bee177c3d994432b6e51146e347b385ea016468b8dbf05820a2c551467780b2345c6e583ed0cee16bc17483c705ea1ecca2197cf1b7d1ece02c8d171b960fb401f86770b5e0bc46ec847105d2370c04982ef1b920b2c1e387b31b7a20bc1458dbf1b8e378c278482fa17e016468b97a1229d19de2d782f11bb211c41748dc301260bbc6e482cb078e42fc02c8d170b2a16946e5803f072a0fb490f859508e242fc02c8d1700ba01c410a8dc71b960fb4bfd83cb1ba643cc0dd90f9040a36e22d7c069078e42fc02c8d1700ba08542d78dd121d2373c04a882f1b9a19dc23683990516067c6df8dc71bb24b9c89e945306620b4c2ca8dc91b72081487c90f30d820f2a417c5af1ba201a410a847501da00b46eb85b1080247b233bc5af1ba201a410a841d1baa11dc88480ed1b86067c6ec85df033e17cc41742ff85a60bfc2fd849b088e10922d7cdd7078e016468b82152f86373423490430b2a16ac2d785a51bb20b4c31190b51cd60a2c6df8dc70f0e44f4a2983310c1e37241948db90bb6191c1028dd50cee373c23e853922a139ae02c8d172f4639aa85ac0591a2e1a0c38f9776a0875f0c6e683c705ea016468b821525ce36fc01e828b1cd61a2c37a9791300a4daa817d68b214e0b1a815c61d1b7939ae1f8978292af5ef46de45d38bbe121c237803f07ee39ac9c5857d0ba5209e0be817a8de7425c13e46d9af6636e202cc0591bad16ee04392832e8510fe16990f880b360046e8843f1bb201646e6840927f6008404497692ec9016621f8dd900b23714b4e98011ba216ec8178dbd216a36e40fe805f08d21b646e984110de605f482b8dcb1b7e0fa441390f921e6600c3a048278126209c6e182851b8216ac97946f3b00237448178dbd2f2e373c0388dd50de602446dd81f71dd11bce8178dbd216a36e4c008dd10b7601646e2969d0db2374c208846903fa017c87c90f30de6410c4ab902b20ae37041428dbea08701646e2969d216a36e48178dbd300237442dd86d92ec91bcec0092e91ba11b6623481fd030e0fbc821800f2e7910fe02c8dc5300237448178dbd0db25e546e698011ba210fc6e0976d0de5410e0c383ef20851b6620490b51b7237548ea86d880b3371c85c98011ba240bc6de84091b9a5e5c6ea80591b9d42e6b9498012fe142d685a8dd1081e0444b5b50b5aed6413e2758dd4a08707f4362443faec610fa3a0c46907d2466a21fc411205e36f4bcb8dcf08d242e404580892056371406b80d91b96007c010872721e60b4c31183e904fa1c5c3a091630b2a10fa379cdcd208637049f5859b1b7e4e4c88586f32501410e6eb841125021bcc8799763205711a4045808901ae372c00f83e9072a09f42ca83ca9b57373406c8dc11b5636fcbc28dd92ec2345c6eb91652d66022a6d5d3eb300913e610a848109f20b8c363936a89f3139c6e284fb09f236e495793790d061ac46d54e018b760bbc17482f11b92370c6ec82050126105a6d5c27f04fa0c741778169040a37223d9c77d2f9a03e46e383311b721eccbd180771b960fb41fc8dcd11df5a546e947b38d121b3c88347b18efa5f3418e8dc5217e371c1988db92f4a4304978477d830a5e7a363c6c728911c468fd8dd48d8f044c6de81171ba218766e3831d06620cb46dc92ef1b91125634586f500e218746e486c71b720cc43be849503fe36f2363c6830c3a372434586f50d62081424a831d02d1125607780d7092a0a0cbe292ab230e36f230ec0d725ce36fc077832d1ffa1866bdc8dc282cb372c01f83fb05124dec8cf8dcf0d1a1c4434186b107f6143414482cf217e372c6ea84fb1b724abc2e48dc926f618640b28f3125251866065820121fa36ea2e4cdb9040a456a278c4711ba60b4c85f83f309e2370c04985c91b825db4a2f45c99ba60fcc89e94431b920cc46dc92af040a5cf2278c2d3217e13c4979976d1b8113f62b5859089e30fcca2f97f2837706940bd84e509e2569a0cfc1bb0222345c0cf8dc51bae11e46e384fd0b92370414482cf217e18642ca85a91b9a18746e986c70d8219ba363cdd502625e6230ecdd70376044468b819f1b8a11e46e384fd0b92370414482cf1b7a42fc0c8861d283e01ea30cc1bb08f2035c30f45c981ae16ac30f41bb88f2375c10a86191bae11e48768dd71b8e067c6e285c90d8e345c167806109fa36f485f8479042a14340c8861d00f61a2c37a8dcb007e1ec48c38dc9037603b43d9809903f636ea0ddc06703761f3a3d9c479042a03b4bb8816b21ad1ec617991871b911e7623c84a28d8f40acb98840f004250749fd88ef0a11172623c82150b92370414497ff1a2d13f623c8215205e045468b84fd0512) (ReplayFast.packedGroup 6 0x1d4955895680df002c0038db91b92016468b828b00de370418f882080df5f54005cdc900de37046e5807b0016000418e80071b72081400280ef00b2345c0b28dc5022e044c6e88dbd07ee0614978807682cb01ec0488dbb012a373c0498dc300160c740038db9000a016468b8165255644bc6de416582ca1c7c6eb8247000a035c97992d902d5059602c8d1707ee001406c873f1bae4bcc6e385ab0b4a19641948dd90c8e458c29f84472c0101ee18e80071b72081400280ef01ae016468b805d0e5a43e434190f302ca01ec6e28dcb033e0a2c6eb8dbf270a4b9c0b5cdcd0b2a1d020b2c00501de016468b805d1ba24aac08b8dbd2426371203dc00500b2345c089902a80df0c740038db91b92081400280ef00b2345c02e806f27e20a246e281171ba201e6bf18005022e37440038db901de016468b800b06d6058a037c31d000e36e46e48205000a03bc02c8d17030a36f495581131b8a0a246e5803f033e0fdc8a78683001a432c1354007800a03bc02c8d1700ba01c410a8007022e044c6e88dbd00f21c7c11e806f2f7a06443be8dc71ba6370419784ef1b9237340ff82db07e25102037c07b1b8201bc11e8079000a001c0898dbd01de016468b805d02d60a1c6df8dc7065e37240ff82db0e5a024c6e18165259108f600297cb000d05ae03d8dc100f2432c037831d2162370c32d8005000e044c6de81171ba2035c18181652d3e1394bca416580f63704037831d00f21c240028007022636f41b68dc903fe236203dd77900df001c00280591a2e01bc6e086c70cae01ea037d7c100f21c7c00280070226045c6e880ef00b2345c03883f108d24b7c7ec83cf1bb2373c2ca93c91b860b5434d806f0e2101ee03c871f000a001c08b8dd101ae016468b86c70b2a4a9427b8dcd2f964aa203cc683000a001c0898dbd022e374407780591a2e413c6e981912fb1001ebe08dc5000e370416780591a2e0a2403c86830e3e432c03d8165074209b400a83cc82cb01e4341871f00f637140038dc1059e016468b80050512432c0388dd1023211a41e4801504d60c7489f8dc680f7016468b83f3209e374a03cc0591a2e37140038dc1051200140778dd509d6374c1f991d0800f01c410a80072ef205ea003c00501ae05d40038dcd09ee13fc952400782ea05f46e2800501de035c02c8d17000e1a0cb499774800f05d40be8dc5000a03bc06b80591a2e1c7c6e38f2328a636fc14596930b461252002c0071b9a5dfc02c8d17078e01e46e08289000a374410a80071b9a01ac0b58dc92532370c03d859521de432c341823c80f705ac6e480051ba2001c6e680591a2e0f1c03c8dc1051242fc2788dd509ce374c95783fb02ca01ea0b5c16b000e373410286d882d700146e8816b000e373403583c700f2370416780591a2e0a2485f821505fe370c04d8dcb007e0fdc0cf914f0d16025437a8dcf08f603b417692811bb10bfe0028dd102d60f1c03c8dc1059e016468b8289217e017404990f90d0e08f66e5819f807e0fdcbc14005833e001c6e6847500d6016468b83c700f2370414490bf042a16bc00285d32532370c6e5803f047a1cc4343910b00ea0f14858423d8b5e001c6e68475047a16541f28393067a373c6ec821500d600142e992991b86177c0b58425088e46aa132c1fd1b7908f619e8dcf1bb2001c6e68475042a01ac2d780050ba64a646e185df00f2370411e83c7059e016468b828921de1b54372829a800b0cf46e78095000e373423a816b00d60f1c03c8dc1059e016468b8289217e0854132939b000a416a132c3c700f2370416790bf067a373c04a80591a2e01740b586a50e66376491386ef000e373423a82890b5e16541f2839305fd00160b583c700f2370416780591a2e0a2485f805d00e2085413290e1000a0c7418f90d7104e36e22e9cdc903fe37548c98dbc8b5f001c3d9433d800e37343078595067a37240038dcd02d60f1c85f80791b820b3c9d786d8867b001c6e6847500d6016468b83c700f2370414482152532370c6eb8401124216548778dcb219600fc341833d07f223ba0b5c0071b9a16bc6e8816b0ba637642378dcf0c1f5ea449045af9baa0f1c03c8dc1059e42fc02c8d17051213c42d785c91b92001c6e6806b08d6119c6ec8dcf013a470a2e9c215000e3734035816b1bb211bc6e797d121d105ae6ea83c700f2370416790bf00b2345c14484f10b5e17246e480071b9a01ac0b591c28b5f375400384e71b9913c600397c0878b0c74038821502fa0584bdd43a18b360bc2003c0591a2e1b040038dd1078e01e46e082cf00b2345c14490bf28be0bc60cf8dd8800f0f141e380791b820b3c02c8d17051242fc10a97611b560fc42348dd90cde16540038dc301360bb407680671b720bc43e2805d234d0bc610282f0800f01e46e080591a2e0f1c14482cf08d242fc1f8866f0b2a5d846ec800705e337248db8dd4800f01e46e0823d012611a402c8d1707e20f1c1678289217e01748d3846900b2345c1f883c700f23704167828905e209ac36e90cb0d060cf400391f085e308146dc83c7217e0c74bab4079878e42fc02c8d1700ba16bc16582f105d237646e1809300f23744235862309e237341f886771b7e1e1c1d085950c1e177c6ea8dcf2eb243dc6e543a19bae0e842eb44f1874201e46e885af05d2370c1788dd900b2)))) (q (q (ReplayFast.packedGroup 6 0x36ec6df814b1aa136feb4393491b7a0e1408c4dbd8816126a6ddc1511aa1228e179821903e60d8488a81d506f6196c9db850d0bf2228c851889c9b7311a49584daba5f6470a6d3c18b2411353630c857b20ea4dfa0b2c56b02d613f49a4824100aa0af40b24d498b5659f2006c46f00192b366a48adb25da35241d88acc9a9350949764d478bfa577269cd023082a11cc21e4d17823e1aa24dfc1f300a607c24d7c05700aa07d24abce111fe23f6c8f08db491ff04aca7748ef854a5c54013951e91b3049c0f04827824e081c0f0482180a602fa3fec52722e11ece3fe85ca856b00cc15782b505da4f823d8c57902d51e2e3c587b11a960a1c76847b185160a146a4478b9d96351c1448ec88f0f0114079929f03911df60d6972e8e7f01440444731854a0b1a388c48f0c491c263b586f926be160a377d53724ea0db409692f3069105c60b8830b29691b7632f9131051d1b6e1db85808b1f15a42c746d98ae25b8a363c25915ed1b0625d83e10a0d1adeab898068d4b1234984469b86da597a33bc62f099d19be1ee934c8c3b41b4b754619806200840a9460f827e298a2e9cb8f091e2d622e4c47308b211022d7c511137d168e04e847d259913fe02f80631c3913e674c8e510302362a278c21321351396b1d84e51c36063c69c44e58312060c6944495935e14444dc443f8c7a19141a143cdaa7217c21e3d4630ac655a21e2c2d322910e866d083f71b4d0dae2ad9336867b4ed46a6432f8a4a496a17fc5fb0c490bc621d85ee852f3da4136c31f1d71099620e946c847b5b9c16185f9267908560a29272833f0a942fa416b886617d20b2c0bd01ae042c83482b0826302dc23041138c8618ec1a040798b2e57ea038c127255901be07f843e80b3013c8f2400d872e4a82005c6170c3e11fc2fa4005812e0012003c9c51ca5001605b961e800710b490a4001801a0c740378dc1000e36e400080050006429c6df977d273d000e006831d00de37040038db900b2345c0058dbd030a0004066800501de371416680031b8637347fe85952fad003602c800b000200140068dc502320b4c178400d80de370400080071b7200140898dc9001a370cbbe8dbf047e0a5a006c1131b9201bc6e0800d000e36e402c8d17001636f40c2800501de01c412380791b76434401b803d1b7e0ae412f4113800a045c6e8806f1b8200340038db900b2345c0058dbd030a000406680c901de0b7c47f8dd900ea1a0c9b493da80f34b546d6927e80df371c00082db1b920b3cbdf400d800200346e082cf05b64b42006c00b1b7a0004066800501a2016468b8215001a3724168977b1b8a374430e8164801b0004066800c8017000400281131b8a0b446e482cd1b860b4c6ec82cf2f6e3702001c00105a237241668dc305a637641678dc12ee6402a000c007000a03bc02c8d17000201e46e6800300164aac0988dd51b82139c2e4975c8007067c6e280591a2e0a240018dc08017000402c819f000a04640058dcf1b7a01e46e680071b72345c11e8dc100de1a0c35890cb2f5224842ca96530f31002e0038db900b211bc005406f82d601ba11ec16b000a035cbba80071b72016468b8185033e371400280ef0c3205ac00080791b9a5e047fe4003833e371400080591a2e000cb47419f800201e46e6800501b2035c10a96ad1bb2375c2d4902482d7000406580071b72001407780591a2e0c740b58dc1033e08f40898dbd030a372cbe3964e847b000418e816b1b82375403c8dcd0196001c6dc800501de016468b8dc505121b6c27392ae833f001c6dc800500b2345c6e892ab022e36f43ca8dc482d7001402c8d17000636fc0988dd12556045c6de8dc505161ec2098c0791b9a016468b846b1baa37642de84f880f3001c6dc800500b211a42388dd12556002e6ec81311ba9000e11f800501ae09f46eb93850b565f746e64001801600046e08003001b5dcc0038db9000a03bc06b80591a2e0a048548dbf051637146eb8117022616c46e88dbd25623732001c00b000e36e402c8d17001a001c6dc800304ca001400180071b7208046dd800b000237040cf80791b8a03bc02c8d1700e205ac6e197b9203905ae11792d48007002c0008dc1033e001c6dc800501de016468b805d21ae000c01e90df1b7e0c740b5419f800a01c404980911b8636ec12392d524fe0e1c6d640018016016468b80071b720004006cdc7030a5ed2000c00d000a03bc0cf8dc5283e003400280ef00b2345c03a826d000208f2136c005000e36e40fe8dbd255603bc02c86b6847b067c6e280071b7201649ee8d16833f5e3c0054079800e36e400281131b7a07f407780591a2e0174bd190d6801b002c02c97928017001c6dc800501de016468b805d1b9208140068dc5022e044c6e88dbd030a002c6e0831f00f1002e0068dc5001637240b2c0591a2e00140038db9022636f40c281171ba20814077805d2d16370cbd58687241d003600580591a2e0034145828902ca36fc11f8dc0801b001407780591a2e01740038db91b920814006872d0d06002c037c06f1b9505ae11f800500f7035c13d406f80b2345c01f807a801b002c6e480071b72001406b8093000200346e1806f1b7e09046e5816500f61a0c865816b28a637020b5c31f04d5059600280d700b2345c144827b1b8101ee00280ef00b2345c0388215033e) (q (ReplayFast.packedGroup 6 0x162488c912f288a49fc2a651199cf63abc2dd944a9d5f08fc749944323fa014488c96909d2701447574e919d2239dc2a78e92a50351c4162527f8c8e496626084bf00693dbe7d886231edd48262888aeaa19b08fcbfb4eaf847e433273dc0512192035c973823f1cf616d62d585b52d1939ee73d85bb24b139eeb4480512192035c973823f24110f2e34990f307963abc2a78e7aa4134824131525980a2432406b92e7047e16dcb464e4ba436392a921c23f284e098a91ac4712ff948a60d083312d1148962b591311b9119de3a386768e5719343955221833e11fc920521f80aa098a90ec2f52e69484e2bc82a30be1483e15282c4a4131734a1345bb88125ec42d880330b76035c13e5203a18247ee91091ae9aff026c6bf51f1889217828f7d24920d144de9b392352b3540ce89b903297072d2c5ad8b8316d13a2e02f80611d15170e2e18657212d01ee03d8086a3cb019400e807d01da09e4177835b06294756032804f2db547460a281eea34f3ed4ab58f56a33f0bacb87460f8c1e25328a9c46b22a5466e2898cd2a32f037c21c85450a8e470c32085f6a30f19042f7518381ce03541824075807603e40c580749bab375c6ea50e3a1a2438c7ec517d854a39028bbc0bb204145c62199214a2cf12dc0a95165abfe135a128c2a30af209428b1c21303c54586247862aa2bf12c429284d6a2bb144483e515b821a45ba8aad571006a15e49b24f2b9e563dbc1428f52a2a3158cae94d1f88fe10f20c3c1871a3d4526a568a66a28f00a40a9513f82ee04da897c65b225d44deafb93f2a263185490a512f8a0e10fc17783f2a19f0374ab8865b219e59e288bc0f1261544162379104a21f0444bc35109adda253a740c5ff0e2138ce7198d571d01441e32186dea1fb14445f950f78a26333a16bc2db05ae3cf2878c597277543be31f8506a1db13ac9039264829f165c9db4147828e053c01a459d8ca216723fec6570ff91bbe18786ee9b4f07ec6d350e183fa5d120efc42f03bd435e0fe9106a0df00bc83746eb84061baa868c46d279d3bc62948ef0a18311a489b50bf8576564a85cc10f2a8d01660d680589c3303c470c50b580725ae2858c5252d9142a623992429ccf11fc733477d869659b2206c40d0ef9209e0f388269bbb023c6ee41e5841e0792853d5fd23054276032964a9c6312e4718508ba12247ba83ac2dd21e141be00e95da9aab060c6aa503b8ada566229fc53f2a3102b605694849f8f015c8454fc5a48a055a6d2c2012d45368611483909b3f0d4c06a80d7244a53dc0938dac9b3b084494c463d8a7a40ea1f9c63d28690e861d08da107e60fbc1f58d9e87430e846ce83f907ea36926cecfc507f636721d0c3a11f8d3e7e9e58f9ea0db05440a48974a0cf103c9e950659b1a43ac7d5428185de0a0282dc3b70a225b62827c551213a14c2821d4a30cc540ae17a84870c55212e2ad85671095407620593d2a017123c9f24f8786aa546ca714f63880a4fea799c26905213c8e247955e9df71ca43a04ef1829e136a768c2792f353b2e10f90fa9d9309dc1284e99a99a0d62735d2b70cbd394e254907d0a6604e4af14e1d8bfe4022700d621059118a633390650c51378e28a910e9bb3156cae943a187423f7a6ebcdd71a1218146874dd78bfa17fc6834dd59a1a34542fd8d129ba73bc475081851b25374614280f51df5373e32b85068b3b158c302859c9b9b07fc3da4dcb9c6210e4aec412f825e0c526e4c5f51b8f17bc176861e9b8b4cb43124dab8ad255ba1cfd721073d2456283812512291bce15682508dbf0d0c1a282ef0de51a6e7698e83030a35921cdc39b0a222cac1cd85110d365d1c6d58b3d11a228242fc85ff032e2d842b8865707ba5b8a34dc39b0a2259bc1a58b2b0b3f0db4185925887372d9cac7869b073617345538b7d04b237141ee8657142a2cdc0cb85710b96099c12c859f0dbe0a321cdd74716ce563c6d58dc707362c8a6e3cdc716cd37162fc86270f1e1e343b590070b0618b433297468d371a6c288966f2b1e3714591834b02ea196c6e387fd087e0db459b4dc7acde0d2c2888dc72c322cda6e3c51125e649d459b4dc59b561a6c288958f2e8e0e6e288839b142a065c59b439b8ca61444553831d07362e1432b85cd07ba15c45be82590b3e1ee433285f92dc5167eb2284cb0e110e6e2ed8653154e09a42ff94bb20ce1ee43dd8487091e12242e987530eda167cae99069073618cc5b983c90a625cfc3904dc3848241ba6e0c7910eda574a6dfc6ff06351a6e17a8a9b05f22d9c34d974729aa2d8234dcdab167a173434d8b6714122cac0cb85712dd217e446897468d3736ac59e85cd16be2d9cb37851f153616ac2d2825926aa28245958139032e08b49d58b5d0d362a6c12c935504ce2c64b45864f263e17dc8bd92c10dba1e8c20e86331a2e562a6d5c51b2aed35462478b3a92af124407a84528d3301141df86990145228e2ac862d265217c23c9c51f2119171e7c38f33050a3d8a193c2f3043207cc193837b03aa50c229dd5eb189a0ecc63f43358f2619aa193c1f303ee049c1b69225114636ac04c865b0a7646dcb55920326c60cd41998917064e171c27383dd2c1a052c027815126920cf44e2849b12ad14ee32d81f303ee049c1b692250a7a14ec4518dab013246dcb5592030b52168419a830d0a0e) (ReplayFast.packedGroup 6 0x1ec85c85bd02c603249ba968b058216dc2dd82ef04f6007c0178249010e5c9c06a810d0b8613dc1bd81bd0be2065c0ad41638366138cb6f839080fb3e747d68fb51ee6395c9478fae80f716dc2de80c90b7606ac0d881b726ea01ec00f807d21aa058c322834b21725a2c13d80eb24b612e427992970be20d5c251816887973af478a8e13243639d21c9c47b1b09058e0b1968b0652601a0b1c1b700f6007c00d81a10b6e16f42f8816308f6414c28198070a965d7c8f24163a6ea032403d807d036e06840d881ab0b7e14140fb82c709b61184aa181632b1e0cce2888a0882c72824503844b140901ee032808701a2058c01784bd0d6e01ea0b1c1b70356021c08885bb021e035406893750362032403280350492601c12382c10492496c2db85bd097213cc94b85f102c640141ae8169858211745c181691ff22cd4ac785fd2c7905a67fc8ff70a9e3c5a0b1c1ef032e426a064c051047e39ec04380d725ce03242dd97f6819b3f6c7f183e91fe10326028823f1cf6021c06b92e70b6a08fc0288e7b00f6021c06880650192143491a91fc819339ec39f8163019206ac0d68fa08193058c73d93750e7e032470481b71bed03260b48163019a03240288e7b010e035c97380650e7e034411f807b248616940be831d01de456c04783331c563c2408e846b21be08146ed8ef4866705a40b180cd00be014473d9375047e01ec39f8087019205f418e80ef03fa0ccc7348e5d08d6113c02290fa866707f4047811d1dae437c2358fca82d3058c06680511cf6021c39f823f00f60c74088915b26ea381c7ef8f07035a486c7324163819a014473d9375047e01ec39f808701ae4b9c921831d0222456c0b1833302d206dc7858e0d243639b20b4c0511cf6021c9ba811102c637e40288e7b010e035c97380650e7e034411f807b2486456c0778111063a169406480cd02c60ccc0be808f02d238b4787811d08e2437c6ed8ef682d3023c73d873f22b605f411f805100f60c74043811101de4dd41c9847102d10e4e0fe90df023a3942199c06d035606b48324163819a03240288e7b010e035c973873f047e01ec2ca80ef204e456c9ba833307260f2c1f487410e4a1c9c822871702c606ac0d68dfa82c716540be831d000204743cf81631bca081431186110f6a31ca1e5c3931cf64dd439f8e03036e37d21c9c23f1cf6014403d873f22b6021c07780d725ce165406480cd08d2490c2d2865902fa0c7404783cf072606b40db83cb1c52047486f82051de63c0427096d2879711a40fe90df023a39321c9c46902fa0c7477f81fd21be047473081ab1f350cce0288333035a3e2c7728df11f0207f404783e921e90cce0be831d04c615f419980011bc237b435d879e866711a404783331dc239240fe97408667113c02283e9072a1d04b7983c0819b39ec39f80cd036e409c8ad8deb0721033691a80511cf608fc03d915b0e7e5fd40d58e9a8193014473d873f047e01ec18e902722b64dd406480cd07260cccb5d81a31f7a0b447c2439387260b4c7058fe51e12486c0d68e6887273e147718def035a392a066ce7b00a2021c03280d1047e01ec28680cd02be47f2199ceb105a63a3a066c50d1cf6409c0648051010e035c973806501a208fc03d92430b4a444c9ba80cd25020ccc86683371d620b7c7514333847e014473d807b010e035c973865922b61cfcb5d913d06664a0c0de40cd81a20c2c86640c98192014473d808701ae4b9c39f823f00f616540be831d0222456c9ba8393079603340b486c51e2606b471a811d1e061aec0b146c59cf64dd439f915b00a2021c088823f00f60c740b480d725ce165436281ab035a3ec2362c31d0d8a486c3cf8e050d773bec35d46c58002398c1e7d1fb0e8105a67f98f0f1c1e06b490d8e70819b0334064817d063a05a435d8729079e4e541f78fd687970e4c0288e7b010e035c973873f047e01ec064859502fa0c74088902705a60f2c36283ef07d63dfa1e5c39300a239ec39f823f00f60c74813915b26ea0f2c6f5c0511cf6021c068823f00ca035c973807b248616946ed43cb85a60b7c6f58edf1ef2486c0d68e46872739ec39f902707260b7c16983cb1d1a5aec0d18f789d1b014473d808701ae4b9c03280d1047e01ec92185a5204e3a346edc33321990f2e1c982d300a239ec0438111204e456c2868e9105a60b7c73d8051010e0444813915b2d763ddc2a78ede872739ec81383931d2a48a47ba43939cf61cfc06682d11d420e4cb5d92291f290e4e75d80511cf6021c06b92e70e7e034411f807b2486169432c85950222456c9ba8eb71bb63a941f7913d066606f48ea928307263acc1e592111d553a860d181b71d413aee75d96bb1f8548d60288e7b047e01ec0ba873e8d8b48d40b4400fae7a003c3624ef783fa081477b5283813a191c1d191d48a7314e423e96009f973f2c2278e0aa50317bc940461188d60b4c3118610a3fb196c28393f30c8a4332897cfff09b943d61ca90f4a19b56dcadd4e939a0633fc67d935119b539ee11f8e7b1d264334bfb823f00a20194a21827d02da098c06e924b2d1943367498e7b219a510c11f95f90696589cb4650cd9d26433287ac06308e243d2757d3f32d193a4e74994430cb63aba88cc14709b53abe757823f1d2609f407580e701ba510c73d808123ea16ec028806504c6))) (q (ReplayFast.packedGroup 6 0x3aa233cc0190cf11f7600c8e308fb70064b0647d98032357a3ebc0192ae11f5600c94f08fa70064a7147cf803254323e6c0192a1d1c8e00c87228f8f006496747c580324a623e0c01923851e7e00c91c48f2700648b440ed803203b201ac01900691e2e00c8ffe8ef31dfc3bb44e5a636094c272475d81c2490235bc019017649cc9e9946d21ce07d234fc25915691a5e31986da8b8f553c928422b816208aa2ddc0bb28da07d420e94608b7315c4b1945b781ce0354182877c8b6b02ec16345978cf6595c31344e5a7a651b435d81172a2512b6aa794c489570a94aba819e894b4dcc26e40c38186015427e441791be21521e4c64510a9078e0f183532cfd0ea6242918483c710cc0b585f30ae246da0aac9112da219040aa41c783aa0d6a0aac43302d647dc2a24103989e071c63040e580324964b33803481c7191c070c0190b7101e60e891d080d70064a2d87df05424962034d62303ed019e1a981e280cb010c11c80a10d2e519a02dc7790f7500961f68f5e80470e541df4019804a0394412805b004600648de815880b7016c01280e500f1016e01280e51062209402d87cf0a3e0194291882900d2019c9d8821d07060cfc2da881e80cb019c03284e5071234c202dc06b00b61adc9d0405b80d6121c012806700ca008c00c805b01c603843e7810309ca43c40ac41038f9e008c00c850d0a46056441493b1027e0874a9640e3804a01e603c834c80d701ac012881f00f3208c2cb80e280d701e402d8523004a0384327865f0f461be418e83e700d601a40338065004600643e2882901ca1f3c0ac834d027e13e47278e1b1c9a39146948e3f29e611a40b0804b02060b3c8a740e58d6e016a070c0251061034e32290ee80b72094012c025116e009441c805b07520094070886901ca034c45984a302aa229c9e98e6e82ab40643d58765029f147ca2b40e18752009432d80e310f5016e0aa84a5004a0ea49d9805b10d222441b087b51175016e9d983a900d6019c800805b0b2e03842dd850b094e12e4456887b246222ea070ce6f075208b407280e1029e15340d793ab10f5016e80087a30e8e193c45583a90f8e01ac033805b0b6e133c25684ab1176418c40187b50d0211ac080836306ca105c34f90f307923a5a2dbc3a9027216dc11687f6894b00943eb852521e1055601287d681c701a4033830b06da0d22012c0250b2e5972012c02500d6019c071944b094a05522ddc06b00ce4fda0aac023003205541a6936d1ca91296035806900ce196c2dd925d0c8a0dfe1c0834881c70094071865b276e1434409806900ce20643da87f106c24e9a071c6b7004a008c00c815501a603843e64025804a171c071821d01ca03841bf854d03aa54dc252437f843a0dfc252c86b10e21c9c43b40e381c6009410e89370c9e200c47440e38b8e0094116821d0f16129447185130eba4af447c80e30aa51d7632980e501c215342a9926903aa1d741b0900706b21994321879f12611296012821d045a1e2c28f84a520311e2e32987e510061f622e3c025045a087444e85c70fb21c9c3f545c7913a009410e851f0b8e23a425287928b8f22742e380248e4f192c401437f80d601a4033837e8b8f147c10e8553027e493a1bfc5bb0cb649741bf8ecc8b6b193c401428784d23f4a071c75f0e8e1d82012c0230032009435b8159069a4ec43f287d90fa62034071403d807a1f72071d0010f461d4c0f881c525861f6c9d587d4804b1adc011801902b20a1c03c840b01ca038c069806900ca006401284a124e60c1439342878032008c0ac81f72b92165c070806b00d2019c14385b504a60af493a909b0972141c28685c706920c1c44e86630f461be49d4831a8b8f0d841c093b10fca3bf43f545b580d2019c2da838b070a0cfa2dac0e501c201ac034806700ca16d43e0878b05860e041a486450c860c2c948925d292a14b479885db1b9216542138d5d0b8e3a147a18d6b020636e2143c019004605640fb95c90b2e038c069806b00d2019c012830504be0304143884b0692191492e8f3108b5212e1b693a8850f01a4032884b050e34941428d26850f0a1c1458e3c909701a40328e371a460a2471c47c99c7a349c1438e388f8301ac03480651e363d046be82851ab51e7e03580690bf217fca8889188e830fb4783472784be358a38bc52d08791b1632685fb1cd51aee05d82c88d6f165c03580670a4e4edca254611818a01da2e1d0bd1b4916fe6b98e9a8b7701ac034806707e649722dbc06700ca06e471387d68b6b01a40328d588a07159442544e1851635ba238c22f1a75112e156835c85830b046d887c11fc10f3e326864f15590f2e2f785f505da5a7a160c7c92e5636a2105c20b17c2123c5f6420b8916124c5fe4163a3e218920adc56f047e163203ec04f010d01ee2dd937500fa09e40ad810f060a021c00d804f00f606cc0d1831d09ce0f2a03dc07b00ca0f8cb248175045206f20adc07d04f201ec2dd806502b6058c086820b010e006c07684811f65058e03e82770b6e16fc0b1807d02b64dd403d85bb05810ce623a84a285830ce418e8dfd1cae3a7c90d8eee82d311ac857415b80fa09e403d815a82c7013c8ea80d1010d056e032877d07220434043801b07c603b203ed37500f616fc2de80c90b7642e4b4582c102c6056c1c8915909be406c03e415b8b7e) (q (ReplayFast.packedGroup 6 0x16d4427946c9ce33e747d183e91f5939be28d95b898cf00846334e6d87c25872734d1231aba1ea2037cdcd00dd398e1f085ca9cc34c0425c88689cbb1c8c1ab48858f16221272ad07d0aa6463c9614e51832e2cba727c57307ae12fcb5e4e4d8cde210c7d24e4b924e48dc4854e49857e49da723cea70c8d3916231845b017202cc21587d9109525fe288851f12fd38f620e925296370f74b128569163619ba71cc1db1c7215143228f1e9c73076c2a34e2787ba149c713864502e63c7ca254e3581020462718c511198d2ee62888bb8937b147c4de4e2ba102195c1ee852309622454ac24e298a222f02713c65707ba45ca337c6570cdd37866f082c29c3703ac13d4e138bf24f52707c147065d076647181d90a8d3836b1481f69bcb4bcc6f2441988324d3222fc0b308bd382e02a805703ed38263f281f69c0f00d441495b69c0b0c2c93e4e039662065c50749c38a22147c4e14df99426065c59a4df78cc21e8c3a386f929960c6a6fad2631606199a56ec48f15b937966f2827c9be315aca0543cda5e60f326f7c8290b1537b68a181f49bd705dc1a44de585c60b0a6f0d5350589376e0b686de9b9706fc8ad81bc9b7715b48194419819210624dec511137936a612682c29b3b12c42854d7f897257126b9c1bd0382052c0434d6f8972152c83b461d86160db40cb953724ea533430e4d5f8966191a6adc2f518a1354602982c886ef0ddc1bc80ec98cf02e48104c5b8c8a0cdc28548a789ae12d40a384de89b3190445384d898a30b0c90f82c48b83190427985c098930c2c1b694cf2a6d2ea674c8348968749340a48034967f0dd40764b3d87ba42c2520c2952d8522be25d886889cb139434f8b47115e25d60cb8a04915f31446ad87ab0eca1e8480387a509ca22bc34f8a41140a2cf49818975167e4f54a5d85f916864f8490a841d2ac6191492687d2967b35442a8851f148742044b54a41940a1eac3b28a43045a56e452087ab0eca1e8c3a98747167a394c8f78b3e948754145218a40974f12a48274a43aa0a47bc325896b167a19f459f4a41967a12b459d48ff86c2228a29dcf6f1f5513962728a4718a222bc6ad87a909ca14ec6ae8a448a771a7c628853b11ee19e62fc88d08a771a7c62888af1ab6139452187a90cf61e8c3b585ff24d6487431344e598a2356c3d1877f0ed61e84457864b0d3e2e9c29d88ff116a2904636855d2aba1394620849b061218e425384dd029a05440a48ba90cae21a43e983e10cf21074263922d03aa10d414a8c3d86b611c43ec4ba98b9e185ca5891f11fed29063258a4118ce156c48c4acb98da157448cd17b15a123fe34f8c51115e356c3d4853b11fe29042588d5d159e0964ab6935491ff14ec34f8c51174e173c48c82a511fe02ecb8e933f28920e3c1c5838503e656f4b7248ff9232126c47f4919a852234247fcd5b11fe08b40a692fd03e207dc0e880b51752234247fc34d1f5a598c2478c3c8a7731446ad87a3115e1a7c47f8c4d0a2231343bf876b118614eca3680bb083a24646338a4118da4c6c91682532a992466aa2947904a61cc463648ff98a2356c3d487a30ed622bc34f88ff123229046ae963c92331444565952b189123fe34f8c51115e356c3d187a90cf62e9c3b589191482316c1168d6f1abe13949398acf027223fa6b7cacb2972312a6afc76b11865094a5c955698b7176461dc52b159b0d347d74a41a37e290248cc76b0c96357c17a8c3b28522464312848727a6316ca958acc9abf192c313958d0bfe121c62d4c3b854a4f6499f82532a8a30ea62dd3d3187731242568c3c974f2eac5d388d096831f6440c4a41854a23dc5b18c3a915f314434f8d5b174a317c3d0900714822d044578b1718b922be45782a516c6598c62d8c6b91ee30ee30986150fb230ec0764c518d3e318c5d78d5b0f461dac6b78c6b0c9e292c6b98c511abe4d5498d813918e213743228d6a9ae735bc6358d5f16964d5480892c1263604e42ac83b718e2490462286150d6d35be2ad944f15a935ae2b89726975317e43ae4ba78bf217fc2fe8ba711ee2ea26afc25915a92e5605d81f28d3f2fbc5148b27172a2f9c5f88d5f0a1a1a7c26f4d5fa2461eac3b28d5f0d3f04e434f93549abf154c2a8821d24e6082a5cacbef164e2f9c5f18bed172a2fc43298309224628a43d187a11abe2f94710877f0b8e2f8405d946d269210745f585fd0c15357e3a984a90c7254842bf83b70e1216ec5f04d5d8bfa165a2ddc1390b75356e32f91230c9e2eba69dc6130c2a03b2694c2c5207a487a693c30b04260d623adc7690eb65772632c2f527b1313e25888689707121cb214aad839a204a034c06903e925d62199312926f40ac9e949319bfa00e4078916a92333b54ab98c6491ff0c249a74019803244ba47cc0191afd23a600c927e91c7006492c48df8032433245dc019223122de00c9154916700647e341478032051a456c019232d22ae00c90ce914f0064836489d8032372a448c0191b3921ee00c8f8690ef00646dd45a38032168a438c01911fd21ae00c897490d300648a6400580320012426c01921d1059e00c816690970064b8d483980323c82418c019109920a600c924a904b0064b994823803252a240fc0192c81206600c95a890270064b24480d80324f323fbc0192be51fc600c961e8fd70064b0d47e58032) (ReplayFast.packedGroup 6 0xd346ac50f1821e0b22877d58d05ea43a616482c326ea5a2c9f48d62a1bf437c50250e7946a1cac51950df8a4224fa86ac51b1409433e2458a56a19b44e488b48238cae208a861c433119a372485ec47908b542e62d4902322390bc605780b51a760bc2660c1a50a150ade7d5882101ae0ada2f1cfbd0bc62eec66095d315d142be3a18b249fd34bcc7f45075815e537a837c7d508c541b6125882901ba09f2832d195221e1172827c09b1f5524864e58421137117ce49093870be540ce27d8414a057325466d842119f5406621680eca02f2a643888aa48eb71d6c98d4fffa07a47ca7f9cab9157a12b455b4e4980aa392273fc51f1cfd3fae2478c7c9fcb2ae482d8ab69fbf27c452f95d51435251628f89449f4b2ff461084ad18152e764fa89f1095a27ba5cdc5fb0842123ca60477988421de25cbcb9d172e3a9c5cd4f0fad165b9a755ceab18111de69a087792ba91d0e98f87432ba92afe5618ac1157e3a9c55b4d83900a3c3a6c0c27f1b06056a6bdcf691e6e585c14291d71f1134ae6c08d2b1af53a967d18f9d1d4a39c205ec01f0179040e7d281029a7f34fc6534e1f9c3e4eb27a2c513197939de29589c51a61389692a81eb0e61352ea8b80530e6134de69b8e251a96060473b49a99e8a26a27dcc8e31f710ad607082b500690bc66b0809b01c20bc401a4edf890a37226d7c4932715182e31284870c15353eb39868091b315c4adf424f9dbe093cabf8d4311b11d066a78daf07ee1d026a1c0e705625ce24e3c9bb095a271a699c9df13c217f44f2418b8316350c6994fd7816a01a27eac40f08c517a62bc85e89fa7544c23045e981c217a404d8d609f970f7c6e44fc983aa12fc21d85469f7b3ef4a5794b29f8f15dc15ac2b51f153e3e06b80d90c3d17a630b80e10bd203747c74fc3ac5206cc0fb4c47988e146ca3b4fbd99a252446664fbb85563e2a066c0cd1f763f541f78fc89f770fd41f58fe09f7310ec1d343d3873a0f4c6e44faba9d20b0a7d2cfa51f5632f27dbc5f51ada17ba7d5c3b1076a32527d2c3b3076a32026abc4931aad0fc61f883a69f4356f48cc83589f3f16ac2f84f9b83be4c0401a4f978a2233427cac51118fd0abe1578d7c8bef11ec2fb4f8f8aee358481f861e9f1710c42fa4f8783da11827c2d19b13c935fe87b89e09a7f0edc66747dd9afe34fc3ee4f81871e07ca7bfcd911dde061474f466197a619827bec63f0c8a3de628284050a153d065e9865e9ccb3fdc7b28feb20ea3f82711c5d91c45397e21891b49a5f46fc6974e339fce3de46db4e238a5627147d74da38c2e368a6cbcd970a15368e78d8fb49b3317647a04d97833614026cac65710d6172a263c44d21c50fc6263803108850b8e17192a4831738cc0c581851c450fb61f88d9707da0fdc7dd43f19f7236541f88fb69a5f15c4457d4a7115e00d2696cd2d1cbe0fb47324d2b87ee0fc47be4d259a5634ba691cd23050a34921fdcd9907f60fe41fa8db087f7368c1fd8fd49eeb116c49082c09ec3147428d89649ebb3c6c6e94d999fb63fc41fb8db49aaf31cc2478c429a87355c6a142979f820a5cafa49a99352123c4d04d979b2e0fa46cc4d83ad1635247204d3f886a03b269ecd831ac92a4e5498f7f1a7e34f278dcf751e353d162458493136d3d066e2869e83133d4c0c48e829e4f3e5c7a04f1d9f5a3e742278dfc9b073d341f88f509afb002c2f84d6d85da0aba6b0c5f10be6027407044e189c2360c6b082891e4d13867a284e11e39346e7c88e9d063e3d52012c0251a3535a615c90169acf11d4b914d1b9a3635b268ed3432635346e6b383e91ad1009601283f707e23d72012c0251ec1000601d80390001346668c8d1d07d2346a6bdcd7b07d235f27bad42b1ee93dfe1fb83ed1d593de61f88ff69b8b3eb46c883f71f39362e2fe8dc49b0f3e7c6c393e31b153dde6c88fad07e23e8a7a0cf411f353dd6a588c749edf122c65346d38bf61b4a6c3d3bf1b0d3d7e07591029e875134315461b85ce186a7a0cd8d07da3e82790d04d29913c6ea458c709b8337043884f138a22146c6264f0fa81e58c4b0a902100aa0064a7080bd01b2042c222845a8c171dfcace860a9e170c2c0ef87d69e134a2c43588389e0f1aec2da82e185c25b3a781c1d30069136626c95789e0314a42c8864109b53bfe31984d09df70754b3a46978d2e548277bd40f29c2097400c44918922430a2ddc5bb20f93bd6a8a946c9d1b1574746931a898b13143cd4e4d8b9a3932779c5630c0a574a772c0390d953b8e91b860b245a0b64a1e4ee18bfa4cc276fc35d2e72236276ac13909bd3b362b497269637173458d4ebd9d320754ae44ebb81164e349b095d69d67503c2c88eb182a205244144937926e1aea755cc1f0b8e2fea754c49305fd3a9e2fd87109d4b5cbc751c3ed1b213a869da929c9d1b094c427480d81d620326ddc0f11d19349e2b48dba86f30de46934c5b8c7e316a2e0c6570b8101ae997806a895b14442564e9b81e25a926dcc0f91b7119be2e68fa48423173433740678422019a74cc03120dd21de26a88769ba30b3c6e84e958a5a5b5a1e3c605078d0bce17997369d230b4c8a94e8f840645e2406c0df10193a360228f8e913b12e444e4d17831e345a742c0ff2f5939ee07d96ca8d53063c3544e759cde563a425d50b10952066a858818909f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178a136cfaf1e6e3da4b0b837d2d5e06841368fc0957f3ebcb0b8d7b1c190cce1998bd30cba1e8c3b58abf141a28241db93df24d6294a659c25924d6327a657d72127012e6616081b71ce12afe32e87a3141a1dac9ef858693032f4c32e87a30ed61d1c4c093c311862d824c0cb6b226a2d7a44cc1770dbd214e2fc8898856f014c15b4323922a3282089d5030b1e540c8de8112849f190475884dc8227044c1c284fd157e093c089836d10a5044e191824f0716044a191c323157e0b0c99182c9016a13f4979824f1732164432d86431bd626025ccc2a11a821fc255fc4fd06462e64b378abe990f234459c4b99849e0d2c32d817517721642191c323070a2e625dcc641220d2e66127832306da13f45dc8853990e0b0a191d5030b1e093c191811307160c8ea8183230b1e093c5cc885319652e6619184fd14060b2416185910c8218ecb6780d71042503a429c58f061654dc7f48523248a5334429834893ef49d4a9b92f317310c8e1918caf12890c8ea81858f09fa093c33187a90cf6331c4fb82f507160c8c659d27525e656ca4fbc24f09fa32cc16192f3052a198c3d4867b198e1e8c3bf89f70cb6164432085590c860d2427585e7083a15045d490e7146d331e5438a8b14fe3a0452a4cb38cc61e8c3bf8a0324ea284c50882952b36380a4fbc6630f461dfc27e8cb305920b0c905829525e613844fd89f92b3627da659c6630f461dfc27e824f140649d414a85910ab2284c508959b2d862a12657ccaf049d0c8e51b91610c4e0c8c98c4caf869605d4b138590990f16442b7960497730db45014bb18696053411695592c52070a5d1c01d02a201a25cdc18b127d2e66a66833e822716442c9968102252e5e0f281f096af0c347644add915e00d432283e10a152afe3318a818f5219ec4c2c197130a37e2526c1ad1f85290e1b69604947b05d40de427584ea35f24bec2272cd50ee632d95612131093e12783b9147a290a1dcc3b912fa2e641dc84fd12fa2e7c33187a90cf64f9c5cb497d877213f4127897d149a2a045d18e290b1e53545dc4a81877213f4127897d149a198c3d087ab200e1d945408b8128ae2eda540d457176129365de8bd517662f74aaa8bc4948713f41dc824f1307065c58a43b9877213f44c18ac30c9e197c3d4867b149a163c55f4983849e290c51e8983049e0ee452184fd0c9e197c3d090070b22540c2c786430ade15b4b098a8105ea0b2416180b5052a1fc41b08add1bea1cac5834adda10e2c32540c65f0f5219ec3158e6b150256ac2fd8b069503123c56f4983877213f44c18aeb16122c44570955515e5260e4c18a42949b2b045638ab71dc22ad2521c24f09fa065c1dc8a94930b380c5998ea716510ee612783b9130a28f48de851f0a36290a4c2c24f09fa0ee44c28a3da6223aca4f4c8290b212616327865d0f5219ec0cb8df916662ca4ad68b38922b124caaf45e396ae5544aaf8b90878f0bc469d921287730ee428884fd130a24541e383b90bc6163cb1e94c324d9178e327865f0f5219ec3d1877f1f7a39ac31282f51fd60b0c3a1829518f6404c65743c789fa26141dc864f1f2a3c4c2c78511199232cc661842104d20f1c7cb43b9922a16442b4855913d2193c32e87a90eea1e8c3bf84fd0772178c7de82952a6639aa1dcc64f0cba1e8c18485910ab21e6c2b4898509fa27a425483b919121d0c6434a1f8f561d94a2b49e989fa2614327865d0f460c242c885590ad21e6c327865d0f521dd450f84a919a227a463f4a1f99de339c7798ce093d3193c32e87a90eea3324779955f1986163c9384985922a260e127931109fa3a644be8591130315bc41480b52c71245627e898113062cac2888914930713f46fc49159666193c32e8b29122a1ea24c0c24f09fa065a4bec1d52cea164248acb390cf656b245dd2b52b591b4e1348cc6849f093c511864f049e13f454389fb0cbe1ea43ba93e70d8b2a047798a8e849f1b141278a1b0d8a13f45108a1913d214442478663140250e43d482f50cf643a417f858f143d1b1632786c5049e13f432f87a90eea27c45308a4d14123f7c2c786d28d8b193c32f87a90cf61dd427e86c513de2954aea8a530b1e28f4a5e85fd14b51b1627e86c48da7123c87746c58c9e197c3d4867b27ce1b1453f8511091e47a454546c58da61c42127d5030b1e13f4362850d248a245428f824f0b2219042ac856d0ade22ec4c08983130e25f45cd8984849f1b14a81850d248a147c49f84fd0b223c04321856d0ade093c41b8146922b2b74a8186c50a1a164c2c784fd1e56164432086430c7615b42b784db243222ec1a6891508120f646ac830310420b1cb1c87231f423c7c7bc4f2b9422284c3a18e0295bb1b14a81851f13ce1644320856d0ade22ec49e46c5aa06163c27e85910b261904321863b24322b7479582f50cc61ea433d904f21ea288c3628a1ea1eb2f548b08bb0a09f198c3d090070f5219ec3d1877f209e43d451b8a8124fa2a3a87ac74322c2294a827ca5522c22a1a56ed50309fa163c87a90f705ea2b7245dcef1209e22ea56ec6630f5219ec4fd89f90c561b1456e50f785860a544fd89f90e5627da87aca012a06163c2c886410c7648642c989e71e560bd4327865d0f5219ec87a48bb8a5222ea87aca130c56123c5034f2ba1ea138479584db03560d3287ac5290822) (ReplayFast.packedGroup 6 0x4c6c2c387090abe158463e88c9118e0ef409c84cb027a4eac33982f90d8639521ddd1230f5219ec3d1864b0d2e0eec248c55d2b5a2c7a1ddd1230f461dac34b87ab0eca1ea42f1867b0dc2192c5748cc91fd609648bd87110b0e15642fc8fbd07765ba41338555051e247c77e421f9082448c3d09007022612444f789bd22461eac3b287a90cf61e8c3a3894b043e56b44de95550aa6280466c421f99f2273ca1d821f1403087475e44918226210489187a1200e12444f7cc9317023242248c17d0226210489187a90cf612444a5ccbb2b5a32e2248d1230f561d943d4867b129656b489187ab0eca192c48589090a223bf4468855320c6353c16f81ff0921252e56f8cf890834f643989493012e02d44b987d92442190c07081d124a91fbe89187a304b221044c7432f953e096498d8709136a04fc63e4325a2461e8c32586971fca528460442f9991252e456c421f99ae1d8465c41a9a2461eac3b287a1200e1ea433d87a30ed6192c08981a9064a28c451b87f30fde27ac51591610c02513c12c82f705f2157c2b085870e12012409c832f128204ec862851f043e50ea0d4d1230f461dac0b089ef03522d445288a9b12962954a5c8a9e9297448c3d4867b1722448c3d1876b297228044a54a51854a545c6a5801d004220145ae86432a3a49520d4c9ef22461ea433d8161022627d45288a79153206a24f7d1230f5219ec3d1876b02c22c745af89ef14ae0964a5c954516992d7e0b08b1d22461e8c5a887a90cf61dac5af8a9b16ee2e46ad689f896ef448c3d182590e1204e41974b5f82265beca8b8d4b004220145ae86410ab23bc49ab84e496bb067c910843c96a3448c3d4867b0f461dac0898b9d04b24c6caa2858716a20edc52b8b4d94aa2d345294b5194c2298c52f8b4d854a08f258ed1230f5219ec0898a5114f206a4632916095bf1444a2b4abf953e2ab612c931b17f52a7e57094c315bd2a6e32589fb29422a1a54cd3d9054a5beca8b8731069a007c0269127047a1744b9d46978ed61a5a192ca311456448c3d1876b145a27aca2783b70649167e1a5859e949b32842568cc892e70a94255835b2caa11fc556496d8bf25952423c4872abd058e2fe81629077485432ec09f083a48ca2e3d5ad183d06a653c95ad14ed05860d4865d2a92058441d9545170e2ce41858a171ad6065a294c3b72572171a0d4c65d02c2192c0d48529153245ec4238b288a5325b489187ab0eca25cc2f18a970a52254c5528a018a3e3c8a4b9d1230f460964782870892db279c12c864b2022280c423c5592af114a62948bb08353058489187a30cba044c0d4884722461e8c3a9876b0c9609648bd85870c6625b41db8b2906165c049758b4e92db2caca9b9701038a14cc5ae465d82262dfc0b081130cba28344b68b5f165e0c2cb808d6b0c3925b6506864b165e0c2c1b6970116d619f4ae089728cbb044c5bb94d516f511562ff933082c311540b0865d1552279c89187ab0eca2a642f18e2b152d197608984550cba25b412c8b2516b6193c32f87a30f561c243b28b910272261626f850d28ad25b608984550cba448c3d1864b12da0964384917b165204e4319880509ba2d3c322923092db044c0b084550cba25b4840834d1c56176424d95511f5925b689187a312da143412c89819daa1c224b6d1230f561d94a2b8a128cbb2dfc5a891230f561d9432e89730a3e260241fcaef095a2b9222ac11308aa2aa48918a9f108e1e8a22ac11308aa2dfc41dcb5b095a2da222ac11308aa044c0d491230f461eac3b2864b10760874116966f107e2d344b68259108304fc384483fa0b650ec5b2483b8352448c3d187ab0eca1d4c3a3864b107e416c41e883b04b245ec2888b290e12157c2b08139028204f49d58017169e434c72a483fa2461e8480387a30ea61dac3258b19108220fc12c917b16561c242c386330abe158409c804927562d74843853306ca567a0d4d1230f461dac0d44455a2461eac3b2845516a22606a2b8b7a908f1dac54c8a9b0d2f0edc34b43258c665482125c3b70b0d06a69ef941b0b0d05860b08aa922461ea433d824a82c3044c4c081a917a6044c1a6816104b217447964161a2461eac3b287a10e021ea43708973163a2ddc42488470a3e0c241348d4f064a0c840b083630aa65354110818505fa3cca0d4c113035226065bf82592a8a2e1a0d4c1a91302420489187a30df2280412c94f32dfa283a4c0c1130cbb420450645e38a3655f2199c2812e7506a65e9811303524afc22a826d84da09642888a9a84db161c9358e3122461e8c38484cb16c106a65e9865d0f5219ec0d48aa904972a9455085ff202d06a608983330bc626042e8824b289252349728b3903aa2934116826d035226fc93b424b82262afc2e8824b069a3cb412c8b7e8497092c4c296b493032f4c32e87a30ed62da44c08b7f076e32ca55fc197167126161168d63036e2afa2f1c1130666178ca2485d1291a4b944c28a4d869a388c7ce8faf2e763eb4b1484071bfa480c7d1498582261744a24826d149a0e2cb9d45e382262f4c32e87a90cf60ccc2e889850bc60d34b5a824bad1609fcb3e824b0be1178e08985d1066605f411685e30a4e3e2479b8fdb1e225d2c0258dcd1b6a1b2cb148e108bc7044c2e884e50936178c5cc84e309da48646b181b72d69178e24d8ff10926)) (q (ReplayFast.packedGroup 6 0x2a2c1d787ef00de155c40e8a27151e193c32f87a90cf6180417a838512da189a300c2a50aa6483c9ec80b904a61f4c808855910f5155e0378a3a875f285c037c06f224622043d48d5d0cd22a6a037c66922461eac3b287a10f461d4c3a3857d1442201c4048309150e28d489584e500de29b41d791bd14c10ebe325851109524b0c8ae91e71caa44d431c811f02820e5c36185610ce501be8de91230f42401c32586690c022884184880b1012201c44087ab0eca1ea433d87750fde29842889043077a0ebc4fc86f322f64d3c53f8561027a393c3398e45090e18ac312806f0aad220644094c3142522063348a1090cb02e49a44669915a224c44087ef22461e8480387a30ea6192c43293d50bf219a41b09655146e17fc519857110a612a48de8a2c90cb448c3d090070ffe29bc51788c30c8615c491e886514d5230e152855310f649043e985f9017254c4ac448ad912615f427291230f42401c32593d50bf219a438383612caa28da451c70714c5224e4408a131126448c3d0900727aa17fc4518571141d228e89187a1200e282c3d1875310a612a48de8a0890a74f5442985309127284c2be84e521aa2452440d1230f561d943d090070c961fbc2be888102aa28dc44984e5237a21dc2b894bb23de144452f41558866067c255864102a9224e3838a3691031fbc89187a30ed615f443b855927be160a43dc2a5247a488494387d890ef19e446647ef8afa1fba42dd0111e72193c28f898a907f0a9447f483ba0223ce43278e288fdf1fbc00b82532a8a294c503883b145623dc2fc88d114b520ee50c864f002e094c808855d14a91fbe00b82530fde20fc513864f0cbe1e8c384964502720ecc41d483f907e193c32f87a30d2e299a41fc4ad14351fbe325801704a61fbc89190110f4615743b586f91442161ca798697076604e4530958514891fbe00b82530c96448c80887a30f521e8431a876b0df219ec8038587076e0ecc18d81390fde20eeac284e48fdf15645048a2d054a490445185f914c60d84313835705ea090c62847dd862218c23c3c02116b90ade15b963889a30edc26847738ae220e2379c5ff1bb11a8ea2b8c908cbb00b43ee46318af21bca0ecc01d03b1171e01394548aeb15d45ab45558aee3eea2a9c5771f1513660a488768833173420c4491a64238220f1c4471d29076606d81d881cb4cbc072415583c60552199c0eb24490cbe06c88ac80cf367c0334323813221ea178c1fb0f0d058614085d102c2427cb5a41618ba20cca0a7c7d90033076c1ad40178226005c00c814f02c20bc41918ae511ae329412c855d2a8a45ec79c832f193e193c28684d9176d0c8e1918ac7065f0964618855d1e72147c840899e86470c8c588900b0a3e42044b3432384b20c8c2ae931b1e7240443b9850d0c621bfc76a831a86470964aa28d11125e123c840832f1e7218b483142f1992e340484089d50a3e402a0b0c019002e0584110883f043f096410f8c83194a1444807421f84b206a42ae8f392022193c714836d0616570428f89c6835312b46664161802e044c64b8cbf0a22198c3d5876528ae34020a7c019002e27fc089814f14fa0964aa28a8b150a157479c90110a36147c3278a4b12a22cf4513414f94b606a453e4019802e058410f88411802005c0a78161043e21041108c35158e123c12c93550272006417a95ef2871006698882c305920a8c05a8018844330042568c0e843f005c51d8017029e05845288a5b035312b4533414f802e05840898c250226210453e40178226448c3d1876b029e005c0d4821f157e448c3d4867b0f460c9424795ad15820964384813909be1434aaf421fa2461e8c3b58ac305e20c9455641a998422fdc89187a90cf6171a00bc14f0352448c3d4867b0f461cdc0b08017043e0bc41919311156e0964aa2870904422fe2191d31122c21c4417a85f90592484c04f80b524661e2c20e85ef09ba052407042f197fa448c3d587650bc646f45f64221827208f440284dd054612dc7eb878a802f05840a781a922461eac3b287a90cf61e8c3a987470c96044c10f822117e6144446183af077a3fcc7d2888110fe21f412c917b0fde55143848561045a2fe409c813d047a005c15190d31caa2fd40fb822505e2074c0f842218226448c3d4867b0f461cdc325869718163fcc388916122f617e417a8559059219742f7421f82c2053c0898bf722461ea433d87a30e6e308438891610bf217fc17a8c1d10760b220a7c1a922461e8c3b5864b02c2044c420821f0986053c8408221153e09648bd931b2a8a161c384855f0ac2232c4da88c9118e012409d832f064641aa110d1230f5219ec3d1877f0ed6192c110855d2aba216c8bd8163237a2b42110d1230f561d943d4867b04421c448b085ff05ea4c8ca2b832f8a1a550428f89d709b238aa110d1230f46192c584825922f61c24319813909ba2014322923119cd053e89187a1200e42044f791230f561d943d4867b029e56b489187ab0eca1e84803890b1212274428f8efd11a2178cb3b8d4f0aa60b7c62f8cf51b9a0884351870f06ce0c74715414f99f2053c4e7421f822605840d4884122461e8c3b5821f05f20cbc1ddd1230f5219ec3d1864b0d2e124489187a30d2e192c4e08a4d1fd6224a17cd1230f561d943d187530e8e1dac325817d045a0eec54f825922f6) (q (ReplayFast.packedGroup 6 0x2642be80a7039a07540e5821f04da0e4417a830120de0eea10fc973241d072e05d92730396087c1a8d4fb2041029e03781a900ce02ec93981f3024e0264223857d044a0d440be826d07220c0481783c72dd217447778dfd1f2607fc0799179014d0f1eb1a8167298e50021ddcf1324da56acb1e426d86f649ca10fc17d24e602ec10f85d920ce0f9c80e826d06f70e2c99f86bb0482488a1a8d62102b2007cb1c422580de06a403380bb24e607cc09380990afa072c2868e7f044a0e441818301113a079484d81c11ae6084ca25901b27a508961129272839702ec93981cb02fa087c2ec906707ce089480e826d9b1a1ebc6fd422587164cfc35d82a32445087e0be821f1f5e3bbc7c98dfd035a07fc36580391b21087e0be81ab035e3c447e08e111b6a07fc77241cba4e602ec0f981272c420564ade9687069a388c2da949328da4f4c01b968b053e21340fc81cb08163a8477541cb9dde3dfc3658dfc82c317f40b0406780ce37e40378197166606a40e5821f0f46448cba3421f80de065c3b5931b04b2073e2888ab8839715743318f3902c217f4aa441618f461ea433d860a80f30444849406780de06a42be81cb00ce08b49958079070e20ea03cc22d069a08bc11383a90c7208842e88fb280cf072c2be8261035201bc033857110760e041b0836f02c23bf45544067ae4a01bc0d481cb039e01e40338e75043e088406b80b120dd087e5e992bf04d901e60a580e701d20dc40e6821f06b257445aa87cf0c8a4f8430f83e11b9d019e03781a9039e052c0e583a90afa098431c8225044202c483881f700f20c942fc880b05ea0dec1c8836100ce0d448048553155200d412c86311a923cb21bdc2f5035e06ac08c84990bb23fe2192d3e1064a17c2112c1a900de072c0e7814b06f61bcc03781a90396073c0a5822506f7035c0588f8f1afa01e49f08325855a00d2112c57d0ba201bc0d481cf039619a42fc967d044a523481242258afa09841128d63036e3cdc7b482851f1108964688aa8839f072c0d4806f0afa0d34711821f039e174411080b120e202b40fb81d102b1088669d8668843f460c1b88390839f0ea431c8fb2839714a441b81a900de073c32086430c7615e42b883bb17a6197c3d1814b056a05140f881cb03a604b41bd850d1f9d052e0a595e6839f20dc0d4806f064a088411284951ebe087c0e74325878e39d41ee86570b7217e46434225878e0c9441b81a90afa09840378221086623340b591310bf2184cb458495060a34ec0e78213044a2344554839116aa4684270449581624d221e3cbd30cbe1e8c3b5826d0352430c1104325906e06a4037834d092a0f1c1c8816b230642fc192483b8af215dc3218357000a17b4230481d88662152405c06f0cc61e8c3d487470ea619ec3138b651ca62dc2379c6691a761bcc1c887d9234a42f2379d02502ce5c42334c5f10bde4f0480c46398a9a4454b8543a988662334b6881d51c720ea2294c06f045a087473f93d0892b06a41dd821f078e10cc0b5911b0a89073e21988cd039e34ec6e443bb8ae22f4c32f87a300de06a41dd8641086659fc8e381d3064a02dc07043c79cfe0886037866304421e8a0e7c433039e15121ddce7f06f7088403742a9a15217d47db85ef055211e469d861e864b07dc0f9812705f34d2484d42218e8e1d4c5968e531655087e10c919f06f506a600b82530352143410f82f900de420411042f98c5a197c4c087a284434044325885a843f06a42be806f078e088424a90fd05f2087c5724221802e094c037857d0442157431c832505f20eea1e3c01704a606a42be87ef0c0201bc1e3849521fa08b49aa813927562d742ac857117a640421e3c01704a606a4aa2857d0fde180403782210ab218b432f87a30f521e8438486970cf6401c09c83c7045a1bcc38885f90be20af40fb43c79cfe16bc152924116ba4af433491bf16c61f02110d475107506a600b82530cc61e8c384813927ae005c129857d0c02198c3d18f390c6618b42ac95450e1204e43b5931b0f42401c3a987ef288e01bc0d48529044218e417c8eaa844308b411093ab16b908861108853078d1fbe019949a878f4be41168bf517f208940fb8dad078d14a600b82530cc61e8c3b5931b0f42401c3a3857d0c0201bc2948f390ab2287c3798cc88353005c12986630f461c243b5931b0f42401c2be860100de0d3471183e703523ce42c3855f0ac2202c3f789b49017012409d813f117e22f483547ef938e263c15288ff0fdd06a600b82530cc61e8c3b5931b0f561d943d090070f5219ec3a3857d0c0214a479c855910160eec0d446f391c21bca405d32b0de650ec388821d0bf2588415e85f08de7302c6689221054a1bcc403cb630fb1125628f84948fdf448c3d090070cd21fbc3798c7c8fdf448c3d187470fde26d43b08c888cd3075420b89710cd20d6c23886452782168c3ef47efa2461e8c42082a50956094c1ad841d0e120754a6b813f13611bce709965483b307643f8466983aa19a20bdd5bd02f60c4c1ac466986b20c4cae4463983523292300c261002d155e714851b237a2eba22fc4b3237a2444834902902164d221d7c21328950766156881882ab15c40aa88650866077c898921502d60a8c01a81d91a761f5422f406f80de0ebc3278a26875f01bc1d7855d0afa5c1c80843af80de) (ReplayFast.packedGroup 6 0x4f9c5acd66f168e2df45b38b592b9a2dca5a3d58716f902b652385710cb20c2cb09953706da035406c864727023cc4b00900503b202b41178225138a14ac70593e91ff1291e25c8659061615c4323497395fa2bb45878b1312e6259245ac2190f8920fe63a8c73107e2fb45238b471746310463991230f461be45ce8bed148e31b40cb825b04ba2eac45a8c549757448c3d1877f0ea6108477e85310a6a0d8431981c52bd20d6a45ac25317da291c45a81d511c65c043ef885508e22eac23e94f30fb204e46f6835a974731cc5ce825317da291c3258ba3032e171c05d8c4d1e26491c6fb84a90272498462a4ba397da291c5a3c027168d2e7663991230f42401c2c885690ad63c6c9ea4acb89fa521a48cc5f9201120fe41f84e490f715aca4082a51cbe1f4c43d483f9596317c63a8b470c96197c3d0900712322fb441f9658959731d43258acb18bd2e46129801696f30e1c3f84b778bfa194c9374b5f84ba096c01a4001800201da5abc37b1f09086e114821a86bf1f4c1af412f848604ba5a8c2cf050a4fe25a6c2371ba20a14b7c4b4383ee07cc093968690b7472442d4b1fa60e0f1a159c197056516062ae900d0eaa1d9c2c04333a36a0ccc96348bfa7a651b4243841d117e2f6a2cbc5fb0b2d25fe2b593331b9206a488e496f81765c642598ef729c22d0a4a2d72305911316262897f06f627044a289bd1cfe13144bf837b22461e8480384b906164a242d794bb1385251689187a30ed6096498d87091cfe25bcb8096fb2251131625c89450989270628f8b1e928b193c12989450dfe1eb432f494586120c6c09c8e7f27562512262c31d00ce26f4327950526660d344e184fd0b2216bc18485590c76197c90c87a30a3e193c58f82690e863d2c26289c0963f14444ad4b1d8f460f363d08753200e214a13ad2f304ea0f320c3cd311c2e061c6aa818d1a69061e70b81871a412b7e6a181e12afd2b668ca95d701152b467168d53030239f2563c4790c3d1a8624286a0957f027404d942d12552ab68158e92837306e42c54aa38c762ee22bac2a10ae92a7e3098e40953712ecb0e850b08fa153254cd70d13c10856b0882151499299e2498c7e94b713f4b1c4a53a5e657e41ab4a518c8215b444c41b9a39e06e2526d625006a09742c948998cb61f5c44c8034915705dc49788ab04f9288612e9502848f096c1234a1b8c8252043c5445da6ea117250cd08520f924be32d892e8fc7055c7398fe31ed245243f1894890170c3c4054a07832e285a45ec4b9117928062b58d7c917b15ac45e49f78966559caa549ef8ad623324ebc55124ce52ea4e7c571202a3e7a4e3c6171baa3e324dac43b09c203924d8c5d11e51262e04f81f693030db44fb8659189125ce5538ac524ea5bec14a8b0b0aba5b0c4b9878115ea1d243b0497393fa5c04562426584ca53024b6c2591545254612c8aa492973f4c24d437586ea05e419f45f78ae234ec07685f70b951da693596610ed1040e4e2852b0206227424d8fd0925f0c3cb16491f9a5a3492484c6192c29110e9c0844291ff07a416248d7816e4d22136c26d11ad23862b883e111af10c41d345178a2e4ef2465c43128d9230e116814a917f17eca6048bd88660f2a456ccab076e334a44ecd571ede31ca449c24d1f5522061ea850690b70c2c78448379a7617c240ed6f30045202e25e913e8ffb05d4b3d807d03791fde9ba916f0f3b044423145c182ea0f743fe94ed097210fca1885c08de70a849c84491913a19743fb4145828a1242128c0b51745091e2ba830d048e094231ccd692cbd18c61b694508c17135c8b384de8aaf560c0ec843108b514a60e8835c89c33b7c2f743db886200d21d4c81d0c820ea20dac1b5035e49ca1ebcd91219a37f2072cb8b01c90f4e04c8f8126450eee21885772b850dee28894d0856b126484942a983a205140f841a9885a42f203cd5092135019e03782a90352019c03c946d27a611cc8de94c8855301bc03381a900f249cc0a48139044a4bf41bd87a328da0aa4218803505460ad42da42a9a7a651b42399273027202ec0f992fd0552073440986bb056b094c38442a9a7a651b423991bd2e46128c99f86bb01ae431a03cc06727ae01e403781ed0352019c8de846308c211cca64416188ea532203cc06f0352019c11292fd0afa46f40b084e5055246f484093d700f205240708325056a35ac3e982f9886239b215ac2f91f1e1e72154c1a900ce01bc0b091bd0afa13942589081044a4bf49eb814901c20ad403c82a916720be432b824d0cf2358217cc5cf1ee90aa6bc482a903d60be2154c1f320e20aa203cc07901090586037819702c109b61eb83d2844b0544af3416186f62ccc59c81a902c22cd2053c5d90ba20f6c20a406780de06a4053822d00ce15f4112837b0f460e3c2be86bb04a6511c3f792a722ee4984136437ba246198c32f864f0aad09b63b5931b0e12525c6044225845a4cac113834d1c46072c18088130faa10b4a0041cb81764cfc14f906e814f06a4033806f017607cc13680a70c76190403781a900ce49cc05d81f3024e02642be837b07220bd41808225078e3c1c0e681d503960eec24ac7d527a50f1e3f788b2844b15f403781a900ce49cc05d837b072207cc04c89730449029e03781a900ce02ec0f980a704db446c5bc40a780de06a403380bb03e6)))) (q (q (ReplayFast.packedGroup 6 0x5c6412e825b0bc20854a3693d321d611cc2c48655203a0ad479886691026083c1c581c08cd30e749398b95267e22441c8819928951956a368b9527a611cc2eb8655267e128ca6c8355115d195618184a2888b0f3c2f086bb1d660e3c9398b95024e111446189e8888b49cc5ca80bb06a253840ea8a5a842b0f3c10a8592879f0274a364215ac22293410a9273024e2e5210ac215071e4cfa10ac215233a08bc10e80bb2c22293412e96250bc20a5415c865501d60ba41c694d328da11144b7892f27a6121c4a5858b266615641e78b0b16262c3c8598ab0879f0f3c4e08edc8cab2de4a6d45e18bc249cc5ca812709fa5c4c4658b5e8bc30e3c1178227267e0a7ca36884d27a5085611682148b7b582c6f04537852a38f21e3c10315050c8e91e82a52caa12ac2a9835b08fe4094191431f854a5954255847f1f1e40946f04103878e30ac5c28103053a0c041ad88ff1a120f1c5c28103060230ac14e933f193a0d6c0ea8ce32722343496982c31a0e382c013826282070f1c6848c2b170a16ac30b853701aa03a40e68227172a3274250848f170a30ac1e381cd06b60a940818ffd17a237547b38fbf063e3adc10b8ff48a6f0f1c6158b850a6e341c2d5d23d054a190c6be45378a6e34341e38d0918562e1448e935119c625c40ea864508e21f7c2a480ec8a6f0f1c6848c2b170a040c5e8841d0956105c6838ce308423274a0084871a1a14ce3298b20878f34246158b8502062f441b0836f06e2343432983c719ee14dc6838dd724c61ee43de867b150614cc14a94830b5652f463445ab883a24742de8711193914ce6158b850ea6040c5e88653123a2d8c07694bd18d216ac31986550bc219141ae81c503aa14cc6714655883a11f49a8945b19c517866158b85123a215467192d30ca916ae3bf810317a20c245c2891d0f361784253841d0b56195664e85bd8faa500229bc2a514010f1e6158d0d06de0d845c2810317a224742be8537054a35f432086430c760d740e28a83108207540e883c719c613748908cc48a6f3424686810317a2194c1b08d0724c61ee43b585368b571074615842115062154671453b8b0a1d3477f4537a9722c12081c103185513d62e88fb48207196c93a8b8505420a74185836d020609f41a04103960a13d4129825919ee2a0c68486ef00ea341c48e970119c6040c68692d3193913d629d807524ea0d2c4ed85372a6e342414a81c51a0e0c6c31a8637150613d4b80878519c61d64299453b960a49d45c282a11a121bbc14a80751a0e0c2c48e86fb0ede1deca5c84f519ee1564a408e068a6f04e409f93d7198913d6b618d0c898b19543288bde88bf14f4b3843678d2a4b82193d5ed014504de3208643026d0c1604991cc85b740d419342858f82025c193425797b6019c5e541bb80ea065a003c52b000d02b664e8ca7297632aa054c22f01d901d693a82ad015202b403a856b0cb60c2c52996132a6e0db437786310692191c1c6820f1c0e4d8c182900480eb02b493a82ad061602a452996fb2a6e0db418e85d104c2005c03a8f2d1e5e0d2c1c5838d13623b3c07f92170e1e1b4432d86ef0692083c0dd94cd0972244422f84eb09f613143f141bb9e5e3b3c0ff883b044606ec28f8f3680eb02a493a82ad0616294c1b680750cb60d2203ac65b2a6e02b4b7d8261002e02a42e8844724ea0ab41858a5306da0c74318834b07160e3412b8f5b1e8e3b6490b870d0e161a1c34894691bd246546b18d7100ea4f7c0f58e4284af0c7412b8f7b1df20a145a88dd1219637fc34191951b3601d49ef81eb1cb5095e18e82db04ae0d9c0ff8f151dce13d4275828509ae2704788425784c20c74386870b22161a449fc8b511ac6095c7739195282a37ca284ce0b04bd040e56589e8815b54dc1b69275055a0c2c0548a530cb60d2405694cd02f21bbc2cf95b52c260e2c1c681030bda191c9b288df037613dc705850903ee579c85485368a135a1c27e85d11ac625ca081d275055a0c2c0548a530b3e56d41c6838b2a6e0db432d8349015a53340bc86ef0556584c284864726ca237c0dd85ef09ee382c0988ac70a6e2d0c0814537a32a040e20a84fd02051426a9b836d24ea0ab418580a914a6196c1a494cd0dde584cb7d831d0ad620ec07090730ba209845ac91bd2376054456c889d093613bc6b18e64815b0db493a82ad061602a4529865b0692167cb7d970126c612e42b585ed0ba209842a084eb09ae3f1488493df1c7502a6185836d2b825bec2b880a9015a291c93a82ad0a6e485432c8261002e0c2c32396132a6e0db4b9388af0a1204c4624450984c2005c32c838d026253340ab9205069216f42d5845b0a125cc45cd45378cb215c493a82ad0616584ca9b836d223a474c2d596eb0c6253341c688af060b382c56580168153291c05685710cb249d4156830b2c265beca9b86470152209c18281eb08c214dcb1084fd16b114de0a8878a860b4d940ab40a9adf62854a9b830b0ae202b490a9275055a584c0e68d3b045e07dc05488de815b107452385710cb254dc0e2830b2df6191c25380ad142a0c143d187530a6e282a182d1230cc65c9c5ab40adaa6e0c2c2b886590c8e04d493a82ad2c264e0401a82ab2df602b41828e67148e0734334884d26ca408c7338b9d04c2450cb1080510cde0e346c389c50a5614ec41f4b9d802e) (q (ReplayFast.packedGroup 6 0x3d4c0368f51237a3a0c2638d6520920bc2263c065273a36e482284799da636944138ec087ff0acc92243f79bce3d2c1e2d0c1008a113c40e42b38a460aca1c1d1571ac90ace0368f5100ca0acc223852513510ace292806d1ea23d2c02c84c300ca041cb238d65007e5bbc3428675004608ce32a8f4c80b3041c1f483f71e9a01646b24209adde11241cb93b90d0901b603691bd093506560838473094106267aa84770941060e6d28ec0814b5bfc70c406da2be111c0368ed3014a46ea0c0c6991ac902962618107081a35947a580f9014a060419c933a830303e401f806500ee1a0c34286b10cea008c1df8f4d002613bc3cc8e82814b00fc03283e707fe01dc7a686850cea008a036d1bd299211cc7c3904c80cb05f40368ed3014a3d440c18d6505663d4c0c4818f1c7e065432d8065138a12c440694c880cb041c0be806d1da602947a881811bce060c6b282b3031208247a9818f1c7e019479f81250466079c76083831e921bac79e881f237a3d649538f191ab20f121c1c06d1da6060c6b282b31ea6063c71f810702fa0624104823303ce06540528f5106e62134374901f1ea901960368ed30306359415981891ea6063c71f81950cb6049410481811bce03c40528f5102fa041c1c18f49274620343918f3d237a01949538f18856702947a8884300da3b4c083817d014a3d44159978904650ace0528f510302379c0c18d65007203c408384c70946126c075846508ea11cc23c84471e9a3d3c05183990d1e1c4c2128f570bb64ce415980790bb1131e05288431ea1060e0528f5102fa46340368ed30306456471f412b82ae054c09584d6830702947a8817d027201b47698f5303063a0c81884df1e9606046f381f5025a56f4ada8069138a14b425c83e708064d147a68f31098e3d3a0c0c0a51ea201b4769817d0bc207b471f87e3088e02dc22c8f4f1e960e5c0c08d65271a40dc1f384031ea63d342368edb105e1c520c0c06d1da617840f681811c7d1f8e0528f51093602947a8806d1da617840f68e3f0fc635940c788bf9ea6210e2058f568fc702947a8817d271a1a662078f568bc301b4769817d020e08cc03685e11da502960368ed3020e05f405282330bc308347aa40a5814a01b476981ed1c7e1a646b281818302063c2f08e828d33436c052441180a64142202c4051ead02960528f4a831b270c6bf417f81ee44b405140a582fa041c05283e707ee022c6b240a5814a01b41c78ed2814b05fc6b28de7031a113c34980a4831b3cfc6b2844f011e05f48798687216a210c6ac818d1c7e015c20890c11e9a1a6427b84ef271d1a6632a8188882338fc02e8031024a049c74181891d8208047488f591ec643047a6418d831e06047a98e83218213bc7a6417f9bce3d5c0be8107011610442048f5322023d32036c17d020e01b46b2818d1d0605fc8ab8e3e8323113c34c418d832238fc0c685e08e1b46546f3419180da3594083808280db087403681908d23209c296853d28123d3a2e3c54f1ea50b6e27388cb1e99041e16d8f530b8e379c08388bf1da5171e3488d6505b63d4c7aa85c71ea23d2c3868189220213ec7a6470d8fc61a446b2870d25fd23ce1c38f48917f171c368c54f1ea11a4616d8f530b8e3d4408682f18a9e3b4a16dcf550caa3d343488de7117e3d2c16d84111ead0b6e2e38f51021e3cfc38682db1eb2188c41f42db80c6171c7a88469089e0bc47a482db28610bc60868ed3021e3cfc0478e850d1e1b447ab42db8b8e3d44227839508d2018c386852d05b63b0429e90e31e9d0b6e02285c71ea2113c0868ed3021e3cfc38680ef21b20bc434c82d10236047c2618f491c7e0b6c02788f2917f1a446f386551e9a359445f8f4b0b8e3d44052869321e6430245fc6910fc6379a348c6551eaa04140838691117e3d2a465c4eb1b723a0a45fc1051aca3d3438680ef007e01dc34185c71ea2224638f90c08fc7171c3f18f50908752fc85a480388923d2a3f1c44f1e951c362e38f510e1a3d4c1fa8f4a8e1b3d5427385c70e173d447a683e91e951b46a3494651e3238fc0d690568d370fe47a5469589f63d52334cf311d8106460c8869b0bc33d4c2758f548b8f04446b2810b1bce00e408a80ef0bc23d4c7aa86692676171c03b869189d61a6a334c5e11ea619562738f548bc304440858de7022a3b4c7a58d6500720fe4bfc85c78d0a1a440888d6502163a6c6f345bf89d63a0a0adc15b108509962ae80bb08c6121c132453f871a07c2222c43306650f3e05d93488773238ca80803483a7074c260967e85d70ea40cb42e9816a0b2210ac60f22122524395912883831f5c1a34079817617841e78215088a097412d946d27a611cc0e0822d045e089c40980ed267e0a7403c81f505d200c41d1938f203a5322174c0bb0bc20f3c222825d04b60854a3693d308e607041138813267e08bc076829d00f207d417682e905d608b410e84870b1200d48bb8129024a05245c5905d294e0e341dc864909d214fc32a85bf0b8e3ec22dfd3d3090e51b420e83c70ac6530445f8d7f0b7d195632a8bd713be332c28985be8cab3b742e3c8d106f514fe6ea88031f7901e603c97191e050706222821527a651b4239825b04ba0f3c2f080bb24e62e54093853f16be5c640e092a7271e171c80e96f72135070605d8445079e49cc5ca812716be) (ReplayFast.packedGroup 6 0x3e7aa800f1e9a139c052400f80023b4c09484591ea2040402c8e3f00c611a40078ec1012207ec05e80cf21a6463a05ec1c91eaa066c04e8107059603b410c8f4905be0b5c1688f591e7e17ac15d80bd0561072602c800103e2003e7aa819b025211647a88f4b07d211a40008ed30202029404e8065020e084c07682cb09d63a0c0fe800e833711f47aa4129832a3d440008ed31e96029402c8e3f1eaa139c2758f4d1d0611a41f491b9018b411cb284001820e00046f380c51ea23d2c052806503361a0cb778d65036604a20cdcf4b014a1c7c860823282531c34000c0a5000204a407b4001813e02946b280f10caa35947a580a500b238fc0328f4d26760004341871f0d6246e40658f552c0e16fa094c1b3231902960528f54818b11cc17340a580b238fc0cd8ec1023e04a46f38f53014a11647a88f4b018a359407e86a8818b02940948de71e9611647a884471ea6016471f80c505b63d32062c0a50252379c06280bb00b238fc7a98f4b099611647a883f509be28fc0c8c4091ead031602c84df1e9638fc7a984cb03d22caa052c47d00b238fc0cd8ec1023e04a46f38f5300ca041c7a580a5018258a40108d652346345c21e86a7018a14b48d840a580b238fc7a5804908fa066c760811f012204a46f38f5300ca041c0528021009a015421e923b1aca3c6429685db00ba0fe46d38ed30b460b2c14f8f3d04720a6c37386870ce65bbc1ca8f5103223d32052cf4b0a7211f402c8e3f03363b0408f81291bce3d4c0328107017e468c35386bf014a3b4c14c84411d3259d429681c9018a080410186a91d063d246b2833b2311029602c8e3f1ea6066c760811f00ca468c35580a48533176c7608059020e07c42d1829f1e7a472c47941e99ea6016471f829903d2132c7a5429980b238fc0248f4a83d3016471f819b1d82019414c8ed303d21b0c3558f4b00b238fc0cd8ec1023e3d4c03291a285cf116425041e9820e168c0f4852d00b238fc0cd8ec1023e0724101836f1e9107a623e819b1d8204a46f38f5300b238fc03281071e96012426582991da6168c0f490530b9211047a68f51088e0b6e76d88910e290a6608f9411231d07a62ed80591c7e3d4c7a584cb0092066c760811f00ca0b2c1558f3d02861a9c37182988337066c7a88f530252379c7aa847d0a7a3d2c1fa80591c7e132c0248213020e0274076806505b63a0c08e91a30d4e1abc371871f0e3a477c7a690232ebe111c1df801505ce07a48b142e78bb60b2c155829b1e790b6e0948de71ea6066c7a88f551dda07a60f482f0859b0e3c79f419b8252379c0838f5508b214f4109845f0b9200c401085772136030488a924082533d54334819b1da6029435581288337066c7aa8d651ea619a4078805900fa38fa0cdc19b01ee464c7aa42b39ea6016471f8065033a3d2c92d972c83371a6407b4191893e060e2008f5681ef3d4402c8e3f00ca041c7a591e11aca03dc1fa8f531eae47d418c8f1881ef3d447a5806500b238fc0098f53240608ca009d1af0d261aac07b84cb2346004c0c8417f88d2113c1f4817e8303016471f9651208a0d9a091c1230d261ad402c8e3f1eaa13acb288e828253016471f811f00ca3d4c8d18f4a8247016471f844708b251946f340a580b238fc361918e8107019417380771e7d01f668b8f4a80ef03fc1114071880e06cc045406d807e5fe202cc065020e01641f380771e9601b403e844708b2379c02280a51aca020c741807101461a4c35a8da50cd23d52038c05900ee01941f3807100fa111c03684591bce3d2c02280a51aca100c7a6840d1ea6041c0418e83018e03cc9ca8ed30e4a079c8228182814b386407891dc80fb01dc0ca806c80e301b403b810700e21164410407180ee01640c0805900ee01b423983e71bce019408384a1088e4bfa036c07700b222fc7ab810700e2020c6b28f4f00ee01641f3806508023d3403680a51bcd01b67a7805900ee10047a6846d1e96041c03880831aca00fc02e809507ce025c03681ed03d63b4c76080f92ff207ec3418f550e5a11dc10b82cb01d901b6029806d229601c67a78f4b00ee01641f38065020e3a0c7ab840b0802103c7a98f4d1aca00fc03e80a51fb2379c39287291042411434684471b4a5fe48718ec11da614b4103807080fb3d2c01f805907ce01946dd8de703da07ac7698ec10b865fe203bcf4b1eaa01f47699159020e016403b807d1da6048c7418f5100ca3594b7786830d621c4c34881828247020c819407d9ea2171c03bc0770a4e016203bcf51020e01dc1c18ed305b63d5203bcf511e9601dc8ac8d6480ef01b40ab806503da47846f340599e9601f4036852b035a359401f902d1da603e40cd8e830a1a04e4032805900ee1a0c34286b10cea43843cc8013024604a42be93c70786111c267849b0e9a3d443d590011139016603e8f4b020e016499d83391ea101f603e81298bb23d5a03ec06d00fa3d2c7a98d6507f200fc0328e750f5e53846f39503012e014c15f914310e23cfc79e80fb059a01dc341868b0e3e1bd417d94d30bae165432b8129286622cc1f08f4c825304a42b494a680db0fdc6b2806d1ea20acc7a983ef1d0601947a592452dde1a0c358854f08f10fde8de807d820e01f21f7c3ef0d2a3d321f7c2b31ea601b47a884c307de0ffc2a78ed308220fda1ffc3ff0566))) (q (ReplayFast.packedGroup 6 0x844032800101360274b898071001a2afca1684ef0fc2147c7d7407181be037402c82110c3d019604e971301be026c415891329a6186ca164059a666162c2c9944300124b9c06e823f214a0f9cb138a5100aa015c6fe8d911cae1ebc0c78faf09d63eca01dcf8d1b6e0a2c79d40098b2600ec0048051019200ac98693232d1a58dc32190952c261fd2004c00900a237ba026c64d0989011e326865f1502280a01dc00900a243240688dee801f3d947fb859b1fc10036ab58fb48013003c0b78031005e00a47078527019200348e982112d1a4fcc201861702fa00247da8faf1f5a3a7c7ce82dd1f7a11ac2658e57034e049c7778ec702024b72008c5ff0bfa2c02007c0c9001a474c1088051232a46048ce8e2f058a0a5400891bd2c4204ac0074011a33a4654291962102ae003e10a8e56801b0034293800f02ee0d32007c00d0a4e4604028919523a600c401480c9069a196c3eb800f06910036018802901920144006865b02ee1f5c1a4834b23a646548c0800f805e290c1628e2e801b00340b7834c801b12f40088505001e100c1ec916d23a6046c0188029005e0324108805107ce185c717834d2d1a05f47078081035604dc00680ed0c7a204c165803b1d16011c2888fbd11a23dac57786d31781011e7fd8eb91fda3f6c7888f891fe207f404a84491d2100ee6ea8617138e3fbc75f8f171fee03fc04a81fd25350046017863b2d19003e017805108260444864816f1d5d003606d8213026e00d2000cf4b00b238fc0088f53099601940048d6500023d3c006800f00760f9c10481831ea1004600784050019003e7aa8f4b0012359400680591c7e019427d84e709e606fc7a984db09960fe44d14009801a064402c8e3f1e9600047a7800f1ea211240048f5309960fd4008845d187100468dd8009801a0024769810700e1003e000800d080611d40048ed3020e46ac8d48460801b00247698f4d001a003c00880470d320aca023c19d231900466b2933b00b238fc0008f4f1e9a002476980651fb21ca43468d7901f60b32007c70b00123b4c07b8de71ea2003400880fd001d00460008f4f1e9a3f64394868d00123b4c07b8de7001a016471f80651af2003e8c88d64801b3d340008f4f073211b4741800d009a0f4400886b30e5e10942ed800f0b2a185a007cf4d00023d3c1cc846d1d06003402683d100221acc39784250ac6176c86886b90e1e3f641f3800f00b238fc08e8063012a041c7ac93390c0e16642fd860522de3c640238671046a08ec03b8ec1040214bc3cd870300fa0d84521832117b901f61b48f4880ef018c0008f4f012a016471f811d0732011c338823508da1cbc21285db00da3d24102836880db0d4cb0240119d06016471f80091da60194008404d80b238fc0048ed300ca1c948228011ade223ca007ce831e9a00047a780591c7e01946b2803b2676003c7ec400d820e111c00681891ea1003e3928729208a1a343089606801b00044018f4e80133d2c10e8f55001e00047a7800908da3d342378f59001a3d4c02c8e3f0022359401d97f90d121b3c34286750196119408384cb072e0efc226841f1bce369c04b8ec10426020c07640119eaa003c0008f4f001211b47a684671ea2100c7a584fb00b238fc7a984cb043a00047a780651d0606f408e938d017a379a006cf5300b2041c1f3869b1aca3d5c9fd84fb004206f404240099e96003c7a980090d3635947aa83eb1e9a01dc6f384fb03023a0a004c0091eb200347a481ff001e3d4c7aa80011e9e025402c8e3f020e01346b2803b01f2004416b88f9042601f4760404d80123d640068f491eaa041c02680c500da0b5c47c80a528d63d5a062cf5500c63d3402f84fb1d0501b60068f4903fe00047a780950e5a1b240ff8065044500260048f4a8023017485697f8801300347a482df03fe003c7a980011e9e025402c8e3f00ca132c0368d65002200240318f4d017a379c03b80c508923d4426f8403115103160008f4f072e016471f804900ca0efc38d86ad028502f622691b2802300047a78095001e3d4c0068f4903fe0b7c0368d6500b238fc00880771bce03cc22696f50d3901de1f39374802300047a78095001e3d4c0068f4903fe0b7c0368d650022013608080f31ea2379ca108f56802300047a7809503fe0b7c0368d65072e016471f84cb0092019487c869d244e1aac38c86e50d920efc223844d1bce013403b91a31e7e004496b96031e7901b602e83f901f242b4036400d801e3d4c7aa821d00023d3c02c8e3f020e086405284770f8a3cf47a5804909960e5c0068d65038601741fc80f900da1a0c34286870e2619d41df844d1bce025c3e08f59060a1edc0fd81fd0a5a3b0474181e5025a0ddc8ec400d80b238fc0078f531e96132c7aa80011e9e0194083800d1eb240d43e08de7013211348d9811f1d81003602c8e3f1e9601247aa8219020e029423b87c51e7a08740008f4f05b200343cf8099012e3b040f78de70f86113486c400d80023d3c79e85df1e96041c79f8f57081e43ac78c92850dda1ccc00684470939029600786d11ea5003e7aa84e7014a003c06280f7017a34f2062cf55014a041c81440bda6ea379a007cf5509ce3d340008f4f00b2003c71f40a589ce3d340008f4f00b238fc1f3800f89d63f640628e828003003c6f380011da603dc05281230329) (q (ReplayFast.packedGroup 6 0x12f4723432184b20edc18d86fb0dfa1dbc29d431f8ae216a481185ee85d312ec25e8b5f05d200d2143c361050d0c1639e878285af146c101428b8f92348c14582891c6d061606f886b0d410586743859b1d5903f62b585f114023e3c2de40c783aa03f201fc5b12885008e18293d700464d846db4023860a12c426b84c31fba008c7fb8447007e3f9c2778ebf05e2061478b838d1f6900fe1ca82d721823854390938d0cea36dc01f83be80473f7418284c305e2126c9eb972f1b6e031c0118fe6818f0c149eb972f1b6e12c426b84ef1d7e06140b08f16804700fc22380230e2a1c6438f869323723f640638fef08b2028c70a43058a5627147fd42fb9b06459402b860a831326740c4898f060a0bec178899b0a36287a17dc99b060a1ea433d8189131e0bec4ca899f0e2217e42ff866f132d0c164cf9123133906264cf899d060a06244cc430585f626542b583051322267c4ce912300fa21dc4c9430585f626544ce899f237a08d484681890f421eac4cc90070eca13f49ea85510bf2121c720914308c50bee4a0899d133e448c3d182fb131e1a5c4c8899d133e448c3d587650bc646f417842fb933a267c4b491230f46192c17d91bd05e21c1c4cd42fb81761dac4c882e704b21c2426492468313176c18291230f5219ec18f85fd2b5a1894243818905f626cc9e98946863f0c1432589d10aba45ec1734305863e0c142ed91230f42530c4cd830b2a6e0c840e289c92bbe48c44ee84a71b550c86b80894c863f448c3d09007063a2e0418f89c9129a176c89187a1200e192caa98665212227642fc8361133625c420b808103aa18fca9196e106b50c7e89187a1200e2e044bb899b175626dc03c894c860b530c4c342f193560bc44d383050406060c4c64305931a0bc44d3896b004e250a178c9ab05e2080c4d682fb8aba51d412c82e685e326ac4b5894300f226844d69123117620fa175c13f13e10b9e16f895d12aa0b9c10289651ec2060c033866312c249d43d182950efe4394aee42e792aa254c49e82df12ba1f444b280672a6e49d40e680f912b212b48de895a85bf0b9c16f8f61237a081216fc96705be2592173c96712ca270416fc2db122a081499994d512bd0b6e4fd82d985b22c4416f8b0f15f60b6c09c91230f462e4438442df954a2c4456182db0272009c58482df155e0b9c12994f30dfe1eb48918b0e85cf0b640898b0e85bf2b0c16c8ae12e022bcc5d58b0e85b32b0c5878b1105ce2bac904908d0f461d1c3a982df05b10b9e58782db029a258c28f82d90376211c9e942d980ce0b6457d42e5854249d216dd3d7161e2bac4fd920905b62abc33187a30e8e1d4c56182dfae0254dc0dd807515e6071458480592b622b8216dcb0f15d6193c33f8b0f063a019c57d8b11161e2bac4fd82db15c22b0c55293ab004e2bccaaa8b0885b727ec16cc079154902f6b8980bc85af0fa41e2415b9a92056a16ac4b111c10b3604b83d2856715a483642b180ea54f214dd6311ded000e30980028533195c56e4271998214aa135c3e71d4909960be8e76848b0f9c7ba40cd9732033211fc0331f7108ee1948fe88473147c7a24235a80a2712119c5710bd1086603a861c842310642c7417f808a05fa104c0270405081655a8ad515a6082410182051592448c3d4867b152e27b40138acf2b5a20fa104cad3040a005c129806715aa192c55a901100ea1574567420595a62a5c102820315aa019c89187a30ed61dfc4f68ab51d1a01d45674205952e01e44f6420398c2318c325883f04062e9432f87a1200e2e0462e807517cd080e18e84e518c10806191831e83ff0ddcb2c41fb8e8e1d4c02c41ef91664f5a0f4c43322e22e0ca0041e581d610f2032c065078d07261b68136817b02f427e41c38ad605ac8a1934883830ddc72e41bfa71a1e7404541a78a4e28f20cec24d058d066e2ff9588832b096457a419193a609644b2418f888e005a0c4c969032e24fa0c1c07500cd0606195834c82df24844ef414380ae5aa209bc30b175104ae06e80df0c4104a68509141287d048eaa996690b39046e2759200820f457c484410185920b0c05c82a1006903f61e4835c81f30a7424a40f78bfa0992078c5492579033e69d88f681972edc2478bdc8193162cb18824e818b3e0c3ed40bd8ad6067c12d825d2e2a10ec01a40a5853a0dbc1ad4083861654dc93a81dd03b60a8414e8e07004202e4a408a4d20de15a42eb408180f20baa03ec4a9163901de1b0939680e3014c09381eb02a50196134800080b312a42dd401180222c0a00ac0b5058900366c48d928013005402c8001063a00241f38d9100e200346fe80771ed9005602c859300ca24bc02a8dee801b01c40048d9100b208442c98001063a15f41f391431bfa474c7ce8039216a35a49e286830d0a3dcc7d490cb0cea0b3c138826b002a0f04223952327920032038c07100b20024a6980650cb6164c03e801f006609141219625207a0704a73948d09ee0b948f18117083501f603280590422164c03e825d14a2162a03ec05904223e748e9807100020024a69859304be523402b861b2b0a395c7da8fbd09963ebc277800d1c0501c602c865b2c120d12032c05900020c7400480990136023404b809d1bfa36447b68fa91d8e03c416a806500e23a7c7da82010242441203bd0bb216901960ba800900b2) (ReplayFast.packedGroup 6 0x195c84095bd03aa07343e983e11535002e9eb9081237a4d840af814700164f5c0f39081007656f48de815d02a5057e0a393d703ce07ac8de803b0936045c99f911b072105768de85d7028e37120a9c6171eba0bc208bc1171295051e840803b0699002e840803b069a4f5c0a4809902a203840f59081007656f42588147058a17d41638d6106023cc40058657207a0a620a3d3d7029202640a880e103ce46f401d911b05460e441e482b9093613f41df40eb81d64a940c241379c3e2b42095c3850585046e69482c28207375430b834d09e9038e019806d8af20a8c1cc4025806a1f4cb6a400fa2be008c012800f26ca35349eb403b8cb600ec258903d004607b201dd15f237a12c401d84dc807b196c0bb880b00da0d2201dc023004a003c32d84b1007600f400f802100a60b1cb1c95790af6038cc038a430691038e01e801f001e014cb1c82c905ea0b1c14e804f00764c4432d84b10a0e367428683790f26118c00b93e9113a0b047a1883e807b00ec9888023004a003c32d84b107064d9401e80e3212e00d42bd812704f21694c03810321324e641c582c282070cb413582f1070e3dfa071c03b0cb600941a493650702596a01ec02526ca00ec0198573007a596c32d8025025500f601293650ae600cc6f2403b807605dc007865b0962038c01e84d721da319c0a9403d807a0ada071c03b020605dc07181530236005c24d83408237014c1648179262200940078c6726ee5c7c0e040e3804a4d940bb8023001e196c2588331222204dc1ab924502360934277952f1cce171201dc10302ee4c440118025001e12c426b815109de13ac0a3815d1e1251b401d826b01c500ee1c1849b0582185c78d838b00750576012800f0cb6057405d844282bb05dc011800f0cb612c416382c905c255e442d82a12a5d051e0a8817902ee008c012800f0cb612c46af806b1cc21504a0c952f02ba0672081c5d9004700949b291bd0206008ca81412b9bca0dfa081c1750a4a349a011c02526ca040c095802327ad04ae992824e8047040c8de873f004a4d942c484b11b56003c32d91db07160e041a4861725ce4bcc06b80eb094637841228f1b0045040e8de865b004a12c46d586df02ee4d942b7856d001e175c5108899056640ec98b9631118a04ac8d3403d803e224a012c03d0c8616448de802504a6051c1858307001e12c426e82350272057c081889d06361bec33d8c332a5230ba0afc30b060e30dc081d08f0cc500968de8643007a162ca408025216214942eb83e10fae03441a587fc807b46f40a3830f0cb612c426e8b1f002e057c0a3819309621374187865b163e420475d8025001e040c195849b0bb222741608f0d1e6a36c401e8eb482bf051c0c9802525fa0c3418784b109ba054401a865b163e003c1f085d5002e126c44e8dd50c2e3fda0a3c30f061a0c2c007815f028d064e2588193061a07b6ab2826283270c2c007830d09620adc26e415fac62057c8af93d7006a054c1ce946c828f42c4012830f061a0c2c321800f096258c40af93d7006a054cb0e8b95085e0e5a081c49b0bb23ddc0a380e2804b003c185830d004a040c0afc4b10172137402b9638828f245c8e08ed118b5040e1bb802481ff17646e240e38b9e368a012c0250fae0e3c9914025820e12c426e838d071e25f4186802d237a0e1c1858643001e196c25881ed23f20b14b67947101d60cfca6493d3004a038c27587cd2309038e25892650882136428040258962462a007c65b0962038c321830d061e4f5c09c83c307920f4404e803508760e7421b90b1271e46f4286800f04a6009410e9049227603fc285820d153503fe183815f0656361c1788193266a1af2012c00f0786038c186830f07a24f5c04e8035073a42c40a984b108760e5c32181f3057a02bc2f880250cb60cec142850a804b038c00784b107a20f0c186830f013a00d41ce843b072e4f5c858815303e60afc012832b072100960718643001e12c41e883c3061a0c3c04e8035073a10ec1cb93d72162054c0f982bd0be20f248de8437015e127415f938f0a1a04e418583070cb6142c88a80e7004a0ca41c84025857a17c42fc938d057e094c18e87ef1402009444e8551266a1d7a012c5950f66051c3a0802507da2a4c69580ff0f2a5f9c36b8d7508d235da007c4b10786038c18793d7061a0f4404e8035073a42c40a991bd08760e5c21b86430792196c27e83d30be20a7c1ed832b0652142c6ca800f05761f1c0f9400f859202bc24e80170206175c44e800e87b70f6c16480af12fa03b21edc2bb1f010f4e2f5849b05860efe00b83be87a30f0c071830d061e190c2fa809b006a58741ef83e11b8d0f261e285f5013600d48af946d0c310f1604e83da87874f5c02b8053078646f42308463085a25121e1c0e306ef0c2c9eb805702a20dda1dfc89d071617647d643998be2347c2fa4397861e0c2c278907721350e0e9c690f101090dde00b8a38868322747d6414791a22fc2071d3d726ca15dc2b585791ad6196c258838301c60e2c1c28b1f1bca0d02071c4b12646051c071815106ed0e0e6b584b126ca05dc2b585790cb60e0c1a496cd1bc90e0e1c086de86ef4c8c30c88b31aa2054a01dc03b1c6608121b7c31b165604fc0c443698de6065a108c65b07ba08421b3c7d906b10d4e1d8851686731b6c31984d08647))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c7d6801381023e741ca8063010e013c72b916f1e5a00dc045817d26ea37f422791af07d21a4c10280130e323ebc1e081a31d3e095408e8672838305f49ba81ad1bfa4b1436541a984b233ea0c8c4150bad05de2c885d082df300c6568259196a019c03a8cb10aba51d465b416b951a2a242fe8a9082cb253c4bc816b083a51b40b5841d02ca05bc0c484b910a905ae4f0816b12f2253c0b289df052a0b9c0c889d300f205da0c8d22d123652e20bbc16513be0a544dc817702ca34ca0bbc5e529d61c420b5c16b032205dc4bc416b92f205ac0bbc94f02ca277c03c818924ea26240bb82f513c22a644f28d330ca618a49a88361038e272a0bbd275131201e44dc8165058a027c4f2865313c234cc919926f0e6905ae0b289df13a634cc68e41658312253c0b289d3004e25e20b2c9e513c21fa44bc894f031204c6152884116c6094c08a8769078d04561528c6a812b3bcc3bb87750efe1ef493e409383f64f4c3af924880c31834468405d80c20174148409180aa560c11281150816252a047d1b502624502046c42d035217ba041c0bd11dd02060bb80810cbe05dc325864f10f205dc32687cb0c960204331808d011e0c2c2cf80830fda243c28c8ecd11d5023e0bb864b114902360bb864b00ea2292041c833125a09640f340818f461dfc040808302ee242c72581831135020e44d87a30efe1cdc42b8095011e024c4078079004e233c49384530bce122c2b1883f26661f2a040c0830f460204048817700ce1e848038737011a0254047816510da241c487864f111e0a94400816b06c2087c05d9233118105ae333947d0bf25b9c3e5416582ca02043d180910e6e0254047816b00f208340139233119105ae04687f302d620243f985f90f5219ec046887b266618943fd848d0ff105ae30b80fd854a21ec07e416582d602043d1809102c905ae04087a301221ea43ba85590ad615a443787cb0382574c41641658f461cdc04a808f2466059403c820d248223220b2c80922fa1fca048c17700ce1dfc39b8095011e024c929890f2466235403c881a81031e8c040877f012602549298862810321440bb8067109215ac2c887a30ea6024404a80810a6a2112040c7a30e6e020491c883c810315ac4f7816b05da4b1c040816481071e8c3bf8083246e1d4c048809503d607b411a80752e0223d4915800b11b908d63d180830efe48dc44a800b0ea61cdc0488095011e221c915888b24660f3c43f41ed8f46020c3bf92370fe601d440441eb82ee21440c1883481071e8c0f681eb0f4607b411a807510a201d43a98737011a024404a808f246614d4464808311e908d641a87370fe6083603c923910fd07ae3a98177011a024404a80930e5607ac3e588a510c60c2c93a836d05424a2450d88eb2456206c6d9890083db223c03a8907121e07ae0bb8095012651cc89141e7a636246c91b41c18bfe17ec496419d804215dc73689b4832708cc0cf4185a44205e6152880682ef0254048817711f605e4472922b0eb21efc49c81850fce227c2cf88730ca619942fc908706c22174b2a892924f224ca0c2c17711f606140bc88e4830b04fc289925682f32054005885c82ef227c0bc8929102a24e40cb970110e6194c49981d51272024404a808f012617f40bb948311a60d8405d841706b6399c6ef4179902a023444f8fc903aa2174152884124aa377402a87d282ef02540478093120a48ca0afc641096e12cc25a80e316ba094401a410388b6118c05b83c48137006c8a3408586e62cfa036c09b013a037406f8922805b038c131400ba7ae12c426b806d029212c4005924d237a02140168b952b4a3bd2042c233033e0a94910809d187900b603681490962002c92691bd0076021444e802d0f9e00941b0892b127621d40818934805b46f4042889d093601b4840800b096249340a4803b02a600b430b85d71baa3fda016c02d0cae21ac1f083f082a711c4052865c81ff2c842fe862d2981021607f800b00da054c1ac83610109054e28686630f461be409c830717220c6a07fc06d029212c4005924d02a50216042850d0076198c3d186f9237a00b407f86630f561d94033820302bb178c64b40ff829204e4258924d237a3acc127858b04a6175c18d8307189d021601d806d001602948de849b0a1a0524258924d214617e40a9802d010a3acc127858b0bae514c32b8e62810b00ec8de9081001612c4926808500ce03fc10141538f9e00941c392fc8207194c6c540ff869a03fa036c00b08e246f484084b1249a02140a4803b1dea126c03681032e4e057418a838b29c23662081c86b0ad24c9a036d1bd001611c477a849b210212c49268085029200ec3fa85d700da20a434f834d1b8901b601d87f5237a057c34f91bd001611c477a849b00da4204258924d010a052401d815f0bae0b04276839f1166005c081406d801611c48de9081096249340428149007608cc1668ef50936057c34f815302ba175c16084ef09da139c1cf935900da00d20a9d1bd001611c477a908109624934042838b02a5057e0a484b1249a46f401d94e10b1600d418a95f10bad057601d84b10cae5c9c18a82431b51054e00591bd0936361c6e284e70bae499418f4085a092021408281f280174f5c0f5814902a2026401d84b10016195c435972702a60c54121819c82a702640a8814910d6) (ReplayFast.packedGroup 6 0x22da160d21307890ae6999805881fb29c415c8a1d0ffe28bc505864f00de29a453782c114da45f407e887b0bf2293c32f93330f521a9402c42c194de530c02742bda66652f402c42b9945e01d45368a71057a0ae402742bd94d2060c0278a6d0c9615748bd89f28573029c3d090070f461dfc18591c924fa0ae49f38a6a8573282c12d825d14d615a445742b1adce15c4b84420981ee065a0c6c18d0b5e17fc5ab4081827e04ec040420595da0edc57142038a26024a099c0bb2e3104be1b081c5224102260898589013a0164811839d072616b42d485b11b5640f472092c9040620e401a812f20ba04cc28d808909ce4992044cdcb0112429a101c3070226094c00e825d062a029c9fe87a30df20dba07ec06d004e03f20f4c06d01f9048e25492f680b30af416082b10412192c15c8205107e01641018079004e197c1588e21143e2f8202cc2c10412081441f82b100ce060ca6a80a71c421ea433d87a30ea61d1c16082bd057208140918be317d201640f48be485830af400582b8857b0ac4104864b05720814593818304065c4c41f82bd20c61ed4243848f06c2155c59d42bd85720ac4737851f21020bc2104c2b9040a0ac45f8818304122d2a15cca4b056208145028a290306080c144c67922f908161448205148a0ac4144820514520ae40339275052a029c3d1877f1a8e20fa144c2b10572019c05387a30ed631c4144931a840b0ae415882bd0aba192c8bd8204857b0ac432582b900ce2fac5a2970118a6002c2cf8c4b0cfa0bc215cc2b104060ae415e8a4500f231c441f8c3f2246123c3d587650aa25504b1e42bd85820af452542c1857a0ac415c8203107e01e4622800b24da402a15ec2b1298620fa15cc975164d0ace2fe82b2856f175c06442b38f021eec30442b1949220fc5f782b3040631dc15b8c6f032e03dc5f782b7032e31bc63b883f18864b4c62b82b125790ade1598c7704062fbc41f88b902622d22159cbef056631bc0138b4885672fbc2ed819700f20adc1598bef0bb6065c41f82b128b6517429b8c76856f2fbc41f877b0f7a0accb808bad162e31da159cc43107e315c9698c7682f305e42b89220856315242a58a4905230754052847110490a2612c8204850b15ac13ec5d70b1509e6188844a84ef3f243e988e884cf154413391e684d702ec034408390f6020a133c4891b5d05860b08eb684ab47449488f2484a345041cc424d845e41c4058936e849306dc1a6424580263dda11bc0a71e8108d628d850f1969084e109856906164724a4088de844b286c109c25b0ae9083639f859083db281c59c41eb86164724425803311d1029e0f580a70076198c891851b0a3e2d2c59e897a83d7029c01d865f0c9a448c5c340a783d605d41a586630a1a197c3268649224649b471883dd0b824c7410894ed2cca12e425d843f07e650bc13b8477207e01fc05341eb8cc6448c5ab41e789760e74b6341c9981e14640c44081810241aa0e3c0810a05070604091ac82d302040b441bd810243120d9c0810ce1068e0408672831f020417e417f8cb20ac2091cbe10d2e2f8a08fc03b0a5504767ce8ea31f45043ea44827c821b0edc12c83210c6a18dc2c2877109a103ce50d84d681df0a0c7fe8249280d028eb7383c6811709a4091407ba3063682031c43112fd017e09f8df6809f33c45ba805f19ba018c0278c8f196e14443318a1f19dd013e02791bd18b1017e363806700be1e8c3318511007632da02fc76b263633ac03a8c1a809f013c57b8cf10cc61e8c3b5805f19ba096498d8c1b030633aa02fccf100be193c3838cee80c701e4539405f80be33945e48cf1009e306c03a927519d60a5489b8cee80bf2f2402f8af7139a01cc32c8cf1009e198c3d486e100c6094c149828f1836099c185928905ea240c5ba825b05d20722031c3e72a05017e5e4865919e20d2c02f811314e601e41588c1a80bf0d2c60d8075189249d41b68638809f013c6788515196e4204539404f939a148467840379f120a247b4401b873a0e942e54013802604440868fad003600dc009810d1dde043c7b980d901ae4dd46fe80890e7e4d8400f80211e5a395c1f2946f0b2a1a4c5a686b50002594413d8e9f066e13dcc03403780260434777810f1ee604447d680ef26ea37f47d1806308d2013c04480371f3a3c74738817f05e2081417b8eca809f004c0888fad021a006e777801b0a9e3eba00dc013021a3bbc0d18e9f03fa0702009cfb3010e013c72b8f9d22de3cb4010801b003e022c0be81c700be004c7d184fb09ce57dc7078e9f037a3ebc2ca93f500f604743f2800123460b2c62382370d4e09649f74013a2de022c043804f00be3e7479680131f5a028c7d781b32bce3a22051c3eb040a09642c9820280bf0204043804f1cae3e748b78f2d006e008400d801f011605f40518fa309f6139cafb8e0f1d3e3ebc9fa807b00be047426591a314ba000451f86a7046e0eac33640a3810e013c72b8f9d006e007400d801f01164dd46fe839503ce3bbc07980a31d8e084c0f08ee90a5a3ea4236844d064e108a051c08126ea37f40458087003e006c7ce804f1cae004c7d681e71dde03cc1ca916f1e5a00dc0be811f031e3ebc0d18e891d3e111c76b80a3063a1a3c74792e31f264a54000418f89960fac8d9818f1491079e0d98faf114e5ac20e3c48108ee)) (q (ReplayFast.packedGroup 6 0xb6c12986630f461be404d81110c960b9c02f8ad682232edc64194f51375026e12986630f461be43d4867b0e8e1cdc08882df01362acca7a8aee81374cc42fc864b1dc2115404d8ab922fa2ba2088d12b0221026e24683b11bc6026c21383fc8223198c3d1874716d20d4c4bd40f38bfa52f204dc3b12b95023e09f80878cee37da015c15d01361cfc015815d0136409c028803904be4c8c028878b01e606b426e402b82ba026c028808f00720164015802f006615bc120824304b6021c06b80d501b2044408b84b31abe412c292809124b606ac122411783c2501c1af8a028137057404d90a1261e045c717915f069a023c02c849b02a2437c2eb814d293e361c32b84ef096222cc27c893e8137457c1a68117011e057401c8059093605442eb8d8701363b3432284dc8137096c04d9055143641020a8c49b029a3eb208bd15f011e057401c80591212045c6c182fb20aa13541a68dab0bae58bc08e4117a3a615ac2eb811714420a6c32b96a0822f000c4848e2f02de045a0a6c0590926433a048d30f04be175c1218868811f057401c808f012215ac0a8814d2c2a20141cc91432ab1054604780390122126c2b5971302ba01649eb851b069a05440a493611b0e527c27784e309ce39e42768243062a09dc459829920463f2a048c00b1bf2016404789830c9e197c3d4867b032e07b45948ee11665023e01c815d056e1fdc047915f0699023e01c815d02be58c4127808d019201e402c8e2f0386023c850816f1b0e3c9cbc494c9215202449b887d3189d05beb18904b096207ba0afc03900b201e40f68071a25637e2029c05300e21f3a0aed5030071056e16d86c5144504c60f68a03142249f4701411780b20d347938143281903361b08e1c80834234ba4403980ce0b5c01c805916f624545bf40398072019c53e80590072146c033891514f100e603380590072146c80187a3008202ec08b9559045a32fc5ca81fb00860754612404180b2400c3d5876502b900e60338039002e01041a689a50e7e002c02c852b0936527a020c039045a005c02c849b0bb201041fd8dc5019a06bc27684e3207a098c02a81f68073016405d811702fa08b4939851b0262176401c838b070206d40cc933f2d160a5a01ccd911bfa3bbc01c8dcd0d95045e03389a50bb22b34005852a808301040db8116808304c407e817d26ea176400981a103620102098c1ab022f176400940419c223ae47398f11008207f436540fd8a360162040c15b1e1d017628e8058809f0d8448c4043808604c408b804f0306305a027c043022e04c403380a70f461dac027801704a64c6c673404f809e010c08b813100ce029c3d1877f0ed603f47468ce6809f2dc4021c043153a045c098804f01fa017457881831575010e08b813100ce013c32580fd010201640af804300ba305412c935524ea4b0409c829d07661adc644405d80ce029c3d1876b263603dc5c84043822e04c42be85d902be0164027864b01fa060c021825325820ecc5fa93d31dea5e2412640438306019c05387a90cf61b8432580170d76111c05d82f507160e3c6fe93710c4e563402e8f2d008607e4301941282bf057c0334081822e04c4033808102bf057c05387a30ed6579498d8b6e82bf045c0988183165902060ca888d032a045c0988067014e1e8c3b5857d009e192c07e825926aa52e4a2792c10c6615842af8c15111202040b7869729f22fd2040c04902720f9cad084dd0312057c2238080832b045c0988067014e1eac3b287a30efe15f402780fd00ea472493a9537052a0a740e68d47092a322412c93550d2e04e44c2816e826304c40ca811705fa13f416c90a1009e192c5968b710cbe1ea433d82e12b0248ba170c0fd2e26121c2478b4f2b06424c17882e085fb065416c8117009e01648958b7083cb42842b58399258e07941994131832a04c416cc117009e0bf416c80fd00f20c7ca618c88863f0bf416c8117009e448c3d4867b2b5a123cac08cdf0f561d9407e800b266658f4a2b42fd85b2045c07e8079009e009c89187a90f5619ec3b28bf50e2217fc17e8c1285b303f416c8027182d0b6608b804f01fa0b646738c1722461e8c3bf87a90eea1e848038321063e3382190cef31c0a2f1218fc0fd022e01e402791230f561d9464582fda666178c02c419596d6304408b804f0c96336432f87a90cf6065407e8cd72b5a54a464282ed890e4f4a0cac117009e23b407e82a516c6045466a81951ab6066a11ad12316ee1e820cac033003e045c02780fd0306076466a83611c3a33620b3c511143d04c607e81971659045e0b38cdb032a013c08b8c8d02ce336c60c813119d233b424782a68263013c07e8b7302ce336c47e813119d9059e5b980fd1832009c6768ce9009e045c646848f2a521e5c3b2800b02ce0f1c9998059046a515a0b3c04f16e603f460c802719da045c646848f19d254a43c690070f221db43c7877f15ea57547028bc6825315ac8da8399086e008409484fc822f33b408b8cdb01fa01e45b9411782ce0bb460c80fd16e602ec9e98117241d059e1768c1905fa03f447e8b7301764f4c9078167039a3e0217ec0fd18320bb417882b511fa2dcc3ec965485e3125cb8842ed983203f4027820919d10ba611394e485c31f640ec40a38bf217fc05142cd848238bc56f42cbae2637c42b584b1094a) (q (ReplayFast.packedGroup 6 0x11402597010085012e02281830616029c3d1877f0ea61dac05080fd11ce33342ae935b08424c5402583ad052a3b8c1ae84af2b2d03f605387a90cf61e8c08e9526814301140c1830b014e1e8c3b5931b0b0633343199230808b029c3d4867b181607bc388916105a60bd42fc848f01fa1eac3b287a30e6e1dac4418c0f0c96178cad68c09242a1074919845112ae027c02280a1075a0b24378869304a6513c88587090ac2058c0d186dd02761eba07ecc07181653546074097945a004c05387a30ed6005c129931b03062982009c0b3012e004c03381ef2a6e49d414e859f01fa02ec0e586b6816707bc01d8066812f004c04b805900ce029c3d181ef016604cc005824f18120ed4b2241338166004c51a40b380ce029c3d1877f0aba07bc3b5931b04a6213c04b805926ba02ca009c1830afa07bc0098067014e1e8c1298155288e1c2409c826b0265055611c93490172098a099c0670026094c04b8059014e1e8cb2283b503de02ce01d8a2c802707bc04b805900ce029c3d4867b0afa176405986bb0716004c28d811f1f5d02ce04b857d0bb207bc03380a70f5219ec0598013007603f2009c2f500b2111c0be834b1e5a004c12c83d705b60aec3158553047a121c2f982448167025c2be85d903de01b403382c9058602cc9ba829f054604cc0be834b0efa3cb47b98d9101da39ec00182cf1bca0002099c1ef0172025c033811f0c1603f204bc1c90266019c0f78155012e02e40e9818303d610cc11c88e303be151c4888773240e13841a58aa283d709bc0e9c1ef02aa02e40998067069607bc0e480a70f461dac0e982052972513ca958a350ab229fc1b689810cb207aa102c1c900ce029c3d1876b03de15f44fc931b1cd25c1a0aac1c90266019c0f7834b04e601b40c1826f10ca3c2c11c8f9b02aa08144718dda84df060c137427383de15f499381d308c604cc033834b03de072405387a90cf61e8c3b584870932125c315808505ea368416482c501da094c14e931b146909be02191bd0392019c05387a30ed627ac51d8a2d289e156403e41d38392019c05387a30ed60b6c12c931b150d072609981ef29fe07bc03380a70f461ea433d81390e12094c12c893705b504ce8de8067014e1e8c0f7826f017604cc18581c902721c241298e250d76072c1c78b94839707541a841c9a37a4cac05d927303ea0e3c07cc1cd01f24cfa099c1ef237a09bc03380a70f464cac05d877f0ed6062474681330e1204e409f927303ea3024103838f039504ce03380a70f461dfc0f7826f237a1dac0e4864b1d1a0624995825304b216d41278ab90cfa010c46b81330546074c01a41c980ce029c3d181ef04de06248de932b0efe1d1c3b58c0f039204fc83e8e8d008630c446b8133086608e41dc426fa37a03f60f7826f0c1e45247349129030603f2137c067014e1e8c384825904de27c403380a70f461c2412c87ab0eca1dfc3a381ef29324574288857f008647bc1398a351cd228da139d27513f2290416d426f80ce029c3d197050e1103f607e8188849f0964560423985461ec20fdc51103f5081631d90c283df019c05387a30ed607bc102931b29865522102c067040a2e3403a8b38840b0814112ca11032e2cca102c1ef00ce029c3d1876b040a160c2ac857d0c021ea433d8225008623345c19068844b019c05387a30ed608142c186330ab20f32102c96d00ce15f403a96c482c7029c3d1876b24d61ea433d86e1063a09bc13982f702c6189a0f7c067014e1e8c3b5895126362e2403a8b3483c3150402141b1814e1982037c06f237a00e2037c22d00de087452e872714f906be1d8805883272f6c5eb92d3176903fe129801700ca09641024065984603fc53d8b7d03260594021800b035e32f411c813f21120194815419394f6064c2cf8bcd008642041168cbd0952065c6818cfb008633fc5568b17172a1ee40e291248327010c53d9081197a12a41168d030b3e2f3432982a919fe2df415288410146382c33281930f721074a5540ff94f62df407f8c23017607544188b95036208b44e9411583aa1f7c42a81b5014a11c42d18ebc81ff03fc611406594f62bf44868075179a2df442081b5054a00b40718b63016a00548938115043e0df403241b7a756010a07fccff192a123c681890d03aa06d467d86e9083a03fa0dac1d5054a0d6c5b1832f0fb106c648681af0176010c17481d5014a11c45ca80ed070e10ac20b41af997a080c53d41ab807206ac5e78c970c9e2db428881ada37a32fa0d5c0391f4e523c28891bd18f10686a618c248333066401d8cba83330664011830b199e029c10987a30f42330caca8cd0833333e40118cc8832b472418582252511063e05d82e901f20d5a0b7c16f1a06167c5ef855d06122a441169273162604e412c886682df01e4548416385a60b74146415f8742105402c415186ca03ec0c7414d8c4652da08ec77f0ed615740b1935a8223144c09f8a1881fb04fc516409b87160d0a01fc0590b16371408e856d0ad247b2003c02b01fa30ec04d815d0056001c02c834d01fa1cfc29592cb1e4e359c01f95fc81370574015834d01fa1cfc2958d8c800f0164003852105cd001e015815d04a600e402c809b05b6001c088912b16d1045ea798b18800f01e41a682df02ae0bac00341118222192c3278b248223017c895897a8137) (ReplayFast.packedGroup 6 0x1247de82370f521dd4014404997822eeca618bbc805329848a88a5e801301140148009061615a41099363043100260149275052a0c2cb098009008a0044979859f02ae0854ada8049002e025c31d856d0dde164c2eb838b02020a2c86e8fd48093055c05387a1200e1e8c3bf82410262097401e8e068053002451d8009146e530c51a4009808a0044004834b0052012405980a70f462cac087825302261eac3b287a90cf61dd43a98319174e053402185692666068c9b1410f814e1e8c04781888167012405387a90cf61e8c03c811304a606240478c0b181e2fccad68c088093065c18592752a6e584c03c82a103a2044c017c25d1c0d00a6004834b008a14344e2837b0cb608440c6966f201201e41b081131cfe542c12e825b06161bbc7034009808a00a4286851b00b24ccc0d6802f00124c0425c804900f2044c5af8e7f07aa5b1a004c0450052146c02c9333035a0024a43811304ba0122004c043008a00a428d8059266606b4087850d001215b4ae1841d03ce02cc1bd410f8ade164412d80498a222caa004c029008a146c02c9333005e06b4004810f207e0dd42a6804902ea39fa024c65b1efa0d12017c02f003a00c44554029808a055401481ab035a0122014c30f00620074014802f09824a2444c404982aa029c3d587650f5219ec3d18747008a010c0d5819b00f205dc0c1915d226a01240ca81988337010c05387ab0eca1e8c3a98045165638bc5d3811282ab029c3d4867b0eea1e8c3a380450022066c02181ab035a06840aa8b2b029a07b489a8049032b029c3d18747226a12a43d587650f42401c3a9801302ee14c4aaf84491702099a0aac043014e1eac3b287a90cf61e8c3a38079022605dc0c1915d027206cc0dc82f512fa426c0ca815528760874ae441b9814e1ea433d91610c4e05542ff8bf88367097411692f910522e5c0dc41ad832e0c2c1728a532b6906ae02293330342084c0cb41a180b2010c05387a30e8e01140bb8915181e07b46f18079180105de61a81771815066e0229701033615a4999936300b2068c24d81a117fa302c10583b11f31068e186804500f24ddcb04950302761424a6495828343029c3d587652b21066eb80819b1bf207b4a618b3283375c0405387a1200e01e40cd8c2d186a554c614419bae02029c3d58765032a0666a2b8154832b23442ff85fd184d060e6058c0f1f7a1894a618fea829b1d1c59584cf0c6618bc0f68df91c06066c2ff8625029a37da0bbc511014e1e8480387a30ea61d1c18e907d1dfa4f5443092c282c7378c15c4155814e1e8c3bf8ca51952327cacd90b7180104ee2c4930f21421f6a08ed1bd005502ce89187a30ea623448f38fbc809f011402791bd0056196c4fb8066809f46f4011802a808b013c022801314f9013e022804f002629da050c0131461013e02291230f42401c9ea85fd002629e2022c0130166448c3d187a10ea6013c02280a12a6e5c040e28043023a04ceaef92c30bfa066208ed1230f461d4c00992c3026502860098c1f00260684610404f8026394400980b322461eac3b287a3009e33e40508043023a04ce0058cb8823b004c28881fb0d450286009804f0166307c67c8efd06c203f4a6a8cf2809f004c05991230f42401c3d487750022013c02180a104ae3bcc6108cf501fa0d8484840fd83aa02944b8841706d20d6c3218e6704f65ba2050d1230f5219eca9482ed0141013e00980390166448c3d090070f464f5477e85fd06c230841b480fd002e324c02782632aaa19149268cba81fb004c0fd91bd197502ce0098cfd1a0203f40598043023a00e45e7931f0f4602840fd81ac823b004c0218cfd014e1e8c3a98c252a6e00ec0e28cbf2b6207ec64b40fd80262dfa059c01301665c0461240b380262dfc07e80bb184a075417480b324c903f60098d01035633f2059c0f10521028600981aa809f1e94009956325d6002c65c842118f101160098e5080230044554804f01420114013801113fd013e0088b0d009e46f401580a70f5219ec0508045032a016416d80111d522c1a027c04505b60044027851113fe198c03c8a1f15c9013e5778011808a013c32580a10512234416d80110e0e0ae2027c0450142013c4f3819705b6474c2e694d51541012e0ea804a809f016428d891505b50116027801315fe03f484687ab0eca004c02280b315b503f6009851f0a2225748408ae6808b004c07e8aff211a1e8c3d587530eca0b6c08e8043122a2e9c022411d802627d457f82db01420ea4b808af9046a2aaa07ec0130a361444022c04500b102860098abd13d6028407e81cf05b6198c3d5876528ae2ada07ed1bd01420164015851b014e1eac3b28ab70167515c16d40a180f22a5204bc1770b19019e8de9502809f004c4fa404b935e417a022d1bd15cd004e0598067008a029c3d187470ed6004c19c83190495004e00980170026029c3d1876b008a012c3a9825326362feca9b81c52586010cb808a54809701140098183014e1e8c3b584ad17fa300402582530b0e0ef42c1855f0ac218cc325887d0e8e15f487e84cf00be28ac09e818903660d2c11686d51c16058c8ba80008097004c00b4045808a004c63f8bf31906535463d864b014e1e940f7830b056631f4b2c804f11ed011605387a30efe025c0228183009633242ae9701008642dc98a404b812e)))) (q (q (ReplayFast.packedGroup 6 0xa62b893630616016432c8d8702be35bc2dc9039008e34ea011c00f02260064028825d0042007c0048007266619642b890b90732008cabc8d6d0b71008e24d815f00b2361c1a5852a8033003c0898009000e4ccc2b88019005204ec128401982265c4c9998059014e1eac3b287a30ea637c42b8802316be146c1f0961d047e107402191e72afa299c2a8400f8012001c6f88571001e520400c85a9048e37c4b898035078a587200cc2c12239003e0078009000e006400193330cb215c4015817f117a273c022909527fa05d4322942f2d324fdc2d48e40808b016428d820d0a56527a015c00f0012001c99980190cb215c4022820d0a5601d445e802b09fa15c432c8647139e0ccc0af85a909ee4a5c6e196ea8057196445e8019266614ac2b886450302034c1e58fcf09fa16a494b80e7258d003e00484fd0012001c9998df100065c8c251810b001e070cbc4802a808b0d2c003402b801201d41268a0280534284a81401985aa0b2a007d7130ae20b2417c8b5e800f4ffc99980590a360024b89800f000e006443d8a37122a28ea00cc0070012003c99980590a36198c3d58765003216a48be9591146d0066999849b00120204059802b0032001c007825d04b6016428d85710cae34bc322802902be361c13887b3147602f4a1796c080534dd48ad902722de483c85583150722092419140198ae2184c88e847b2a21001e00780090166097412d9333000e009c1168019228600a4074960f01ca4dc2014c009001e02cc9998019053e450c003822d0052195c007800901664ccc00c9143000e08b4013825d04b615c4697831528b20952014c25d04b65c4c072814503e62d7c798819c803301e4013825d04b65c4c72091b5153e2d8c30a85a7195e124421e400f801202cc99980590a36198c3d18753000e003c0e180430032230c8a0825f1c8246d4121841d0b42129c2984019801215c4059933300b200ac00781c30086146c3318009142e192c03e88a2801f002405990a11c5e4ccc00380812e2615c400780291c822a7c30a85a90b4e011402f8a03009e1f6400c85f680bf38bc705850904863982027d1b509360164b8980c3140654fc322909d1b0e011e1c58118808b08a411885f68053003c0049333000e5c4c014822d045208c469d911d087203b41558a0280530024059914100a209043c49143001e4ccc24d8e2f00b2146c00380812e2615c40fb802907c612e46d5831506aa0d3c155804505ea0464076854b04350116ae38a128053016428d95110bf21a0450b400f801202cc12993330056016428d849b2142004433187a90dc2001c0be857121720e64120914322821e240288d8702be247c81c81a50e822a4c0fe96070d6a1b3486b8223052603d468c40098012011400780290046029c3d0900703da4f542fc866f00e20162007c029008a0024007804f008e46f415b40478046011c598404f8012003c0148197028e06b2007c009009e00a40048087001e017a043c029001201140118a0280bf00a4022830b24ea54dc1b68981247e53341a4863b059a1642014c11d001301140048029010e025c02f91230f5219ec065804500524ccc07940fb9d324c045af40f3808a0024014808700be025c059825b04a615a4a4080f300f228dc5318811104612ec1f083a7083a10bca6b804281e7001c02c91230f42401c3d186f90c9656bc5fe8bb318fe295c18494f3045a04e49d5811500861e6ca6b85dd27a9017e059825301e630d442c8f97151e334432f807900be37dc3d18ca913c604e43a3822d2756058c02140f3a6660164936849320c2400a065c5fd057902ce2c7815c812f032c5ec865f0f561d940598a35185a01e404b40cb963658f2059cbd90cbe1e8c3a3933300b2057412980b31bee04e43838a8700f204548868ca081670164664912b1999021e11281ed22461ea433d808700b203cc6fc4087808a4ccc014c02901662cc405980870052011403c8a328167021c0148009008a00440658079146e02cc51a40cb846e1ea43ba80cb1665021e0148009010e0042065cb391de62c52043c2370f561d943d4867b0306144404380cb0091021e0438b9e81971ea433d80cb143e2fea043c2370f561d943d4867b0eea01240438c2d012f515c5fd408781963bcc61a40499852515c5fc40298092011404b80790226094c11b87a3005203ec288808681f700240148045009208dc04b80790226094c008810f02621e8438087a90dc21e8c5e98139062e050409e81150f3615942b3814d17aa2494688826920f60184146828f06ca0d8c07d81bc829b00240148045009208dc04b80790226094c008810f02622f4c18b87a3027204543cd813d0282156411b87a30e8e011428884cd0b16175c1f38a1f118e071a098cd0502ce3262087c2370f462f4c0878511011e37dc09c8317022a351464d8d0b13b2555411681b6822b129c254804326024eac1168114821f08dc3d090070f5219ec0658b810a2208dc3d5876528ae327a065d4c30e86032c17f4097846e1e8480387a90eea0024008809702b602cc5c08a848167530c3a18a26812f08dc3d09007150e29fca5d8a8a8093002400881971c06284450994c3215d00a60148197141100a611b87a90cf61dd4004804500223ef4024802900f2025c3888cc922a2330a04bcc7b22a231f2014c0110012) (q (ReplayFast.packedGroup 6 0x89403c806500b223c4011c00b199500660028a89000a2f5c2cf81650022010c1128d0f0016332c0888203091e328a00bc0050022010c11291bd1996080c5444011800a2a240028011044a24ac0ea80a508e2005c05a82e901e203b200bc005002208944958017018e215415088e2802f0014112801103aa029403584711a1e5c0400b8d13125611f42d187d9172a328c24796bf01fa0f1a00bc011044a005c00981d51df616440a980fa802f001411280791511004e0028a8880230014617400f87be10a4b0e40099716010a003c4b3008500160028017001600da002c00f000e08dc3d4867b0012001401b8017002601e45f98c071d02302a007c009002e00dc002800b181d00260098037002e01e4002800f014e00442888009143e3002008c005186a002600780a7002e004c004856b29025c4c03e804311a217e4062400f8032001400b8013000e2f4c01b80790226094c0088237260a1ea43708c29186a225c5cf806104d22f0c007828f05a2054200cc00717a6197c0098037002e01e400c87a1200e00142888a1f2976300200cc7ab0eca005c009803700f2001400385110091004e00c80050026308200cc007000a004c00c94d5183900660028018802f00140098b2f0012001c01182370f461d4c27e8005088a010c199841d23ce001400b811d1655008e00b811d005a001c11b87a90cf62d945b4802316c100b60028b35000e08dc3d58765005a2d6cba39456805b001c11b87a90cf6008c0b38b52804700142ff87111651005e0028013165e005c0028037000e0024b89856b09fa09d419980231f8e11142168e2f005a4a9c03480b70162450c3eb80851afa039c84d853f068d00b62db822b01da0214b05965e8047001400484fd03ca001400484fd066615ac011971308761f6a011c007001213f4129856b04ea005c05387a30df2001401b801f00ae0154157960b03ee0dccb2f838d068e0c1c1b74017800e002400b856b0045005e0098b2f000b002401c8005006e009cb89856b005a010c00b91bd0082018c04682b50fb20764461966e808300b402180170a1a002401c800509fa00dc013856b000e04a415590a12282474c0288d39223a37245638483032100b6004800509fa00dc013804a802f001c01b8009000a009c0d887a30e8e005c83e86f9007213f41298041237a045a00bc139002e087401b8009000a009c00381bb17a6447a00bc037001200140139713007213f42b590a1002e07dcaf3808d056a450c5a04017806e14b4004800509fa009c09482ad0a11001601c8007008200b42e8804700be4bd4a46902504c200dc0048011002e1f748de93e107160e141c780052e7607640a58b4280bf001c01b8041008e1744016803900120044130860100da5ad46b1834d07020e3403f82a903b2155c41d83250aaa2b1a023d68b04fe0a049c8402d80120a9401b80070022174403681b5046e1ea43708841008e4cfc00a802c808f094c15285db05ea0c0415f828d052616ac1be89311ed9010603a8008807300240208075007101060038285001100de0208009006e001c0f48a371476001c11b87a1200e001ca5d8a32808300dc0098007001228c41008a7d14ea033453c40379426285c00394d5141d008e8de827c801f09a4899953a800f001c0238022800f004c00380370012003c2b8972501ae039c1558836801f002402f800f000e004c01c91bd0ae25c941dd8041137a01bc4618e2703b208843ea8385016238d2020c0070026003c01c800907ba195c02380410f42401c5bf93d50bf21b6202fc0470026001c5064029a37e15c43f78b5d036a0a9447b9221009e483c628920b00aa090c40c80290702169ca69404f8606053c40940478012011c47b85f9054a15c40cf9221000e004c32b804f008a3614189811b05ea005c58f87ef1c922d7492f8a792b1229f2027c009008e0a948df804f01764cfc1c2821e809f00240238007002623dc2fc88d114f9011e0038013006f30940048007001e19e4158400f801e0c2c0038013165e00240238003001e001c027803b00b2004c623803714f2245453e40378bb20c3401b88c304c64f4cb9186ba806f004408f81bf1f5e36d4194838b006d013e2b89725061619141368773017221941ee8397014226bc7c086ba808f003c187830b0c8a029c32c80070026005c58f84dd17ee30840b38c04808b191c910819f2c0200a60cf82a52a7d00660098c24801f00240078029000615c4b92936300865c9ca0586590c8e129c05387a30e8e001c009804501aa07fc00c80bb00d204e48ae8b1d197d0116004800f005200ac00185712e4a4d8c021940b0cb2191c25380a7000e03b402282a52136006483a909280331e8480387a30ea6004c00c4045801200ac2b8972500064a1c076402b8ae25c9406b80e7053e20da014c0090ae24d8c32c8647094e00242b88043014e001c0098b1d16fd003e0078023800e1802007c0090ae24d8c02197272b6e196432384a7014e1e8480387a30ea6001c00991bf01c6237c007801990a629f2007c0090ae22d7400380130086129c05387a3016a005c129805703ee2c741168b57181e023c4ea40078012474c0049713000e4ccc05387a30df219642b8800f0226126c129801904ba015402880232ace12e49b1830706160ccc01485a91c825a64044834b06dd) (ReplayFast.packedGroup 6 0xe0419e4015844e02a2009c14502aa059a003c007028e008a003c013005e004401380150026001c00d95370065006e0448421003601942ae8653009618dc183853106b21d641b087bf210d009e00a8013014e009a00ac013002a001c0098043002217f400d80650aba4b4c00580970952013414a90b32bc201dc047404d86b60d741b0830706164bdc32980f48087004c017c2a524aa01b41ad86430309004e00d8065000e0714017804300221574026800b041200cc0098653061212a483c92c2809b004407a86530612012c9698b170f721d4c00592c3012d012e044842123d612a40058012808700bc00381cd038a0a9402184ab2caa10742fc85350eb21efc332804d01ca2d8c067404380a200bc003836103a2026400d8065108204a40c2825301ca422c320823321fe1ee4ab280c52c8900be00d8065008600bc3ab877b24ea01d407d402f8086071401780750021010e005830b038a0264003801b00ca010c028801106da063c0228209002501160bc809280870c2c04b92c30eae1d643bd87bf015a196402180110ae20112021c0890312351c93d866a805f108429a4007800e0184011c0a508e204c40118042800f00bc02f81930036019400380110016012c06b84a92b9e1ce43b3874928f64aea003c061000e0a94094835a80c300bc003801b039a051c03082a50ae2033c91085f5015e1c5c3f7873080c3051c0e2802f00360194008800b00be012c06b8180805f028405d8051004e00bc0fb800b002202ec07981ca805f0284013822f071e03e477a402781760ba4052847127a61f544a54007805e051c003805f002b02ec5ca81f5045a0e1c1c7800b06b25c5c35d4007805e051c072801b00ca111c0308193002a004405e802706d6107400380d6805f00bc008801580360194028805f01ca02840308193002a1e3c3b5926b04a6210200ac2a501fe18948b085f905ea00543ae4051854a02ec99f8385022d00be072801b00ca00bc02f80610b2e1d2c005804b01e61d84076402f80361084013c5db00ca03942ad8061032602f4a60401b8036051c0c680a508e2008e0a6814f1049006e005801b004e01e431f96130046004499980e50cb6014404a40238c7618fca7085910b16097445785d68037538401180e5003654dc18591c903a200bc9f3401b80f201c401180e5004e031c24d8011032201f421081af1f9a006c70d817480e30444011c595004649d418591c905ca1bbc979863107160e341a58e07016a3802011c027002201e40288023011e022c02f4051832a0184038877900a10656210955a8327123c030407d8096004c299807c803710840f18fcd02ea11fc00d41918112023c299805e831b051c0b580090086027432083a3031905ae0a3816a812b023c011809500bd06365af859081f703ec0084189811217f402f418384b20192003c00702cd0606254858080b30fa402c407380e601620bfc49300b105e6287805882ef14b42a641758a5a11020b7c52d2135010e2a1804282d7151402141678a8e010a0b2c42b0085058e219804282bb10e4021415b83b6010a0aac43b0085054e21a804282a310bc021414f8a92010a0a6c54b0085052e0ee8042828f07540214145897e010a09dc4c1008504c625c804281f3026407c4129a37e05e2077c2ef01dd020eb898082819f46fc067408181023602091c6570d81047e25a907e823b21ac14c411b8aee09b208cd7250649045ea85821e822b5c4c43d4113ad7e0392088d33301c9043e07282870401013e15293d92442210402787871f55042eb61927b24c503fe189852881fb01943ad80ff2a0d03ee2ae829526290016002970281eb00140c94065800a0192079c00502dd028e00280a281e300140b540ed800a0592073c0051865039600283c681c700145a340ad800a02b206bc0051159034e0028b36819b001450a40cb800a28e2063c005113903160028d3e8187001488440bd800a375205bc0050ba502ce0028816814f001449a40a1800a24ea04bc0051901023e0028bb4811300146534087800a27f2042c00514b101fe0028a8c80fb00145df4071800a2c4a037c00516cd01ae0028b8e80d300145c94063800a217a030c0051a29017e0028caa80ab001461b4051800a2f7a025c00519a501260028bfe808f00145d04041800a303201cc005114100de0028b22806700145ed402d800a2b12012c0051521008e0028ae2803f00145534019800a289200bc00514c9004e0028cce8023001461780050022010c1128013002e328c00c80592a4a008a00cc005002e328c0088043044a004c00c81651a1e123c088802280330014009822d002e328c00882250032010c49582a9003e00940e2802d1996556405a8884805b00146898653063a4b0c3aa87590ece1efc3328dd51c9a2c2c03281a904950096002802506c2004c00b822d12560d640f881f3137e0d6c322863f0fa64b6c1c895d116aa2202012c005002608b4154801f002e328c687848f0022010c68980190612194c49590870f721cdc01281c503e6420c4df809f199600d42298123083a1564ae14025800a00440218225002600640168d12803f00140088043044a004c00c8d131256007c0198369004a0d840e2802da242008a00bc005044a004c49580bb05d200b400b8165045a2e5407c8301092900b600280131a1e))) (q (ReplayFast.packedGroup 6 0x1401981572a6e0db4185801d025a04d40eb834906864834c03802f006a41340bb94a4806b03b41649195031500ce1b6953706160d2c0b8834302da5a6a017c0ed071241640c540218b3e0db493a8075017a185c00082a12a6e4724185802f0042002432d80c302ae396411d8033000a04c412e8ffe805f0db493a807500020a84a9b830b005e4bcc004803382ae196c01e8349041e5a6a017d275054254dc8e4830b000a052c7038262804f49d415091c90616009c131856911bd009e93a8253000e0a5412e800d80ca0034008400b8022001c059802501e2009ca9b81c50012167c00b80ed005e01940058253000a1d143b0402f861600ca013c007004a006432980f1002200bc33287bb0f7a1db433d8026805f00440038009002e006401280650aba00bc254805b162d00be008800701e20094059800504a601940038d1d054e1074243848f08b60212013c007010e3bcc31280e5266605fa005c007004a15f4008830b2a6e49d40e2829500161bec37b877b0ea204ccacd803101c9002e93a82950012167c00b80ed0186144c18d86350c6e4accb61400580160dc40ad835b054a0044074829501aa0d9c3218645000e059c20e859100ca157491687810ece00142c1400d81e21d6a005c00b06020a74161400b800e0034321802f004e013c18588db0016190c31f864510260b8c01b806503c25e6c3508034806f0194a6395230b9600d2017c00d0c8600bc4099221006d00be006802f00174f6400888db00ca0b0c3228007052a0d540b3841d245a00243c2807f010a002c18240378042003418588db062618fc32280071026054c03281e12f3603ac01ac0bd0ba2001479d402f801a1914013815102ce07841aa82c30f26116a013c3130c8a1f4c08080b910260b1c0b2835502cd0036003807f004e00bc0088007001a00c403280338bfa021c00294b90eb61d9c14a82b324ea194c00c4031826236aa006c0110bfa03942b18651001a189c17a82c3052a4d4cacd402f854a04ac91e4027800e009200fc2a506ae0c441899655095611fc1ad806d003e009c0ad802f01720f12017c0bf00421c5a013c2a506ae0c4cb2a84ab08fe0d6c067969b204a058c6f0401f854a0d5c189835b09560354055969b002705543e9400d8f1e1e343bf90070215002e00b83b701090026004915f0016003400987a727ad003600f800b001a46f40bf807e803f46f4006817f00d500368af801f020e00bc8de800d0962135c9eb840d2f123c848bf8009019603b400991bd00620b240298381004e3dfa018c38b0bb23dfa017c02f2102004c0328005002646f42ec8f34805f00341a68fad004f004c8de85d88047081cb4d4013a7ae457c8de800d004646ec00993ff2c2258bc1a68fa31f3a00fc02c840d1f59004e8af8067004e41548de8012804f008c0338057237a12c4005814901220322011d1bd018e126c258802f0292009c0338057004602447d64023a2be008a017c067004e457c0a14027a2be019c8de800d0962002c82a9361069a36ac2eb803e804700341a6401f8016006e00080d280273b342eb40098012034a006c03b01a600ec004c0cd0003004c243800700d20024006806f032e01d401b8063016e155c09780008027001c0048069032e01d401b8653001a01bc000806b038a4b0c3ac87530f7e1d7c33294bb0aa217e40728e7507362362007d49d13ae04440d7400d8012001c00f819700ea018c00691bd000207340e89081096203b41a681bf249a01cc07081191b1e12140bb400d800e02dc00691bd0bb2126c07182611e690036003819700ea15ac040800d210203b2006c0b7003e01ac0be91bd09360d34106805d2af63d0a004c14700110006a9b8007032e004c13c801b001a0364011802703e226fc9a58003050600bc1ac838100020aa43f580e1001d0006000863b01190006076919910e2000c07280e90066191c01882f3006a000483291a6806b0f64b17403381c20232017c6430119009e003802301d254dc0cb801304f20e1c116838f071a0d640bd86430bde184c24282831d3a3dc47c88ec51a3604841689144804703a406c9537000e065c216847b08fa4d2c1c3822d06b205ec9fb400daa6e001c0cb801304f2002400d801503e626fc01190a9004e035405881050e2e15dc1ce815f005e0d641ae83810bd634bca7380e501de00040768527018e05849468ec28003374c000800d0b364e9474b402f800e006c0cb8013002a07cc4df80232152009c00480b10e2e0e741d180d502ee07c4a9b863f27ee365c8bf402784f203041b383130205008e003801b032e004c00a89bf03e207cc004802302ee03541b88f1f042e030441d81d90626372408f812302b22d5403d4023800e065c009801b002a07c44df81f304f2008c0828027070221c400381970026248c1a789bf03e209e400d802f024a0aa445880ec805f00d40708dc90bde16cc1d34027800e006c0cb8013002a07cc0f889bf0046042406a827906b20e44321831323fe04746e44023800e006c0cb80c106ce19143e9811b2b45006e03681968013002404e80d101b6037406f882502d500260038197002600240ae816b02ce12148c34013a7820d741ad86432e1d00260038197002609e400a81f303e226fc3f887d3006a0d74004813b024a0aa445a816701da04142f6905d09d2) (q (ReplayFast.packedGroup 4 0x4e00880070002002c0018025054a028c00280190ca6005c043810f11ee15c430a819f28a6107401494dd02c5004600380010016000c01282a501464f6439882f5003e0d8419a4007819a000e00880030272000400d8007008204fc076822d24e60124009801500ca060c1db898b268d0056000801b000e000c09c8041027e03b41169273002601240a0813d00aa004418b8015008e194c000801d266603942ff82690e2237043c885650ace1c140e0401d81da08b40008179035e07dc04f84570e761d8ca2b40158696069c24d81af1f31004600d80070059000e00d8007005a006c003800100aa00e4020801d00420194086870900921ee407b801129760394001802b002a2e5493981270046080c022816f01da0f740b983ae8047058ca364021800e000403c80490026044c9998179035e286426980310e9e0c1c6df401d8036001c000805504a6060c03c80132d7e4f9c0724013891e0122000c0e7000201fa006c56b0106004c0cf400580ea00840138001004219648e48005001a0db41859537003a5a6c107809a801b54dc00091c9000a0074b4d820f03f2008c03a8009004219640198157018603b40089275052a0c2c16491951a6e061c132933307ba57c401a800d09fe04046de818301fa05a409b401d8002002401086592392) (ReplayFast.packedGroup 1 0x12000c0658007000a000c00080170166006400580250022021c009810f022a09748e98085001a17342478179001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38106 : (runProg 6 (evenMask 217) (s38106,get4 s38106 0) p38106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h84 h90 h96 h98 h107 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s38106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4099 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R (R Z4922 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1850,(R (R Z5541 u29 29) u127 127),Z1850,Z1850⟩,⟨Z2833,(R Z7011 u98 98),Z2833,Z2833⟩⟩,⟨⟨Z185,(R Z4380 u29 29),Z185,Z185⟩,⟨(R Z968 u84 84),(R (R Z5048 u14 14) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5715 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,(R Z7200 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R Z4647 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1210 96),(R Z5183 u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2236 107),(R (R Z5861 u120 120) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3572,(R (R Z7465 u47 47) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z548,Z4805,Z548,Z548⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5303 u22 22),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6834,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R Z7708 u98 98),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 Z776 48),(R Z4962 u14 14),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1879,(R (R Z5574 u29 29) u120 120),Z1879,Z1879⟩,⟨(R Z2877 u127 127),Z7049,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4416 u29 29) u124 124),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1054,(R (R Z5068 u22 22) u84 84),Z1054,Z1054⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5747 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5219 u22 22) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2262,Z6733,Z2262,Z2262⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z580,Z4838,Z580,Z580⟩,⟨(R u65 Z1701 65),(R (R Z5429 u29 29) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R Z6859 u98 98),Z2640,Z2640⟩,⟨Z3858,(R Z7750 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4215 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4996 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,(R Z5660 u120 120),Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R Z7104 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨(R Z1123 u94 94),(R (R Z5111 u29 29) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4737 u14 14) u29 29),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1389,(R Z5252 u22 22),Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z6760,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3691,Z7581,Z3691,Z3691⟩⟩,⟨⟨Z597,Z4864,Z597,Z597⟩,⟨Z1735,(R Z5472 u127 127),Z1735,Z1735⟩,⟨Z2660,Z6888,Z2660,Z2660⟩,⟨Z3886,(R Z7792 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4250 u22 22) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5017 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5696 u124 124),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7148 u98 98),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4580 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5145 u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2216 107),(R Z5829 u120 120),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3512,(R Z7436 u98 98),Z3512,Z3512⟩⟩,⟨⟨Z499,(R Z4764 u84 84),Z499,Z499⟩,⟨Z1553,(R Z5272 u22 22),Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z6802,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,Z7613,Z3760,Z3760⟩⟩,⟨⟨Z647,(R (R Z4901 u120 120) u124 124),Z647,Z647⟩,⟨(R u107 Z1805 107),(R Z5521 u29 29),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6935,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4036,(R Z7825 u52 52),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4107 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z736 71),(R (R Z4927 u14 14) u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1854,(R Z5547 u29 29),Z1854,Z1854⟩,⟨Z2839,Z7018,Z2839,Z2839⟩⟩,⟨⟨(R Z191 u84 84),(R Z4389 u29 29),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z976,(R (R Z5052 u14 14) u124 124),Z976,Z976⟩,⟨(R u48 Z2038 48),Z5728,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3355,Z7223,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4681 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5187 u84 84) u120 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2240 107),(R (R Z5866 u120 120) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3606,Z7473,Z3606,Z3606⟩⟩,⟨⟨Z555,(R Z4811 u124 124),Z555,Z555⟩,⟨(R u96 Z1649 96),(R (R Z5307 u22 22) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2590,(R Z6841 u28 28),Z2590,Z2590⟩,⟨Z3823,(R Z7728 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4150 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z790 96),(R (R Z4967 u14 14) u29 29),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1898,(R (R Z5578 u29 29) u120 120),Z1898,Z1898⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7074 u98 98),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z284,Z4473,Z284,Z284⟩,⟨Z1062,(R (R (R Z5072 u22 22) u84 84) u127 127),Z1062,Z1062⟩,⟨(R u57 Z2089 57),(R (R Z5751 u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R Z7267 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R Z4715 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R Z5224 u22 22) u29 29),Z1369,Z1369⟩,⟨Z2283,(R Z6738 u28 28),Z2283,Z2283⟩,⟨Z3651,(R Z7520 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z585,(R Z4846 u120 120),Z585,Z585⟩,⟨Z1714,Z5450,Z1714,Z1714⟩,⟨Z2645,(R Z6867 u52 52),Z2645,Z2645⟩,⟨Z3862,(R (R Z7757 u28 28) u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4231 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z5000 u14 14) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5667,Z1925,Z1925⟩,⟨Z3018,(R Z7120 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z314 7),Z4539,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5127 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,(R Z5783 u120 120),Z2145,Z2145⟩,⟨Z3469,Z7398,Z3469,Z3469⟩⟩,⟨⟨Z473,(R Z4746 u14 14),Z473,Z473⟩,⟨Z1393,(R (R Z5256 u22 22) u124 124),Z1393,Z1393⟩,⟨(R u107 Z2438 107),Z6780,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z625 u29 29),(R Z4880 u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1787 u43 43),(R Z5487 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2664,Z6892,Z2664,Z2664⟩,⟨Z3931,(R (R Z7801 u52 52) u98 98),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z5030 u14 14),Z926,Z926⟩,⟨(R u7 Z1984 7),(R Z5700 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7157,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4586 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5153 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2221 107),(R Z5833 u124 124),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3522,(R Z7446 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4770 u22 22) u29 29),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5276 u22 22) u127 127),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u121 Z2535 121),Z6811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7628 u52 52),Z3775,Z3775⟩⟩,⟨⟨Z680,(R (R Z4906 u14 14) u84 84),Z680,Z680⟩,⟨Z1819,(R Z5527 u29 29),Z1819,Z1819⟩,⟨Z2758,(R Z6969 u52 52),Z2758,Z2758⟩,⟨(R Z4044 u124 124),(R Z7834 u47 47),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4112 u14 14) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R (R Z4933 u14 14) u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1864,(R Z5560 u29 29),Z1864,Z1864⟩,⟨Z2850,(R Z7032 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4402 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5056 u14 14) u124 124) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u48 Z2045 48),Z5739,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),Z4695,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2254 48),(R (R Z5870 u120 120) u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3613,(R Z7484 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z564,(R Z4816 u29 29),Z564,Z564⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5311 u22 22) u120 120) u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z6846 u28 28) u52 52),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3828,(R (R Z7738 u28 28) u47 47),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u84 84) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z801 96),(R (R Z4973 u14 14) u29 29),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1903,(R (R Z5583 u29 29) u127 127),Z1903,Z1903⟩,⟨(R u57 Z2941 57),(R Z7079 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4494,Z288,Z288⟩,⟨Z1072,(R (R Z5100 u84 84) u124 124),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5764,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3422,Z7277,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4722 u120 120) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R Z5230 u22 22) u29 29),Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6744,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3665,(R Z7541 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z589,Z4851,Z589,Z589⟩,⟨Z1723,Z5460,Z1723,Z1723⟩,⟨Z2649,(R Z6876 u52 52),Z2649,Z2649⟩,⟨Z3868,(R Z7765 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R Z5006 u14 14),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5671 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7132 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4546 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5135 u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5787 u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3473,Z7412,Z3473,Z3473⟩⟩,⟨⟨Z484,(R (R Z4750 u14 14) u127 127),Z484,Z484⟩,⟨Z1485,(R Z5262 u22 22),Z1485,Z1485⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z6786,(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,⟨Z3733,(R Z7592 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z631,(R Z4891 u120 120),Z631,Z631⟩,⟨(R Z1791 u43 43),(R Z5501 u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6896,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨(R Z3980 u84 84),(R Z7808 u98 98),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨Z158,(R Z4362 u124 124),Z158,Z158⟩,⟨Z942,(R (R Z5034 u14 14) u124 124),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5704 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7166,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),Z4631,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5168 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2225 107),(R (R Z5837 u124 124) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3546,(R Z7452 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z525,(R Z4776 u22 22),Z525,Z525⟩,⟨(R u96 Z1582 96),(R (R Z5289 u22 22) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2544 121),(R Z6816 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3782,(R (R Z7694 u28 28) u47 47),Z3782,Z3782⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4911 u14 14) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1825,(R (R Z5531 u29 29) u127 127),Z1825,Z1825⟩,⟨(R (R Z2767 u118 118) u125 125),Z6988,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R (R Z4066 u14 14) u29 29),(R Z7844 u52 52),(R (R Z4066 u14 14) u29 29),(R (R Z4066 u14 14) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4118 u14 14) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R Z4955 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1868 u98 98),(R (R Z5564 u29 29) u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7042,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4410 u29 29) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5062 u22 22) u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2069,Z5743,Z2069,Z2069⟩,⟨Z3380,(R Z7252 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z386,(R Z4702 u124 124),Z386,Z386⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5212 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2258,(R Z6723 u98 98),Z2258,Z2258⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z575,(R Z4822 u29 29),Z575,Z575⟩,⟨(R u1 Z1672 1),(R Z5421 u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z6851,Z2630,Z2630⟩,⟨Z3833,(R (R Z7743 u28 28) u98 98),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4206 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4977 u14 14) u29 29) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,Z5653,Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7084,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z292,(R Z4508 u124 124),Z292,Z292⟩,⟨Z1103,(R (R Z5105 u29 29) u84 84),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5775,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3428,(R Z7288 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z440,(R (R Z4731 u124 124) u127 127),Z440,Z440⟩,⟨Z1384,(R (R (R Z5234 u22 22) u29 29) u127 127),Z1384,Z1384⟩,⟨Z2332,(R Z6754 u28 28),Z2332,Z2332⟩,⟨Z3674,(R Z7565 u47 47),Z3674,Z3674⟩⟩,⟨⟨Z593,(R Z4857 u124 124),Z593,Z593⟩,⟨Z1730,Z5468,Z1730,Z1730⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,⟨Z3882,(R Z7771 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4244 u22 22) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u26 Z879 26),(R (R Z5010 u14 14) u124 124),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1954,(R Z5686 u127 127),Z1954,Z1954⟩,⟨(R u121 Z3059 121),(R Z7136 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4570,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5140 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5825 u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3503,(R Z7421 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z490 u90 90),(R Z4757 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5266 u22 22) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,⟨Z3739,(R Z7596 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z638,(R Z4895 u120 120),Z638,Z638⟩,⟨(R u107 Z1796 107),(R Z5505 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6900,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,⟨Z4010,(R (R Z7812 u47 47) u98 98),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z164,(R Z4367 u127 127),Z164,Z164⟩,⟨Z961,(R (R Z5044 u14 14) u120 120),Z961,Z961⟩,⟨(R u71 Z2013 71),Z5711,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7192 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),(R Z4642 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1201,(R Z5179 u84 84),Z1201,Z1201⟩,⟨(R u107 Z2232 107),(R Z5857 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3564,(R Z7459 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4782 u22 22) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1591,(R Z5299 u22 22),Z1591,Z1591⟩,⟨(R u121 Z2551 121),(R Z6829 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3787,Z7701,Z3787,Z3787⟩⟩,⟨⟨Z705,(R (R Z4917 u14 14) u84 84),Z705,Z705⟩,⟨Z1833,(R Z5537 u29 29),Z1833,Z1833⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩,⟨(R Z4075 u14 14),(R (R Z7849 u47 47) u52 52),(R Z4075 u14 14),(R Z4075 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4102 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1851,(R Z5543 u29 29),Z1851,Z1851⟩,⟨Z2834,(R Z7012 u98 98),Z2834,Z2834⟩⟩,⟨⟨(R Z188 u84 84),(R Z4381 u29 29),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z969,(R (R Z5049 u14 14) u124 124),Z969,Z969⟩,⟨(R u71 Z2022 71),(R Z5716 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z4648 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1222 96),(R (R Z5184 u84 84) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2237 107),(R (R Z5862 u124 124) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3574,(R Z7467 u98 98),Z3574,Z3574⟩⟩,⟨⟨Z550,Z4808,Z550,Z550⟩,⟨(R u96 Z1640 96),(R (R Z5304 u22 22) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6835,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3806,Z7713,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4134 u29 29) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R (R Z4963 u14 14) u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1893,(R (R Z5575 u29 29) u124 124),Z1893,Z1893⟩,⟨Z2888,(R Z7051 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4418 u29 29) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1056,(R (R Z5069 u22 22) u84 84),Z1056,Z1056⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5748 u124 124),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3388,Z7258,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z402 1),(R Z4708 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1364 u28 28),(R (R Z5220 u22 22) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2270 107),Z6734,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3645,Z7515,Z3645,Z3645⟩⟩,⟨⟨Z581,Z4839,Z581,Z581⟩,⟨(R u65 Z1703 65),Z5444,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R (R Z6861 u52 52) u98 98),Z2642,Z2642⟩,⟨Z3859,(R (R Z7752 u28 28) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4221 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z4997 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1922,(R Z5661 u124 124),Z1922,Z1922⟩,⟨(R u121 Z2962 121),(R Z7105 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,Z4535,Z298,Z298⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5112 u29 29) u84 84) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2136,(R Z5780 u120 120),Z2136,Z2136⟩,⟨Z3445,(R Z7357 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z462 u14 14),(R Z4739 u14 14),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1390,(R Z5253 u22 22),Z1390,Z1390⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6762 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3696,Z7582,Z3696,Z3696⟩⟩,⟨⟨Z598,(R Z4865 u120 120),Z598,Z598⟩,⟨Z1736,Z5483,Z1736,Z1736⟩,⟨Z2661,Z6889,Z2661,Z2661⟩,⟨(R Z3898 u14 14),Z7793,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4251 u22 22) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5018 u14 14) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z5697 u127 127),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7151 u98 98),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4582 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5146 u84 84) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2217 107),(R Z5830 u124 124),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3517,Z7437,Z3517,Z3517⟩⟩,⟨⟨Z514,(R (R Z4765 u84 84) u120 120),Z514,Z514⟩,⟨Z1571,(R Z5273 u22 22),Z1571,Z1571⟩,⟨(R u57 Z2518 57),(R Z6804 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3761,Z7618,Z3761,Z3761⟩⟩,⟨⟨Z649,(R (R Z4902 u120 120) u127 127),Z649,Z649⟩,⟨(R u107 Z1808 107),(R Z5522 u29 29),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6939,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4038 u120 120),(R Z7828 u52 52),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R (R Z4929 u14 14) u22 22),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1861,(R (R Z5548 u29 29) u120 120),Z1861,Z1861⟩,⟨Z2840,Z7021,Z2840,Z2840⟩⟩,⟨⟨(R Z192 u84 84),(R Z4391 u29 29),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z982,(R (R Z5053 u14 14) u127 127),Z982,Z982⟩,⟨(R u48 Z2041 48),(R Z5729 u120 120),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3357,(R Z7225 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),(R Z4683 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R (R Z5188 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2241 107),(R (R Z5867 u120 120) u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3608,Z7479,Z3608,Z3608⟩⟩,⟨⟨Z557,(R Z4812 u127 127),Z557,Z557⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5308 u22 22) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z6843 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3824,Z7729,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,(R (R Z4968 u14 14) u29 29),Z795,Z795⟩,⟨Z1899,(R (R Z5579 u29 29) u124 124),Z1899,Z1899⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7075,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z285,Z4474,Z285,Z285⟩,⟨Z1064,(R Z5096 u84 84),Z1064,Z1064⟩,⟨(R u57 Z2091 57),(R (R Z5752 u124 124) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3415,(R Z7271 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5225 u22 22) u29 29),Z1370,Z1370⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6740 u98 98),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3658,(R Z7527 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z586,(R Z4847 u124 124),Z586,Z586⟩,⟨Z1715,(R Z5451 u120 120),Z1715,Z1715⟩,⟨Z2646,Z6869,Z2646,Z2646⟩,⟨Z3863,(R Z7759 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4235 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R Z5001 u14 14) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5668,Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z7121,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4540,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨Z2151,(R Z5784 u124 124),Z2151,Z2151⟩,⟨Z3470,Z7400,Z3470,Z3470⟩⟩,⟨⟨Z477,(R Z4747 u14 14),Z477,Z477⟩,⟨(R u96 Z1426 96),(R (R Z5257 u22 22) u127 127),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u107 Z2440 107),Z6782,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3712,(R (R Z7589 u28 28) u98 98),Z3712,Z3712⟩⟩,⟨⟨Z626,(R Z4881 u124 124),Z626,Z626⟩,⟨Z1788,(R Z5496 u120 120),Z1788,Z1788⟩,⟨Z2665,(R Z6893 u98 98),Z2665,Z2665⟩,⟨Z3955,(R Z7802 u98 98),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z5031 u14 14),Z938,Z938⟩,⟨(R u7 Z1987 7),(R Z5701 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7158,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4587 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z5154 u84 84) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2222 107),(R Z5834 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3524,(R Z7449 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z519 u43 43),(R Z4772 u22 22),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1578 u32 32),(R Z5286 u22 22),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2538 121),Z6812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3776,(R Z7632 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z683,(R (R (R Z4907 u14 14) u29 29) u84 84),Z683,Z683⟩,⟨Z1820,(R Z5528 u29 29),Z1820,Z1820⟩,⟨Z2761,Z6983,Z2761,Z2761⟩,⟨(R Z4046 u127 127),(R Z7835 u52 52),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4114 u14 14) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R (R Z4934 u14 14) u22 22) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1865 u98 98),(R Z5561 u29 29),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2863,(R (R Z7034 u47 47) u52 52),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4403 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5058 u22 22) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u48 Z2047 48),(R Z5740 u120 120),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3375,Z7244,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),Z4696,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5192 u84 84) u124 124) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2255 48),(R (R Z5871 u124 124) u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3620,Z7485,Z3620,Z3620⟩⟩,⟨⟨(R Z569 u28 28),(R Z4818 u29 29),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1659,(R (R (R Z5312 u22 22) u124 124) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z6847 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3829,(R (R Z7739 u28 28) u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4187 u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z806 u112 112),(R (R Z4974 u14 14) u29 29),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1905,(R (R (R Z5584 u29 29) u120 120) u124 124),Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R Z7080 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,(R Z4502 u120 120),Z289,Z289⟩,⟨Z1073,(R (R Z5101 u84 84) u127 127),Z1073,Z1073⟩,⟨(R u121 Z2115 121),(R Z5765 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3424,Z7282,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4723 u120 120) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R (R Z5231 u22 22) u29 29),Z1378,Z1378⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6746 u52 52),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3670,Z7552,Z3670,Z3670⟩⟩,⟨⟨Z590,Z4853,Z590,Z590⟩,⟨Z1724,(R Z5461 u120 120),Z1724,Z1724⟩,⟨Z2651,Z6877,Z2651,Z2651⟩,⟨Z3875,(R (R (R Z7766 u28 28) u47 47) u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4241 u22 22) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5007 u14 14),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),Z5683,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3031 57),(R Z7133 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4547 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R (R Z5136 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5788 u124 124) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3498,(R Z7413 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4751 u22 22) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1487,(R Z5263 u22 22),Z1487,Z1487⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z6788,(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,⟨Z3735,(R Z7593 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z632,(R Z4892 u124 124),Z632,Z632⟩,⟨Z1792,(R Z5502 u127 127),Z1792,Z1792⟩,⟨(R (R Z2715 u84 84) u120 120),Z6897,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3990,(R (R Z7809 u47 47) u98 98),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z161,(R Z4363 u124 124),Z161,Z161⟩,⟨Z943,(R (R Z5035 u14 14) u127 127),Z943,Z943⟩,⟨(R u71 Z2007 71),(R (R Z5705 u120 120) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3321,(R Z7168 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),Z4632,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z5853,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3547,(R Z7453 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u107 Z526 107),(R Z4778 u22 22),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u96 Z1584 96),(R (R Z5290 u22 22) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2547 121),Z6817,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R (R Z7695 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4913 u14 14) u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1827,(R Z5532 u29 29),Z1827,Z1827⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6990 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R (R Z4067 u14 14) u29 29),Z7845,(R (R Z4067 u14 14) u29 29),(R (R Z4067 u14 14) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4119 u14 14) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z754,(R Z4956 u14 14),Z754,Z754⟩,⟨Z1869,(R (R Z5565 u29 29) u127 127),Z1869,Z1869⟩,⟨(R Z2874 u120 120),(R Z7043 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4411 u29 29) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5063 u22 22) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5744 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3382,(R Z7253 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4703 u124 124),Z387,Z387⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5214 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2259 48),Z6724,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3637,Z7494,Z3637,Z3637⟩⟩,⟨⟨Z576,(R (R Z4823 u29 29) u120 120),Z576,Z576⟩,⟨(R u1 Z1675 1),(R Z5426 u29 29),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z6854 u52 52),Z2632,Z2632⟩,⟨Z3835,(R (R Z7744 u28 28) u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4209 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),(R (R (R Z4978 u14 14) u29 29) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1914,Z5655,Z1914,Z1914⟩,⟨(R u121 Z2955 121),(R Z7093 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R Z4510 u127 127),Z293,Z293⟩,⟨Z1105,(R (R Z5107 u29 29) u84 84),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5776 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3430,Z7289,Z3430,Z3430⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4732 u124 124) u127 127),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1386,(R Z5247 u22 22),Z1386,Z1386⟩,⟨Z2334,(R Z6756 u98 98),Z2334,Z2334⟩,⟨Z3675,(R Z7566 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z594,(R Z4858 u127 127),Z594,Z594⟩,⟨Z1731,Z5469,Z1731,Z1731⟩,⟨Z2657,Z6885,Z2657,Z2657⟩,⟨Z3883,Z7777,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4246 u22 22) u124 124),Z88,Z88⟩,⟨Z897,(R (R Z5011 u14 14) u127 127),Z897,Z897⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),Z5693,(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7143 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4571,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z5826 u124 124),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩,⟨⟨(R Z491 u90 90),(R Z4758 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5267 u22 22) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z6799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R Z7603 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z641,(R Z4896 u124 124),Z641,Z641⟩,⟨Z1797,(R (R Z5506 u120 120) u124 124),Z1797,Z1797⟩,⟨Z2719,Z6916,Z2719,Z2719⟩,⟨Z4018,(R (R Z7813 u52 52) u98 98),Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z166,(R Z4374 u29 29),Z166,Z166⟩,⟨(R Z964 u84 84),(R (R Z5045 u14 14) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z5712,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,Z7195,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z340 7),(R Z4643 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5180 u84 84) u120 120),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u107 Z2233 107),(R Z5858 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3568,(R Z7461 u98 98),Z3568,Z3568⟩⟩,⟨⟨Z540,(R (R Z4783 u22 22) u127 127),Z540,Z540⟩,⟨(R Z1605 u127 127),(R (R Z5300 u22 22) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2556,(R Z6831 u98 98),Z2556,Z2556⟩,⟨Z3789,(R Z7703 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4918 u14 14) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z5538 u29 29),Z1836,Z1836⟩,⟨Z2826,(R Z6997 u28 28),Z2826,Z2826⟩,⟨(R Z4079 u14 14),(R Z7851 u52 52),(R Z4079 u14 14),(R Z4079 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4103 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),(R (R Z4925 u14 14) u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1852,(R Z5545 u29 29),Z1852,Z1852⟩,⟨Z2836,(R Z7015 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z189,(R Z4382 u29 29),Z189,Z189⟩,⟨Z971,(R (R Z5050 u14 14) u127 127),Z971,Z971⟩,⟨(R u71 Z2023 71),Z5726,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z7221,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),Z4675,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5185 u84 84) u124 124),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2238 107),(R Z5863 u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3575,Z7468,Z3575,Z3575⟩⟩,⟨⟨Z551,Z4809,Z551,Z551⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5305 u22 22) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6837 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,Z7714,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4142 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R (R Z4964 u14 14) u124 124),Z785,Z785⟩,⟨Z1894,(R (R Z5576 u29 29) u127 127),Z1894,Z1894⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7071,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4419 u29 29) u127 127),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1058,(R (R (R Z5070 u22 22) u84 84) u120 120),Z1058,Z1058⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5749 u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3390,Z7264,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R Z4709 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5221 u22 22) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2272 107),Z6735,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3647,Z7516,Z3647,Z3647⟩⟩,⟨⟨Z582,Z4843,Z582,Z582⟩,⟨(R u65 Z1704 65),Z5448,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z6864,Z2643,Z2643⟩,⟨Z3860,(R Z7754 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4223 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4998 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R Z5662 u127 127),Z1923,Z1923⟩,⟨(R u121 Z2963 121),(R Z7118 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4536,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5113 u29 29) u84 84) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2138,(R Z5781 u124 124),Z2138,Z2138⟩,⟨Z3446,(R (R Z7359 u28 28) u47 47),Z3446,Z3446⟩⟩,⟨⟨Z467,(R Z4741 u14 14),Z467,Z467⟩,⟨Z1391,(R Z5254 u22 22),Z1391,Z1391⟩,⟨(R (R Z2345 u110 110) u125 125),Z6774,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3707,Z7584,Z3707,Z3707⟩⟩,⟨⟨Z599,(R Z4866 u124 124),Z599,Z599⟩,⟨Z1765,(R Z5485 u120 120),Z1765,Z1765⟩,⟨Z2662,Z6890,Z2662,Z2662⟩,⟨(R Z3903 u84 84),(R Z7798 u98 98),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4252 u22 22) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5019 u14 14) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z5698,Z1977,Z1977⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7153,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4583 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5147 u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2219 107),(R Z5831 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3519,Z7440,Z3519,Z3519⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4766 u84 84) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,(R (R Z5274 u22 22) u120 120),Z1572,Z1572⟩,⟨(R u57 Z2521 57),(R Z6808 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,(R Z7625 u52 52),Z3762,Z3762⟩⟩,⟨⟨Z651,(R (R Z4903 u124 124) u127 127),Z651,Z651⟩,⟨Z1814,(R Z5524 u29 29),Z1814,Z1814⟩,⟨(R (R Z2743 u54 54) u61 61),Z6945,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4042 u124 124),Z7829,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4110 u14 14) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R (R Z4931 u14 14) u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1862,(R (R Z5549 u29 29) u124 124),Z1862,Z1862⟩,⟨Z2842,Z7027,Z2842,Z2842⟩⟩,⟨⟨Z194,(R Z4392 u29 29),Z194,Z194⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5054 u14 14) u120 120) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2042,(R Z5730 u124 124),Z2042,Z2042⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z365 71),(R Z4688 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5189 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5868 u124 124) u127 127),Z2242,Z2242⟩,⟨Z3609,(R Z7481 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z559,(R Z4814 u29 29),Z559,Z559⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5309 u22 22) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6844 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3826,(R Z7732 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4175 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z796 96),(R (R Z4969 u14 14) u29 29),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1900,(R (R Z5581 u29 29) u120 120),Z1900,Z1900⟩,⟨(R u57 Z2939 57),Z7077,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z286,Z4482,Z286,Z286⟩,⟨Z1067,(R Z5097 u84 84),Z1067,Z1067⟩,⟨(R u57 Z2093 57),Z5762,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3417,Z7273,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z424 65),(R Z4719 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5227 u22 22) u29 29),Z1372,Z1372⟩,⟨Z2295,Z6741,Z2295,Z2295⟩,⟨Z3661,(R (R Z7529 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z587,(R Z4848 u127 127),Z587,Z587⟩,⟨Z1718,(R Z5452 u124 124),Z1718,Z1718⟩,⟨Z2647,Z6874,Z2647,Z2647⟩,⟨Z3864,(R (R Z7761 u28 28) u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4237 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z5002 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5669 u120 120),Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R (R Z7129 u28 28) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4542 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5132 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5785 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3471,Z7404,Z3471,Z3471⟩⟩,⟨⟨Z479,(R (R Z4748 u14 14) u120 120),Z479,Z479⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5258 u22 22),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6783 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z628,(R Z4882 u127 127),Z628,Z628⟩,⟨(R Z1789 u43 43),(R Z5497 u124 124),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2695,Z6894,Z2695,Z2695⟩,⟨(R Z3974 u14 14),(R Z7803 u98 98),(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨Z141,Z4347,Z141,Z141⟩,⟨Z940,(R Z5032 u14 14),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5702 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z7163,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),Z4628,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5155 u84 84) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2223 107),(R (R Z5835 u120 120) u124 124),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3525,(R (R Z7450 u28 28) u47 47),Z3525,Z3525⟩⟩,⟨⟨Z522,(R Z4773 u22 22),Z522,Z522⟩,⟨(R u96 Z1580 96),(R Z5287 u22 22),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2541 121),Z6813,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R (R Z7650 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨Z689,(R (R Z4909 u14 14) u84 84),Z689,Z689⟩,⟨Z1822,(R (R Z5529 u29 29) u120 120),Z1822,Z1822⟩,⟨Z2764,(R Z6984 u98 98),Z2764,Z2764⟩,⟨(R Z4047 u127 127),(R Z7838 u52 52),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4115 u14 14) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4935 u14 14) u22 22) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1866 u98 98),(R Z5562 u29 29),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2864,(R Z7036 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R (R Z5059 u22 22) u29 29) u84 84),Z1023,Z1023⟩,⟨Z2053,(R Z5741 u124 124),Z2053,Z2053⟩,⟨Z3376,Z7247,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z369 71),(R Z4699 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u90 90),(R (R Z5208 u22 22) u29 29),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,(R (R (R Z5872 u120 120) u124 124) u127 127),Z2256,Z2256⟩,⟨Z3632,(R (R Z7486 u47 47) u52 52),Z3632,Z3632⟩⟩,⟨⟨Z573,(R Z4820 u29 29),Z573,Z573⟩,⟨(R u1 Z1663 1),(R Z5419 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6848 u98 98),Z2613,Z2613⟩,⟨Z3830,(R Z7740 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4199 u22 22) u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z4975 u14 14) u29 29),Z811,Z811⟩,⟨Z1908,(R (R (R Z5585 u29 29) u120 120) u127 127),Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z7081,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4504 u120 120),Z290,Z290⟩,⟨Z1074,(R (R Z5103 u29 29) u84 84),Z1074,Z1074⟩,⟨(R u121 Z2117 121),(R Z5766 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,(R Z7285 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4724 u120 120) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R (R Z5232 u22 22) u29 29) u120 120),Z1379,Z1379⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6749,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3671,(R Z7559 u52 52),Z3671,Z3671⟩⟩,⟨⟨Z591,Z4855,Z591,Z591⟩,⟨Z1726,(R Z5462 u124 124),Z1726,Z1726⟩,⟨Z2652,(R Z6879 u52 52),Z2652,Z2652⟩,⟨Z3880,(R (R Z7768 u28 28) u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4242 u22 22) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z868,(R Z5008 u14 14),Z868,Z868⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5684 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R (R Z7134 u28 28) u47 47),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4551 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5823,Z2166,Z2166⟩,⟨Z3500,Z7416,Z3500,Z3500⟩⟩,⟨⟨Z488,(R (R Z4754 u29 29) u84 84),Z488,Z488⟩,⟨Z1490,(R Z5264 u22 22),Z1490,Z1490⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),Z6789,(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,⟨Z3737,(R (R Z7594 u28 28) u47 47),Z3737,Z3737⟩⟩,⟨⟨Z635,(R Z4893 u127 127),Z635,Z635⟩,⟨(R u107 Z1793 107),(R Z5503 u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6898 u47 47),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨(R Z3994 u29 29),(R (R Z7810 u52 52) u98 98),(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩⟩,⟨⟨⟨Z162,(R Z4364 u124 124),Z162,Z162⟩,⟨Z954,(R Z5042 u14 14),Z954,Z954⟩,⟨(R u71 Z2010 71),(R (R Z5706 u120 120) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,(R (R Z7170 u47 47) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),Z4635,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5170 u84 84) u124 124),Z1182,Z1182⟩,⟨(R u107 Z2228 107),(R Z5854 u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3550,Z7454,Z3550,Z3550⟩⟩,⟨⟨(R u107 Z529 107),(R Z4780 u22 22),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1585 96),(R (R Z5291 u22 22) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2548 121),Z6822,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R Z7696 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4915 u14 14) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1829,(R Z5534 u29 29),Z1829,Z1829⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6993 u28 28) u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R (R Z4068 u14 14) u29 29),(R Z7847 u47 47),(R (R Z4068 u14 14) u29 29),(R (R Z4068 u14 14) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4120 u14 14) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R Z4958 u14 14),Z758,Z758⟩,⟨Z1871,(R Z5572 u29 29),Z1871,Z1871⟩,⟨(R (R Z2875 u120 120) u127 127),Z7046,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4414 u29 29) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1051,(R (R Z5065 u22 22) u84 84),Z1051,Z1051⟩,⟨(R Z2078 u112 112),(R Z5745 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3384,(R (R Z7254 u28 28) u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R Z4704 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5216 u22 22),Z1341,Z1341⟩,⟨(R u48 Z2260 48),Z6726,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩,⟨⟨Z577,(R (R Z4824 u29 29) u124 124),Z577,Z577⟩,⟨(R u65 Z1698 65),(R Z5427 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z6856 u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3837,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4211 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4991 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z5658,Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z7096,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,Z4513,Z294,Z294⟩,⟨Z1108,(R (R Z5109 u29 29) u84 84),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5777 u124 124),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3433,(R (R Z7290 u47 47) u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4733 u14 14) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1387,(R Z5248 u22 22),Z1387,Z1387⟩,⟨Z2336,Z6757,Z2336,Z2336⟩,⟨Z3677,(R Z7568 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z595,Z4862,Z595,Z595⟩,⟨Z1732,(R Z5470 u120 120),Z1732,Z1732⟩,⟨Z2658,Z6886,Z2658,Z2658⟩,⟨Z3884,Z7778,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4247 u22 22) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z5015 u14 14),Z909,Z909⟩,⟨(R (R Z1973 u98 98) u118 118),Z5694,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7145 u98 98),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4575,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5143 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5827 u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3506,Z7427,Z3506,Z3506⟩⟩,⟨⟨(R Z492 u90 90),(R Z4762 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5269 u22 22),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z6800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,(R Z7605 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z644,(R Z4898 u120 120),Z644,Z644⟩,⟨(R u107 Z1799 107),(R (R Z5507 u120 120) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2731,Z6920,Z2731,Z2731⟩,⟨Z4030,(R (R Z7817 u52 52) u98 98),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z178,(R Z4377 u29 29),Z178,Z178⟩,⟨(R Z966 u84 84),(R (R Z5046 u14 14) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z5713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7197,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R Z4644 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5181 u84 84) u124 124),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u107 Z2234 107),(R Z5859 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3569,(R Z7463 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z546,Z4802,Z546,Z546⟩,⟨(R u96 Z1637 96),(R (R Z5301 u22 22) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,⟨Z3801,(R Z7705 u98 98),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4919 u14 14) u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R (R Z5539 u29 29) u120 120),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2827,(R (R Z6999 u28 28) u52 52),Z2827,Z2827⟩,(R Z4082 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4105 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R (R Z4926 u14 14) u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1853,(R Z5546 u29 29),Z1853,Z1853⟩,⟨Z2838,Z7017,Z2838,Z2838⟩⟩,⟨⟨(R Z190 u84 84),(R Z4383 u29 29),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,(R (R Z5051 u14 14) u120 120),Z973,Z973⟩,⟨Z2030,Z5727,Z2030,Z2030⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),Z4679,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5186 u84 84) u127 127),Z1235,Z1235⟩,⟨(R u107 Z2239 107),(R Z5864 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3579,Z7469,Z3579,Z3579⟩⟩,⟨⟨Z553,(R Z4810 u120 120),Z553,Z553⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5306 u22 22) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6840 u28 28) u98 98),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3821,Z7718,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4143 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z787 96),(R (R Z4965 u14 14) u127 127),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1897,(R Z5577 u29 29),Z1897,Z1897⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7072 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4470,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1060,(R (R (R Z5071 u22 22) u84 84) u124 124),Z1060,Z1060⟩,⟨Z2083,(R (R Z5750 u120 120) u124 124),Z2083,Z2083⟩,⟨Z3412,(R Z7265 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),(R Z4711 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R Z5223 u22 22) u29 29),Z1368,Z1368⟩,⟨(R u107 Z2277 107),Z6737,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩,⟨⟨Z583,Z4845,Z583,Z583⟩,⟨(R Z1706 u98 98),Z5449,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2644,Z6865,Z2644,Z2644⟩,⟨Z3861,(R (R Z7756 u28 28) u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4229 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z4999 u14 14) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7119,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4537,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5114 u29 29) u84 84) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2140,(R Z5782 u127 127),Z2140,Z2140⟩,⟨Z3447,(R (R Z7360 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z470,(R Z4745 u14 14),Z470,Z470⟩,⟨Z1392,(R (R Z5255 u22 22) u120 120),Z1392,Z1392⟩,⟨(R (R Z2346 u110 110) u125 125),Z6779,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3708,(R Z7586 u52 52),Z3708,Z3708⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4867 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1771,(R Z5486 u124 124),Z1771,Z1771⟩,⟨Z2663,(R Z6891 u28 28),Z2663,Z2663⟩,⟨Z3927,(R Z7799 u98 98),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5020 u14 14) u127 127),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5699 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7155 u47 47),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4585 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2220 107),(R Z5832 u120 120),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3521,(R Z7442 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4767 u84 84) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5275 u22 22) u124 124),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2522 57),(R Z6810 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3763,Z7626,Z3763,Z3763⟩⟩,⟨⟨Z679,(R (R (R Z4904 u14 14) u22 22) u84 84),Z679,Z679⟩,⟨Z1818,(R Z5526 u29 29),Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4043 u124 124),(R Z7832 u52 52),(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4111 u14 14) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R (R Z4932 u14 14) u22 22),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1863,(R (R Z5550 u29 29) u127 127),Z1863,Z1863⟩,⟨Z2848,Z7030,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5055 u14 14) u120 120) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u48 Z2044 48),(R Z5731 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R Z4691 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2253 48),(R (R Z5869 u120 120) u124 124),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3611,Z7482,Z3611,Z3611⟩⟩,⟨⟨Z561,(R Z4815 u29 29),Z561,Z561⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5310 u22 22) u120 120) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2610 u98 98) u122 122),(R (R Z6845 u28 28) u47 47),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3827,(R Z7737 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4176 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z798 96),(R (R Z4971 u14 14) u29 29),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1902,(R (R Z5582 u29 29) u124 124),Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7078,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,Z4492,Z287,Z287⟩,⟨Z1070,(R (R Z5099 u84 84) u120 120),Z1070,Z1070⟩,⟨(R u57 Z2102 57),Z5763,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3420,Z7274,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z427 65),(R Z4720 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5229 u22 22) u29 29),Z1373,Z1373⟩,⟨Z2313,Z6743,Z2313,Z2313⟩,⟨Z3663,(R Z7537 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z588,Z4849,Z588,Z588⟩,⟨Z1720,(R Z5453 u127 127),Z1720,Z1720⟩,⟨Z2648,(R Z6875 u47 47),Z2648,Z2648⟩,⟨Z3866,(R (R Z7764 u28 28) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4238 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R Z5004 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z5670 u124 124),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z7130 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4543 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5134 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5786 u120 120) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3472,(R Z7409 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z481,(R (R Z4749 u14 14) u124 124),Z481,Z481⟩,⟨Z1484,(R Z5260 u22 22),Z1484,Z1484⟩,⟨(R u48 Z2472 48),(R Z6785 u98 98),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3715,(R Z7591 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z629,Z4890,Z629,Z629⟩,⟨(R Z1790 u43 43),(R Z5498 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6895,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨(R Z3978 u84 84),(R Z7804 u98 98),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨Z153,Z4355,Z153,Z153⟩,⟨Z941,(R (R Z5033 u14 14) u120 120),Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z5703 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7164 u47 47),Z3318,Z3318⟩⟩,⟨⟨Z334,Z4630,Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2224 107),(R (R Z5836 u120 120) u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3545,(R (R Z7451 u28 28) u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u107 Z523 107),(R Z4774 u22 22),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u96 Z1581 96),(R Z5288 u22 22),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2542 121),Z6814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R Z7693 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4910 u14 14) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1823,(R (R Z5530 u29 29) u124 124),Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z6985,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R (R Z4065 u14 14) u29 29),(R Z7842 u52 52),(R (R Z4065 u14 14) u29 29),(R (R Z4065 u14 14) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4116 u14 14) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1867 u98 98),(R (R Z5563 u29 29) u120 120),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7038,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4409 u29 29) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5061 u22 22) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2057,(R Z5742 u127 127),Z2057,Z2057⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z370 71),(R Z4700 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5211 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2257,Z6713,Z2257,Z2257⟩,⟨Z3633,(R Z7488 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z574,(R Z4821 u29 29),Z574,Z574⟩,⟨(R u1 Z1666 1),(R Z5420 u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z6849,Z2629,Z2629⟩,⟨Z3831,(R (R Z7741 u28 28) u98 98),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4200 u22 22) u29 29),Z35,Z35⟩,⟨(R u1 Z814 1),(R (R (R Z4976 u14 14) u29 29) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1909,(R (R (R Z5586 u29 29) u124 124) u127 127),Z1909,Z1909⟩,⟨(R u57 Z2947 57),Z7082,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R Z4506 u124 124),Z291,Z291⟩,⟨Z1075,(R (R Z5104 u29 29) u84 84),Z1075,Z1075⟩,⟨(R u121 Z2119 121),(R Z5767 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,Z7286,Z3427,Z3427⟩⟩,⟨⟨Z436,(R (R Z4730 u124 124) u127 127),Z436,Z436⟩,⟨Z1381,(R (R (R Z5233 u22 22) u29 29) u124 124),Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z6753,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3672,(R Z7562 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z592,(R Z4856 u120 120),Z592,Z592⟩,⟨Z1729,(R Z5463 u127 127),Z1729,Z1729⟩,⟨Z2655,(R Z6883 u52 52),Z2655,Z2655⟩,⟨Z3881,(R Z7769 u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4243 u22 22) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z878 26),(R (R Z5009 u14 14) u120 120),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5685 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7135 u28 28) u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4552 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z5824,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3501,Z7419,Z3501,Z3501⟩⟩,⟨⟨(R Z489 u90 90),(R Z4756 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5265 u22 22) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6791 u52 52),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3738,(R (R Z7595 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨Z637,Z4894,Z637,Z637⟩,⟨Z1794,(R Z5504 u124 124),Z1794,Z1794⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z6899 u52 52),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,⟨Z4002,(R Z7811 u98 98),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z163,(R Z4366 u127 127),Z163,Z163⟩,⟨Z958,(R Z5043 u14 14),Z958,Z958⟩,⟨(R u71 Z2012 71),(R (R Z5707 u124 124) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R Z4638 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1189,(R (R Z5171 u84 84) u127 127),Z1189,Z1189⟩,⟨(R u107 Z2230 107),(R Z5855 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3563,Z7456,Z3563,Z3563⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4781 u22 22) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1590,(R Z5298 u22 22),Z1590,Z1590⟩,⟨(R u121 Z2550 121),Z6824,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3786,Z7700,Z3786,Z3786⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4916 u14 14) u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1831,(R Z5536 u29 29),Z1831,Z1831⟩,⟨(R Z2771 u125 125),(R Z6994 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4074 u14 14),(R Z7848 u52 52),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 Z765 48),(R Z4961 u14 14),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1873,(R Z5573 u29 29),Z1873,Z1873⟩,⟨(R (R Z2876 u120 120) u127 127),Z7048,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z247,(R (R Z4415 u29 29) u124 124),Z247,Z247⟩,⟨Z1053,(R (R Z5067 u22 22) u84 84),Z1053,Z1053⟩,⟨(R Z2079 u120 120),(R Z5746 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3385,(R (R Z7255 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z4706 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5218 u22 22),Z1358,Z1358⟩,⟨(R u48 Z2261 48),Z6731,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3642,(R Z7499 u52 52),Z3642,Z3642⟩⟩,⟨⟨Z578,(R (R Z4825 u29 29) u127 127),Z578,Z578⟩,⟨(R u65 Z1700 65),(R (R Z5428 u29 29) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),(R Z6858 u98 98),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3854,(R Z7749 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4213 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R Z4992 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,Z5659,Z1920,Z1920⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z295,Z4515,Z295,Z295⟩,⟨Z1114,(R (R Z5110 u29 29) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5778 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3441,(R Z7292 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4734 u14 14) u22 22),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1388,(R Z5250 u22 22),Z1388,Z1388⟩,⟨Z2339,Z6759,Z2339,Z2339⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z596,Z4863,Z596,Z596⟩,⟨Z1734,(R Z5471 u124 124),Z1734,Z1734⟩,⟨Z2659,Z6887,Z2659,Z2659⟩,⟨Z3885,Z7790,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4248 u22 22) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5016 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5695 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7147 u98 98),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4578 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5144 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z5828,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3509,Z7435,Z3509,Z3509⟩⟩,⟨⟨Z493,(R Z4763 u84 84),Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z5271 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2515 57),Z6801,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3759,(R Z7607 u98 98),Z3759,Z3759⟩⟩,⟨⟨Z646,(R Z4899 u124 124),Z646,Z646⟩,⟨(R u107 Z1802 107),(R (R Z5508 u124 124) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2735,Z6931,Z2735,Z2735⟩,⟨Z4031,Z7823,Z4031,Z4031⟩⟩⟩,⟨⟨⟨Z182,(R Z4379 u29 29),Z182,Z182⟩,⟨(R Z967 u84 84),(R Z5047 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5714 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,Z7198,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z342 7),(R Z4646 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u32 32),(R (R Z5182 u84 84) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2235 107),(R (R Z5860 u120 120) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3570,(R Z7464 u98 98),Z3570,Z3570⟩⟩,⟨⟨Z547,Z4803,Z547,Z547⟩,⟨(R u96 Z1638 96),(R (R Z5302 u22 22) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2570,Z6833,Z2570,Z2570⟩,⟨Z3803,(R Z7707 u98 98),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1849,(R (R Z5540 u29 29) u124 124),Z1849,Z1849⟩,⟨Z2830,(R Z7007 u52 52),Z2830,Z2830⟩,(R Z4092 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38106 ok38106)
