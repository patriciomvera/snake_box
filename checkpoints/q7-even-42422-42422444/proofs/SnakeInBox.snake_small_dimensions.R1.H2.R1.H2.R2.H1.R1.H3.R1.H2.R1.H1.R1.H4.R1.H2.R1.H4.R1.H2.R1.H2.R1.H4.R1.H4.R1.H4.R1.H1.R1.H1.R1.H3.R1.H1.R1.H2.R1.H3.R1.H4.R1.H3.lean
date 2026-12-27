import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s30465 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15704612916) (lf 936849887629803542) (lf 155653)) (node (lf 123156108083344) (lf 126458467762204) (lf 123156108083344) (lf 123156108083344)) (node (lf 114362968211596) (lf 128656282927176) (lf 114362968211596) (lf 114362968211596)) (node (lf 140204243271902) (lf 7010483398720960593928) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 221195) (lf 17046757462) (lf 7305793446681575456800) (lf 221195)) (node (lf 24741897609229) (lf 14630436908) (lf 24741897609229) (lf 24741897609229)) (node (lf 14094467220) (lf 17047437398) (lf 14094467220) (lf 14094467220)) (node (lf 3227941) (lf 7969930263337716285448) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 1035911484024389656) (lf 882806693846089776) (lf 12013707411)) (node (lf 1564843) (lf 1080976068271767604) (lf 1564843) (lf 1564843)) (node (lf 1585320401054597152) (lf 1144050660229972070) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408225) (lf 7305703363693911605260) (lf 3408225) (lf 3408225))) (node (node (lf 7969822186296669536392) (lf 9150611964845915668504) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 56630687948871) (lf 8855464076158700388406) (lf 56630687948871) (lf 56630687948871)) (node (lf 130857655943338) (lf 14899675230) (lf 130857655943338) (lf 130857655943338)) (node (lf 1035911486239457304) (lf 7231916391796985692180) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1597575) (lf 139650191646774) (lf 7969930271034297679894) (lf 1597575)) (node (lf 29140078338083) (lf 1117019159478976540) (lf 29140078338083) (lf 29140078338083)) (node (lf 14966972619) (lf 1053967670552854600) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 6272640657369000624136) (lf 3482023) (lf 3482023))) (node (node (lf 112159850864778) (lf 1026943867054456839) (lf 882806693040783396) (lf 112159850864778)) (node (lf 12819243183) (lf 1080987063388209196) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 1117024657037197398) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 5903633720499123699724) (lf 3309873) (lf 3309873))) (node (node (lf 83572884127876) (lf 139648177700888) (lf 7969930285327948841008) (lf 83572884127876)) (node (lf 12819292319) (lf 1026943867054456884) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 82472767504396) (lf 15504007331) (lf 15504007331)) (node (lf 3244399) (lf 7969930265536739541004) (lf 3244399) (lf 3244399))) (node (node (lf 1279039888305635348) (lf 15703834652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166964745) (lf 1117002666804314176) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485263) (lf 828739306377019400) (lf 140203773485263) (lf 140203773485263)) (node (lf 125353386082332) (lf 7453367392674450538516) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 4630683653) (lf 17046175755) (lf 7969885237237047148570) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 17046077484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 101553310987325458780586000) (lf 1117004865827684428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260687) (lf 7010555456314998652936) (lf 3260687) (lf 3260687))) (node (node (lf 1695879) (lf 1117018059967332363) (lf 882806693175001126) (lf 1695879)) (node (lf 16174686353) (lf 1008906378532012084) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244874) (lf 139653413552230) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473729) (lf 7453178237092054122508) (lf 3473729) (lf 3473729))) (node (node (lf 819742003734659206) (lf 8265042148516679974936) (lf 999907981276201030) (lf 819742003734659206)) (node (lf 13624713411) (lf 17047568436) (lf 13624713411) (lf 13624713411)) (node (lf 196819964190790) (lf 90170020102166) (lf 196819964190790) (lf 196819964190790)) (node (lf 3539321) (lf 6125012668180596998164) (lf 3539321) (lf 3539321))) (node (node (lf 10805829783) (lf 119858981683228) (lf 10805829783) (lf 10805829783)) (node (lf 14027399305) (lf 123159932829760) (lf 14027399305) (lf 14027399305)) (node (lf 16175194321) (lf 7305577260705321746440) (lf 16175194321) (lf 16175194321)) (node (lf 9060401196) (lf 7969687076654419230742) (lf 9060401196) (lf 9060401196)))) (node (node (node (lf 581639) (lf 139651399090183) (lf 8191102054232423186464) (lf 581639)) (node (lf 1515685) (lf 109956934729772) (lf 1515685) (lf 1515685)) (node (lf 8265082710607389065360) (lf 9150611993433217990732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3522841) (lf 7231979435594699227144) (lf 3522841) (lf 3522841))) (node (node (lf 9731940489) (lf 83566373601304) (lf 7674755353052736733222) (lf 9731940489)) (node (lf 105015777091763) (lf 136347495432244) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612367) (lf 1117021365481701472) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244363) (lf 828753600296828940) (lf 3244363) (lf 3244363))) (node (node (lf 84122774184073) (lf 1116976278525362200) (lf 8191246189211708604484) (lf 84122774184073)) (node (lf 15369543875) (lf 119858981945398) (lf 15369543875) (lf 15369543875)) (node (lf 16711999689) (lf 111061680865316) (lf 16711999689) (lf 16711999689)) (node (lf 83571943768088) (lf 6272631656766815633428) (lf 83571943768088) (lf 83571943768088))) (node (node (lf 53328528777241) (lf 1117002666804314140) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058123378647646346) (lf 139653412601920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17114783927) (lf 7674521149379438624776) (lf 17114783927) (lf 17114783927)) (node (lf 17046011915) (lf 7674584207470803320854) (lf 17046011915) (lf 17046011915))))) (node (node (node (node (lf 286731) (lf 136348502523956) (lf 7231979443291280621590) (lf 286731)) (node (lf 2886000675) (lf 17047437340) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 1008926176720977992) (lf 7449747535) (lf 7449747535)) (node (lf 1148553160883421374) (lf 7674566185375712411656) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269899) (lf 125358956118027) (lf 7674737335355692335136) (lf 1269899)) (node (lf 1351104630041640972) (lf 131948912230444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 1117015860944044118) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 8781623031379431981064) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 139648177635352) (lf 972878686393663536) (lf 14161207443)) (node (lf 12819259563) (lf 123151745466420) (lf 12819259563) (lf 12819259563)) (node (lf 123709622460577) (lf 1144050660901060720) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 882806691430170636) (lf 3514795) (lf 3514795))) (node (node (lf 10404098780955983101962) (lf 1117021360649863192) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 114362497499206) (lf 62129856897103) (lf 62129856897103)) (node (lf 1116976278524854283) (lf 7969786154746709934100) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 1335443) (lf 9328836672) (lf 6051252716781923729434) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1117024657037197340) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 1080987063388209163) (lf 7305793448880598712356) (lf 647199)) (node (lf 16040452267) (lf 139653278367788) (lf 16040452267) (lf 16040452267)) (node (lf 15101272265) (lf 1035951074228093024) (lf 15101272265) (lf 15101272265)) (node (lf 3473717) (lf 6493929530858903093260) (lf 3473717) (lf 3473717))) (node (node (lf 30238650343447) (lf 918817891968090136) (lf 882809992917844030) (lf 30238650343447)) (node (lf 140200551833775) (lf 1117015860944044084) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876069) (lf 96766418878476) (lf 1876069) (lf 1876069)) (node (lf 3408241) (lf 5903633724897170210836) (lf 3408241) (lf 3408241))) (node (node (lf 2214846491) (lf 100059182432284) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 128656551280704) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372026984762366017742) (lf 7453115184498247565320) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 15704612892) (lf 7674737328758622568468) (lf 15704612892) (lf 15704612892)))) (node (node (node (lf 13221568645) (lf 119860190306376) (lf 6493992592248802672672) (lf 13221568645)) (node (lf 15503515811) (lf 1026920777309929516) (lf 15503515811) (lf 15503515811)) (node (lf 132505178595533) (lf 1035947774753685580) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195157) (lf 7674638242969750470664) (lf 3195157) (lf 3195157))) (node (node (lf 7600842271574581133446) (lf 1117019160485757030) (lf 999900283486847014) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1080963973643681844) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 1117024663613931632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457347) (lf 6272613637970259607564) (lf 3457347) (lf 3457347))) (node (node (lf 48929945346069) (lf 9150485864056349065240) (lf 999913478834339920) (lf 48929945346069)) (node (lf 14161600707) (lf 900819985864589366) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 118757322850326) (lf 15504007335) (lf 15504007335)) (node (lf 3383707) (lf 6051252713483388846100) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 5771886620) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 131956025983040) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507124760752) (lf 8191020976244990836744) (lf 132507124760752) (lf 132507124760752)) (node (lf 14630871084) (lf 6493974572352735019030) (lf 14630871084) (lf 14630871084)))) (node (node (node (lf 1630343) (lf 112159246434380) (lf 7305703374689027883040) (lf 1630343)) (node (lf 1515657) (lf 1035937872303685676) (lf 1515657) (lf 1515657)) (node (lf 8855446076609772716176) (lf 1144040762880344140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3391773) (lf 8191210127429340741640) (lf 3391773) (lf 3391773))) (node (node (lf 10805715081) (lf 1035911484024258584) (lf 8191327237512327004198) (lf 10805715081)) (node (lf 105015642742935) (lf 119860189790260) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621479582) (lf 1144050659827318880) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440973) (lf 7674593209172499939340) (lf 3440973) (lf 3440973))) (node (node (lf 119307817394327) (lf 1080983767537811480) (lf 8781623064364780814404) (lf 119307817394327)) (node (lf 15369609413) (lf 1026940574022533174) (lf 15369609413) (lf 15369609413)) (node (lf 2040037) (lf 108862791794726) (lf 2040037) (lf 2040037)) (node (lf 819738704125280280) (lf 7674584206371291693076) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 53330676293657) (lf 128656551280668) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388872717) (lf 139654083772480) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924184) (lf 5903651732698609958920) (lf 25233924184) (lf 25233924184)) (node (lf 109960223064116) (lf 7305658333195195957270) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 548899) (lf 900819990092513334) (lf 7305793441184017317910) (lf 548899)) (node (lf 15235063971) (lf 1117015860944044060) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1080983770759037000) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 6272631650169745866760) (lf 3219847) (lf 3219847))) (node (node (lf 42333143965709) (lf 15705260171) (lf 7969930276531855818784) (lf 42333143965709)) (node (lf 4228259887) (lf 125358956118060) (lf 4228259887) (lf 4228259887)) (node (lf 1540279456911376406) (lf 1080989262411497558) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3309867) (lf 6493920523659648335884) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 83568655499288) (lf 7674728336952530599984) (lf 1220629)) (node (lf 104465551409306) (lf 131948912230452) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709957996704) (lf 90169080578056) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424613) (lf 7305766414088694906892) (lf 3424613) (lf 3424613))) (node (node (lf 14698143899) (lf 1144050654995480600) (lf 14698143899) (lf 14698143899)) (node (lf 1035941177416278150) (lf 139653681692726) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090855) (lf 5460866824533992112136) (lf 132507192090855) (lf 132507192090855)) (node (lf 9060122652) (lf 909828289731313684) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 872488965) (lf 125353386082368) (lf 7305649328194964455450) (lf 872488965)) (node (lf 15369281669) (lf 109955995041836) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395977) (lf 139653681840200) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 139653009899531) (lf 8191246171619522560036) (lf 1187975)) (node (lf 8781505959783715651750) (lf 136355146301484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564270233) (lf 139653010899040) (lf 14564270233) (lf 14564270233)) (node (lf 3424567) (lf 7453160222693544607756) (lf 3424567) (lf 3424567))) (node (node (lf 84022336846697872777953286) (lf 1026904284635594776) (lf 891820490707484740) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 1080989262411497524) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848296484) (lf 114358605185036) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539313) (lf 828744804740546580) (lf 3539313) (lf 3539313))) (node (node (lf 2080595991) (lf 5771788316) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039078920) (lf 14630436928) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9372026984762097385646) (lf 8781280757807751200776) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 17046757404) (lf 8781559987581718446100) (lf 17046757404) (lf 17046757404)))) (node (node (node (lf 11074183301) (lf 1026930675263766600) (lf 7674584212968361459744) (lf 11074183301)) (node (lf 12416508069) (lf 112155286831148) (lf 12416508069) (lf 12416508069)) (node (lf 114912724066449) (lf 139652608131148) (lf 114912724066449) (lf 114912724066449)) (node (lf 3211543) (lf 855785093397463048) (lf 3211543) (lf 3211543))) (node (node (lf 3288473613) (lf 17047568391) (lf 7305793449980110340134) (lf 3288473613)) (node (lf 20669964308) (lf 112155286831156) (lf 20669964308) (lf 20669964308)) (node (lf 12913153249393488019486) (lf 1053967672163467360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260743) (lf 7305631306099873546252) (lf 3260743) (lf 3260743))) (node (node (lf 18143619751945) (lf 8412634115505134338072) (lf 1071978769453793374) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 1035927976698970166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 91270202834976) (lf 135805726941383) (lf 135805726941383)) (node (lf 9060122635) (lf 7231844334202947633172) (lf 9060122635) (lf 9060122635))) (node (node (lf 14966841503) (lf 15703998492) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 128657893621824) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 6051207670890045292552) (lf 1859795) (lf 1859795)) (node (lf 15703834631) (lf 7305631311597431685142) (lf 15703834631) (lf 15703834631)))) (node (node (node (lf 9740205138888510980100) (lf 1117004866834595916) (lf 855785095008075808) (lf 9740205138888510980100)) (node (lf 1342097980609806346) (lf 139651399090220) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698569923) (lf 1144046260438564940) (lf 14698569923) (lf 14698569923)) (node (lf 3522845) (lf 7969876220142187741192) (lf 3522845) (lf 3522845))) (node (node (lf 14027202705) (lf 139648177504280) (lf 7969786166841337839658) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1080973869248479284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 139653682069604) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 7010528436916257636364) (lf 3211601) (lf 3211601))) (node (node (lf 101715631349909) (lf 8486511163792654336024) (lf 8191327255104513048646) (lf 101715631349909)) (node (lf 8412634141899923931268) (lf 1117012566570106934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040009) (lf 12349472816) (lf 2040009) (lf 2040009)) (node (lf 918817895927611416) (lf 7231871355800711905300) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 87046201075363972919787536) (lf 14630436892) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1495239061920055308) (lf 8265060189303468556360) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712130777) (lf 7305604282303086018568) (lf 16712130777) (lf 16712130777)) (node (lf 14630838324) (lf 828759098526138390) (lf 14630838324) (lf 14630838324))))) (node (node (node (node (lf 1335429) (lf 128655075369014) (lf 7674737329858134196246) (lf 1335429)) (node (lf 12013887651) (lf 1080989262411497500) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 1053965471529566280) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 7231862342004387381256) (lf 3318163) (lf 3318163))) (node (node (lf 81000834017446539126980612) (lf 136354072559627) (lf 7305676355290286866468) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 136354072559660) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 1080990361923141718) (lf 53332287348761) (lf 53332287348761)) (node (lf 3506477) (lf 7453151215494289850380) (lf 3506477) (lf 3506477))) (node (node (lf 29139004465157) (lf 1035911484024455192) (lf 7969885249331675054128) (lf 29139004465157)) (node (lf 11732417495893667069982) (lf 15705260084) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 111059801817096) (lf 15369789635) (lf 15369789635)) (node (lf 3359079) (lf 7674737324360576057356) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236557) (lf 112155286667292) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 119860189790272) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735783) (lf 6051162634893771505672) (lf 140203907735783) (lf 140203907735783)) (node (lf 109960223064092) (lf 7305766418486741418004) (lf 109960223064092) (lf 109960223064092)))) (node (node (node (lf 1409392645) (lf 131950455947328) (lf 891813891624452122) (lf 1409392645)) (node (lf 56628540137507) (lf 125351036878892) (lf 56628540137507) (lf 56628540137507)) (node (lf 62128917192777) (lf 119860458340428) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326221) (lf 828755799051681800) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 128658162089995) (lf 8781415882289246978086) (lf 1302667)) (node (lf 62126769446929) (lf 100059853537332) (lf 62126769446929) (lf 62126769446929)) (node (lf 1117015867454455960) (lf 1117018066544164964) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3350935) (lf 8781325796003048243212) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 139648177799192) (lf 1071964475802632260) (lf 100615582834835)) (node (lf 4765294659) (lf 1080990361923141684) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 12349243412) (lf 15369543845) (lf 15369543845)) (node (lf 3424633) (lf 7674521155976508391444) (lf 3424633) (lf 3424633))) (node (node (lf 6375596055) (lf 15703900188) (lf 6375596055) (lf 6375596055)) (node (lf 114912455598217) (lf 15704178752) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713616) (lf 6124985639985762959368) (lf 202317723713616) (lf 202317723713616)) (node (lf 4295327755) (lf 8191327227616722354196) (lf 4295327755) (lf 4295327755)))) (node (node (node (lf 1105927) (lf 1080973870792310856) (lf 7231871362397781671968) (lf 1105927)) (node (lf 1515687) (lf 125351036977196) (lf 1515687) (lf 1515687)) (node (lf 132506252353737) (lf 8855446073854818779212) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326231) (lf 936849886690279432) (lf 3326231) (lf 3326231))) (node (node (lf 5435957257) (lf 139654083993712) (lf 8781532975879558823974) (lf 5435957257)) (node (lf 34638307581975) (lf 125351036977204) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862875) (lf 8855473106447699329120) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457353) (lf 8191075021639542636556) (lf 3457353) (lf 3457353))) (node (node (lf 10330320810210796666888) (lf 1144026465739309080) (lf 7969885257028256448574) (lf 10330320810210796666888)) (node (lf 55530505150469) (lf 8265042165009354391606) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504023753) (lf 118757993938976) (lf 15504023753) (lf 15504023753)) (node (lf 123154362793995) (lf 7969714097152671875092) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 35736342749209) (lf 119860189790236) (lf 35736342749209) (lf 35736342749209)) (node (lf 129207314768067) (lf 1080989262411497536) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375)) (node (lf 136348502523948) (lf 6125057705276382412822) (lf 136348502523948) (lf 136348502523948)))) (node (node (node (lf 13490135177) (lf 125353386082390) (lf 936849888300892192) (lf 13490135177)) (node (lf 15771984035) (lf 128656551280684) (lf 15771984035) (lf 15771984035)) (node (lf 14564237461) (lf 126458467762262) (lf 14564237461) (lf 14564237461)) (node (lf 3244321) (lf 7969885227341442498568) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 918817891967926296) (lf 7305793452179133595690) (lf 1812111379)) (node (lf 16711622839) (lf 119860458258484) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315920) (lf 1117021365884354662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424599) (lf 8191120057635816423436) (lf 3424599) (lf 3424599))) (node (node (lf 119307817394313) (lf 1144037460855750680) (lf 8781623070961850581072) (lf 119307817394313)) (node (lf 47834058006599) (lf 1053965470321606710) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 13154844740) (lf 131407411765419) (lf 131407411765419)) (node (lf 1008889888475185176) (lf 7969741118750436147220) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 1008894837821472912) (lf 136347495612444) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724033677) (lf 9150503904843137646664) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204310388959) (lf 6125039683181291503624) (lf 140204310388959) (lf 140204310388959)) (node (lf 123154631229492) (lf 7969786155846221561878) (lf 123154631229492) (lf 123154631229492)))))) (node (node (node (node (node (lf 286725) (lf 131950455947316) (lf 972878684648833046) (lf 286725)) (node (lf 1335331) (lf 15705260060) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1080973869248593992) (lf 1695823) (lf 1695823)) (node (lf 140204243271870) (lf 7231844327605877866504) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 352267) (lf 123159932829703) (lf 7674728328156437577760) (lf 352267)) (node (lf 26941055082509) (lf 123151745466412) (lf 26941055082509) (lf 26941055082509)) (node (lf 14497120404) (lf 1026943867054456918) (lf 14497120404) (lf 14497120404)) (node (lf 3309861) (lf 8191291192222633558024) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 128653061357592) (lf 891813893100847152) (lf 14161191059)) (node (lf 1564827) (lf 1117004865827602484) (lf 1564827) (lf 1564827)) (node (lf 123710025179345) (lf 1117024664687673456) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440993) (lf 7969786150348663422988) (lf 3440993) (lf 3440993))) (node (node (lf 7969822190145161576584) (lf 1144039659879039000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 98530627489893313900199942) (lf 9150611981338590085174) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 15973417070) (lf 129207784521898) (lf 129207784521898)) (node (lf 1080947482513244184) (lf 7305703368091958116372) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 1204363) (lf 109960223064128) (lf 8191291199919214952470) (lf 1204363)) (node (lf 55528894275619) (lf 139653412601884) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 8855464086054305038408) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 6494001586253917896712) (lf 3514795) (lf 3514795))) (node (node (lf 112159649513604) (lf 1026943869403299936) (lf 936849888569327652) (lf 112159649513604)) (node (lf 16040468655) (lf 1117015860944044076) (lf 16040468655) (lf 16040468655)) (node (lf 53332287234073) (lf 139654083772502) (lf 53332287234073) (lf 53332287234073)) (node (lf 3375413) (lf 6051207673089068548108) (lf 3375413) (lf 3375413))) (node (node (lf 1237015) (lf 1053942378563813400) (lf 8191291214212866113584) (lf 1237015)) (node (lf 17114325175) (lf 1035951066443415604) (lf 17114325175) (lf 17114325175)) (node (lf 15772442819) (lf 84671790792716) (lf 15772442819) (lf 15772442819)) (node (lf 3285391) (lf 8191291194421656813580) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305635340) (lf 131948911886364) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852101) (lf 139651399090240) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485231) (lf 7010393326728413020168) (lf 140203773485231) (lf 140203773485231)) (node (lf 125351036682251) (lf 8191237155624174780436) (lf 125351036682251) (lf 125351036682251)))) (node (node (node (lf 4630814725) (lf 918844284206678088) (lf 8191246166121964421146) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 900819985864507436) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 101553901283135817486237712) (lf 139651667640396) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293455) (lf 7231916385199915925512) (lf 3293455) (lf 3293455))) (node (node (lf 1433759) (lf 139653278367751) (lf 891813892429758502) (lf 1433759)) (node (lf 131953275027600) (lf 1026920777309929524) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489244826) (lf 131957100593264) (lf 122060489244826) (lf 122060489244826)) (node (lf 3506497) (lf 7969687071156861091852) (lf 3506497) (lf 3506497))) (node (node (lf 1253401) (lf 8412616101106624823320) (lf 1071965575314260038) (lf 1253401)) (node (lf 14161584323) (lf 1117024657037197364) (lf 14161584323) (lf 14161584323)) (node (lf 196819964190758) (lf 12349259798) (lf 196819964190758) (lf 196819964190758)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075))) (node (node (lf 12819112095) (lf 1026920777309929500) (lf 12819112095) (lf 12819112095)) (node (lf 14564270217) (lf 125358956118080) (lf 14564270217) (lf 14564270217)) (node (lf 16175194289) (lf 7453151213295266594824) (lf 16175194289) (lf 16175194289)) (node (lf 5771722763) (lf 8191048005539336503318) (lf 5771722763) (lf 5771722763)))) (node (node (node (lf 1122439) (lf 139651399606344) (lf 828755800662294560) (lf 1122439)) (node (lf 1351817) (lf 119860189790252) (lf 1351817) (lf 1351817)) (node (lf 8855378520966094717072) (lf 1144039663368699980) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162395) (lf 7305766411889671651336) (lf 3162395) (lf 3162395))) (node (node (lf 10805715085) (lf 900803493189877784) (lf 8781559997477323096102) (lf 10805715085)) (node (lf 135802505339063) (lf 17046175796) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612319) (lf 139653682036832) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293515) (lf 7231871351402665394188) (lf 3293515) (lf 3293515))) (node (node (lf 101715094462613) (lf 139648177979416) (lf 7969930296323065118788) (lf 101715094462613)) (node (lf 13758963909) (lf 1035927976699150390) (lf 13758963909) (lf 13758963909)) (node (lf 2040039) (lf 114360215797796) (lf 2040039) (lf 2040039)) (node (lf 83565836697611) (lf 6493992585651732906004) (lf 83565836697611) (lf 83565836697611))) (node (node (lf 35736342732817) (lf 139651399090204) (lf 35736342732817) (lf 35736342732817)) (node (lf 8634058124478159274122) (lf 136355146301504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 7969669054559328321544) (lf 16577781943) (lf 16577781943)) (node (lf 100064618266676) (lf 7969732112650693017622) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 548875) (lf 17046757428) (lf 7305766419586253045782) (lf 548875)) (node (lf 11208532131) (lf 1026943867054456860) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 1026940575230492744) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371))) (node (node (lf 1400971) (lf 125358956437604) (lf 7969885240535582031904) (lf 1400971)) (node (lf 1351106279510409228) (lf 136347495612460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 139653009899606) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))) (node (node (lf 12013756563) (lf 83567179104280) (lf 999900284157935664) (lf 12013756563)) (node (lf 12819259547) (lf 125351037157428) (lf 12819259547) (lf 12819259547)) (node (lf 123709958062288) (lf 81372987424776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539297) (lf 891813890684928012) (lf 3539297) (lf 3539297))) (node (node (lf 10404098780955983101962) (lf 139653681446936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 927851487757353094) (lf 1144040761403949110) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503521126143398363182) (lf 118760544075846) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1116976279800709144) (lf 8781442893991406600212) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1597587) (lf 14630838336) (lf 828750302701420570) (lf 1597587)) (node (lf 10773348923200854310916) (lf 139654083772444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 1144040762611908680) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 7305658325498614562824) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 1117015861950873696) (lf 7674728330355460833316) (lf 647215)) (node (lf 12819226791) (lf 1080990361923141676) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 128657894621280) (lf 16711950553) (lf 16711950553)) (node (lf 3506485) (lf 828744804203675660) (lf 3506485) (lf 3506485))) (node (node (lf 47832447000599) (lf 83568655597592) (lf 891817192172601406) (lf 47832447000599)) (node (lf 140200551833759) (lf 139653009899572) (lf 140200551833759) (lf 140200551833759)) (node (lf 23891583044) (lf 12349177868) (lf 23891583044) (lf 23891583044)) (node (lf 3441009) (lf 6051207677487115059220) (lf 3441009) (lf 3441009))) (node (node (lf 2214846487) (lf 4295393308) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 1080976068271767616) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 9372026984762366017710) (lf 7674476113383164837896) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 131948911755275) (lf 7969885233938512265236) (lf 131948911755275) (lf 131948911755275)))) (node (node (node (lf 10000375941) (lf 119860189790219) (lf 828752502127362080) (lf 10000375941)) (node (lf 12282355879) (lf 128655074705452) (lf 12282355879) (lf 12282355879)) (node (lf 123709085573321) (lf 128657491853388) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227925) (lf 7969786148149640167432) (lf 3227925) (lf 3227925))) (node (node (lf 1187857) (lf 139653412872294) (lf 7969849215037097885734) (lf 1187857)) (node (lf 1466531) (lf 1116992771199516724) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 139654084640880) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 6493974566855176880140) (lf 3178821) (lf 3178821))) (node (node (lf 18143619768329) (lf 1144024266716020760) (lf 1071971072872398928) (lf 18143619768329)) (node (lf 15235342531) (lf 918834384642506806) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 12349292570) (lf 16577847527) (lf 16577847527)) (node (lf 83571943604235) (lf 6125039689778361270292) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 14966579355) (lf 14630256668) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 136354072559680) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651)) (node (lf 123151745122315) (lf 828750302432985110) (lf 123151745122315) (lf 123151745122315)))) (node (node (node (lf 1122313) (lf 1008918475777507404) (lf 7674638256163890004000) (lf 1122313)) (node (lf 828759099600830600) (lf 128656282812460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1794259) (lf 1117021364139524172) (lf 1794259) (lf 1794259)) (node (lf 3440925) (lf 8781505937789120135176) (lf 3440925) (lf 3440925))) (node (node (lf 14026940553) (lf 128653061226520) (lf 8781623047872106397734) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 1008916274136809524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9371954918371161129118) (lf 8855473108646722584676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457357) (lf 7969741114352389636108) (lf 3457357) (lf 3457357))) (node (node (lf 119307280507017) (lf 1117012564556840984) (lf 7969903275824812474438) (lf 119307280507017)) (node (lf 13758931077) (lf 1035947773277290550) (lf 13758931077) (lf 13758931077)) (node (lf 1876169) (lf 118758396592166) (lf 1876169) (lf 1876169)) (node (lf 83571943931928) (lf 6272640663966070390804) (lf 83571943931928) (lf 83571943931928))) (node (node (lf 53330676293649) (lf 1080976068271767580) (lf 53330676293649) (lf 53330676293649)) (node (lf 1495239061920104516) (lf 139654620708928) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3080313) (lf 6125012661583527231496) (lf 3080313) (lf 3080313)) (node (lf 112159246352436) (lf 7969741119849947774998) (lf 112159246352436) (lf 112159246352436))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618528822) (lf 7674728322658879438870) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 139653009899548) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 1117012567778066504) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 6493992579054663139336) (lf 3227907) (lf 3227907))) (node (node (lf 42334217805837) (lf 131956026171504) (lf 7305658340891777351716) (lf 42334217805837)) (node (lf 7449485359) (lf 126458467762220) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 1117018059967332438) (lf 1777753) (lf 1777753)) (node (lf 3391789) (lf 828743704692031500) (lf 3391789) (lf 3391789))) (node (node (lf 29139004465171) (lf 119856968400920) (lf 7969876242132420296752) (lf 29139004465171)) (node (lf 1564735) (lf 17046356020) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 96766150443016) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457381) (lf 7674701295563557027852) (lf 3457381) (lf 3457381))) (node (node (lf 14698111123) (lf 3490021404) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 1144046258962169910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 5534653800828964536328) (lf 140203907735787) (lf 140203907735787)) (node (lf 3489890315) (lf 936849887495585812) (lf 3489890315) (lf 3489890315)))) (node (node (node (lf 1409359877) (lf 125351036977163) (lf 7969741122048971030554) (lf 1409359877)) (node (lf 125355399856260) (lf 112155286732844) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195149) (lf 8191102041038283653128) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 139653010251872) (lf 7969930278730879074340) (lf 1302673)) (node (lf 1450033) (lf 17047568428) (lf 1450033) (lf 1450033)) (node (lf 16711884953) (lf 1035953273251348580) (lf 16711884953) (lf 16711884953)) (node (lf 3522871) (lf 7674521151578461880332) (lf 3522871) (lf 3522871))) (node (node (lf 84023517438318590189256710) (lf 128653061521432) (lf 936856486981271620) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 1117018059967332404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789637) (lf 118756651761676) (lf 15369789637) (lf 15369789637)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 14630158364) (lf 4228112411) (lf 4228112411)) (node (lf 119310502125765) (lf 123151745466432) (lf 119310502125765) (lf 119310502125765)) (node (lf 9372022478413690945710) (lf 5534689829625983565832) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 9060122668) (lf 7969930269934786052116) (lf 9060122668) (lf 9060122668)))) (node (node (node (lf 13221666949) (lf 1035937874518523976) (lf 7969732118148251156512) (lf 13221666949)) (node (lf 1368229) (lf 5771886636) (lf 1368229) (lf 1368229)) (node (lf 132506252353741) (lf 8412724216084984234060) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227927) (lf 882806691161735176) (lf 3227927) (lf 3227927))) (node (node (lf 5435957261) (lf 17047568395) (lf 7674728331454972461094) (lf 5435957261)) (node (lf 169328347742228) (lf 5771886644) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576312652513787934) (lf 8855464099248444571744) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3293511) (lf 7453205258689818394636) (lf 3293511) (lf 3293511))) (node (node (lf 48930482233365) (lf 1053954473191899160) (lf 7305793463174249873470) (lf 48930482233365)) (node (lf 1613893) (lf 128655074787382) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 12349341728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100064618266635) (lf 7305631310497920057364) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 8191210140627843104918) (lf 136347495432220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206375243971) (lf 1117015860944044096) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763)) (node (lf 15703834635) (lf 7674566193072293806102) (lf 15703834635) (lf 15703834635)))) (node (node (node (lf 10268778629) (lf 1117004865827602443) (lf 882806692772347936) (lf 10268778629)) (node (lf 11745452195) (lf 119860458258476) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 1144050658485141580) (lf 14698569875) (lf 14698569875)) (node (lf 3490079) (lf 8191237149027105013768) (lf 3490079) (lf 3490079))) (node (node (lf 7674638256168252833928) (lf 83566373732376) (lf 891813892698193962) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 9150666049822886068324) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 7305676342096147333132) (lf 3342673) (lf 3342673))) (node (node (lf 119307817394325) (lf 1053965468308340760) (lf 8781623065464292442182) (lf 119307817394325)) (node (lf 1630279) (lf 139652607950902) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 108863462883376) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 83571944112152) (lf 7305658332095684329492) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 123705863954585) (lf 123151745466396) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 8412634141893413404744) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130745) (lf 7674539163777948139528) (lf 16712130745) (lf 16712130745)) (node (lf 14630158347) (lf 7231916392896497319958) (lf 14630158347) (lf 14630158347))))) (node (node (node (node (lf 1597573) (lf 128655075401782) (lf 7969885235038023893014) (lf 1597573)) (node (lf 15235113123) (lf 1117018059967332380) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 8855446071655795523656) (lf 14966989007) (lf 14966989007)) (node (lf 3326211) (lf 7305649318299359805448) (lf 3326211) (lf 3326211))) (node (node (lf 112709673787525) (lf 136354072715384) (lf 7305703376888051138596) (lf 112709673787525)) (node (lf 7449468967) (lf 17047437356) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 139653412601942) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522861) (lf 7674512144379207122956) (lf 3522861) (lf 3522861))) (node (node (lf 10182728842672787832836) (lf 128653061423128) (lf 8191246178216592326704) (lf 10182728842672787832836)) (node (lf 1432179870104141854) (lf 131956025983028) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15369789603) (lf 114358336749576) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 7969885229540465754124) (lf 3457383) (lf 3457383))) (node (node (lf 15944730714125) (lf 14630092828) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1008916274136809536) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735759) (lf 6124949611188743929864) (lf 140203907735759) (lf 140203907735759)) (node (lf 112159246352412) (lf 7674701299961603538964) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 2483134469) (lf 136348502523968) (lf 909828290133966874) (lf 2483134469)) (node (lf 56628540203047) (lf 15703900204) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 1008918473160179788) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162383) (lf 7305676339897124077576) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 1080989263955099748) (lf 7231916401692590342182) (lf 1695883)) (node (lf 11216124826914795126800) (lf 900819985864507444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066955) (lf 139653279334500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 6272586616372495335436) (lf 3375425) (lf 3375425))) (node (node (lf 711652314142883974) (lf 7527172385566955733016) (lf 909835988728627270) (lf 711652314142883974)) (node (lf 5033746499) (lf 139653412601908) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 108861583835156) (lf 125909249589412) (lf 125909249589412)) (node (lf 3449251) (lf 7969669061156398088212) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 131948911951900) (lf 6375858207) (lf 6375858207)) (node (lf 14564270277) (lf 131948912230464) (lf 14564270277) (lf 14564270277)) (node (lf 202317723713584) (lf 6493920521460625080328) (lf 202317723713584) (lf 202317723713584)) (node (lf 109955994976263) (lf 5903651740395191353366) (lf 109955994976263) (lf 109955994976263)))) (node (node (node (lf 73735) (lf 1117002666804314119) (lf 7305658338692754096160) (lf 73735)) (node (lf 1368201) (lf 15703998508) (lf 1368201) (lf 1368201)) (node (lf 123709085524113) (lf 9150593979034708475980) (lf 123709085524113) (lf 123709085524113)) (node (lf 3408153) (lf 972878683709308936) (lf 3408153) (lf 3408153))) (node (node (lf 3288604689) (lf 139654620831864) (lf 7674737338654227218470) (lf 3288604689)) (node (lf 170428463505446) (lf 126450682822708) (lf 170428463505446) (lf 170428463505446)) (node (lf 123710025195679) (lf 9150621011627589025888) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490121) (lf 7674584201973245181964) (lf 3490121) (lf 3490121))) (node (node (lf 10330573015638421454868) (lf 1008889885857857560) (lf 7969930293024530235454) (lf 10330573015638421454868)) (node (lf 11953832472922519257092) (lf 1053952276181876790) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (node (lf 131950455947275) (lf 8191075026037589147668) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 53328528793625) (lf 1008916274136809500) (lf 53328528793625) (lf 53328528793625)) (node (lf 8043708269824413548682) (lf 1117018059967332416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791)) (node (lf 136347495268363) (lf 6272631657866327261206) (lf 136347495268363) (lf 136347495268363)))) (node (node (node (lf 7379382255801213173892) (lf 126452897726550) (lf 972878685319921696) (lf 7379382255801213173892)) (node (lf 1053937981793255562) (lf 1080976068271767596) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14497235140) (lf 15705260118) (lf 14497235140) (lf 14497235140)) (node (lf 3277089) (lf 8191246156226359771144) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 83568655433752) (lf 7969876238833885413418) (lf 1812127763)) (node (lf 136901614297241) (lf 1008918473160097844) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457315872) (lf 139653682085990) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162463) (lf 828759097855049740) (lf 3162463) (lf 3162463))) (node (node (lf 119309428072601) (lf 8486529178191163850776) (lf 119309428072601) (lf 119309428072601)) (node (lf 56630151028807) (lf 1144037462869016630) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 13289062470) (lf 129207851638955) (lf 129207851638955)) (node (lf 1008889885857349643) (lf 8781397857995132813332) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 123156108132504) (lf 17046355996) (lf 123156108132504) (lf 123156108132504)) (node (lf 114362968260804) (lf 1144026468960534600) (lf 114362968260804) (lf 114362968260804)) (node (lf 140204310388927) (lf 6272613635771236352008) (lf 140204310388927) (lf 140204310388927)) (node (lf 125353386082356) (lf 855785094336987158) (lf 125353386082356) (lf 125353386082356)))))) (node (node (node (node (node (lf 548869) (lf 131948911951883) (lf 999900282413105174) (lf 548869)) (node (lf 2617548835) (lf 131956025983004) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 1117002666804428872) (lf 5436465223) (lf 5436465223)) (node (lf 140204243140798) (lf 7305631303900850290696) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 614411) (lf 123159933182048) (lf 7969876233336327274528) (lf 614411)) (node (lf 1351106279510458404) (lf 125351037157420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 128657893621846) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 8781587002582412951560) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 1080947480969183256) (lf 909828291610361904) (lf 10403111059)) (node (lf 1466539) (lf 139651667558452) (lf 1466539) (lf 1466539)) (node (lf 123710025179297) (lf 139654084771952) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473761) (lf 8191147079233580695564) (lf 3473761) (lf 3473761))) (node (node (lf 7969822190145161560200) (lf 8855473066865280729112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 98531217785703672605851654) (lf 1144039661892304950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 108864805060676) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1080947480969019403) (lf 7453277320681902964756) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 1335435) (lf 112159246352448) (lf 8191327228716233981974) (lf 1335435)) (node (lf 55528894341157) (lf 136355146301468) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 9150611991234194735176) (lf 14966972615) (lf 14966972615)) (node (lf 3547567) (lf 828753600028393480) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 1035951068658057312) (lf 972878685588357156) (lf 647185)) (node (lf 11745452199) (lf 128658162090028) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 139654620708950) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391797) (lf 6124994649384040972300) (lf 3391797) (lf 3391797))) (node (node (lf 30238247673875) (lf 1144014371111223320) (lf 8191327243009885143088) (lf 30238247673875)) (node (lf 17114325167) (lf 128657893621812) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 87970325725196) (lf 15772442787) (lf 15772442787)) (node (lf 3309935) (lf 8781587004781436207116) (lf 3309935) (lf 3309935))) (node (node (lf 1279038238836817932) (lf 136347495268380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 112155958018112) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452495) (lf 7231754255613330292744) (lf 140203773452495) (lf 140203773452495)) (node (lf 126452897726492) (lf 8781532965983954173972) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 9463472261) (lf 109960223178824) (lf 6125057710773940551712) (lf 9463472261)) (node (lf 11745419427) (lf 119858981683244) (lf 11745419427) (lf 11745419427)) (node (lf 101553901350691461298487312) (lf 1008926176989413452) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326223) (lf 7305703361494888349704) (lf 3326223) (lf 3326223))) (node (node (lf 1695903) (lf 139653278367755) (lf 936849888703545382) (lf 1695903)) (node (lf 1499315) (lf 1035927976698888244) (lf 1499315) (lf 1499315)) (node (lf 122060489179290) (lf 136355147104376) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522881) (lf 6051252709085342334988) (lf 3522881) (lf 3522881))) (node (node (lf 18143619768341) (lf 1053952274168610840) (lf 972888582535184458) (lf 18143619768341)) (node (lf 15235326147) (lf 139654083772468) (lf 15235326147) (lf 15235326147)) (node (lf 196819494158374) (lf 107762206408726) (lf 196819494158374) (lf 196819494158374)) (node (lf 3219847) (lf 7305604288900155785236) (lf 3219847) (lf 3219847))) (node (node (lf 14966595743) (lf 128655074705436) (lf 14966595743) (lf 14966595743)) (node (lf 7969930299079227113608) (lf 126458467762240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507191877809) (lf 7674512142180183867400) (lf 132507191877809) (lf 132507191877809)) (node (lf 14630092807) (lf 6051252714582900473878) (lf 14630092807) (lf 14630092807)))) (node (node (node (lf 1237127) (lf 139651399090187) (lf 828759099197227040) (lf 1237127)) (node (lf 1515697) (lf 1008916274136809516) (lf 1515697) (lf 1515697)) (node (lf 8855446076609906966672) (lf 8855473095452583051340) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195163) (lf 7674701293364533772296) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 119856968204312) (lf 7969930279830390702118) (lf 11879456909)) (node (lf 135802102669463) (lf 918844280247222324) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621479630) (lf 9150666047623862812768) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3342667) (lf 7305658327697637818380) (lf 3342667) (lf 3342667))) (node (node (lf 119307280507029) (lf 1026940572009267224) (lf 8191291225207982391364) (lf 119307280507029)) (node (lf 125907840344261) (lf 128655074967606) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892553) (lf 118758262374436) (lf 1892553) (lf 1892553)) (node (lf 83571943833624) (lf 7231862348601457147924) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 53330676293661) (lf 119860458258460) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 17047568448) (lf 1679437) (lf 1679437)) (node (lf 1144050661371723958) (lf 8191029983444245594120) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 9060220980) (lf 828753600967917590) (lf 9060220980) (lf 9060220980))))) (node (node (node (node (lf 286739) (lf 17046077451) (lf 7969849206241004863510) (lf 286739)) (node (lf 11476967587) (lf 1035951066443415580) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 1035947774485250120) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 8191075019440519381000) (lf 3187075) (lf 3187075))) (node (node (lf 1663115) (lf 126458468032614) (lf 8191246169420499304480) (lf 1663115)) (node (lf 3288719403) (lf 17046356012) (lf 3288719403) (lf 3288719403)) (node (lf 1540282755513507910) (lf 1035953265466703958) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3162411) (lf 5903624713299868942348) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 900803493190074392) (lf 7305766433879904206896) (lf 14161240211)) (node (lf 12819194011) (lf 126450683002932) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976446263456) (lf 82472499068936) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375461) (lf 936849886958714892) (lf 3375461) (lf 3375461))) (node (node (lf 1270031589404983306) (lf 9150666008041444212760) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8486430125394151096454) (lf 1080992565644099638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143398363182) (lf 130855172161606) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 139648178380824) (lf 882806691967041556) (lf 139648178380824) (lf 139648178380824)))) (node (node (node (lf 1597603) (lf 14630871104) (lf 7010483408616565243930) (lf 1597603)) (node (lf 10773348927598900822020) (lf 139654620708892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53331750412361) (lf 1080992566852059208) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260681) (lf 7453232278088559411208) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1117015860944044043) (lf 7674737337554715590692) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1117019159478976556) (lf 16040452263) (lf 16040452263)) (node (lf 15101272217) (lf 1080987070501879904) (lf 15101272217) (lf 15101272217)) (node (lf 3522869) (lf 7231799293808627335180) (lf 3522869) (lf 3522869))) (node (node (lf 47832446984211) (lf 119856968499224) (lf 909831590682116158) (lf 47832446984211)) (node (lf 1144019320927797406) (lf 1035953265466703924) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 23891583012) (lf 104463000387596) (lf 23891583012) (lf 23891583012)) (node (lf 3457393) (lf 6124994653782087483412) (lf 3457393) (lf 3457393))) (node (node (lf 4228128799) (lf 109955995041820) (lf 4228128799) (lf 4228128799)) (node (lf 12101424440460528091144) (lf 1117004865827602496) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8855513644349823500462) (lf 7969624018563054534664) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 136348502523932) (lf 8191246162823429537812) (lf 136348502523932) (lf 136348502523932)))) (node (node (node (lf 11074117765) (lf 119860190339144) (lf 7010501426313609642016) (lf 11074117765)) (node (lf 15503646887) (lf 1116992771199516716) (lf 15503646887) (lf 15503646887)) (node (lf 123709085556937) (lf 1080983771027472460) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277077) (lf 8191147077034557440008) (lf 3277077) (lf 3277077))) (node (node (lf 1140957193) (lf 131957099724811) (lf 8191210143922015158310) (lf 1140957193)) (node (lf 1466515) (lf 139650190983220) (lf 1466515) (lf 1466515)) (node (lf 53332690001999) (lf 139654621511800) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162439) (lf 828750301761896460) (lf 3162439) (lf 3162439))) (node (node (lf 48930482233367) (lf 981896879153971224) (lf 999917876880851032) (lf 48930482233367)) (node (lf 14161633475) (lf 119858981765174) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 108861986488346) (lf 16040911047) (lf 16040911047)) (node (lf 9059926027) (lf 6493974571253223391252) (lf 9059926027) (lf 9059926027))) (node (node (lf 12819095703) (lf 125351036977180) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 17047437376) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635)) (node (lf 125353386082348) (lf 7010483406417541988374) (lf 125353386082348) (lf 125353386082348)))) (node (node (node (lf 9739988966106397196292) (lf 1035940073541779532) (lf 7969786161343779700768) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1080973869248479276) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 139653681872972) (lf 1728707) (lf 1728707)) (node (lf 3473693) (lf 7305793433487435923464) (lf 3473693) (lf 3473693))) (node (node (lf 11879587985) (lf 1080947480969052184) (lf 828759099868315690) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1026930672914726964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621381278) (lf 1080992568731107428) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490125) (lf 6494019602851450667020) (lf 3490125) (lf 3490125))) (node (node (lf 119309428007063) (lf 139652607705112) (lf 7969930297422576746566) (lf 119309428007063)) (node (lf 125907840311429) (lf 128657491673142) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 12349423658) (lf 2040049) (lf 2040049)) (node (lf 83567178874891) (lf 6494001592850987663380) (lf 83567178874891) (lf 83567178874891))) (node (node (lf 87045020344130017658339344) (lf 1117004865827602460) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1495239061920104460) (lf 918844280918343752) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 25233924184) (lf 6493947543058389352456) (lf 25233924184) (lf 25233924184)) (node (lf 9060401204) (lf 6494019608349008805910) (lf 9060401204) (lf 9060401204))))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 7969876227838769135638) (lf 1106053)) (node (lf 12013854883) (lf 1035953265466703900) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 139652608098376) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 828752500516749320) (lf 3260675) (lf 3260675))) (node (node (lf 80999653353768227677749252) (lf 131956026204272) (lf 7969741127546529169444) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 15705260076) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 139653278367830) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440941) (lf 7231790286609372577804) (lf 3440941) (lf 3440941))) (node (node (lf 15944596496389) (lf 1008889885857579032) (lf 8191237171017337569328) (lf 15944596496389)) (node (lf 35738356211759) (lf 123159932829748) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 12349145096) (lf 15504023779) (lf 15504023779)) (node (lf 3506533) (lf 7305793435686459179020) (lf 3506533) (lf 3506533))) (node (node (lf 981871590588432522) (lf 4295327772) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 918844280247222336) (lf 1646665) (lf 1646665)) (node (lf 132507192090831) (lf 5682227753418909384712) (lf 132507192090831) (lf 132507192090831)) (node (lf 100064618266652) (lf 972878684514615316) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 2483101701) (lf 125353654517824) (lf 7305703371390492999706) (lf 2483101701)) (node (lf 1368103) (lf 14630158380) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1144046260170129480) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244301) (lf 8781397851398063046664) (lf 3244301) (lf 3244301))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 8191291207615796346916) (lf 1433745)) (node (lf 62126769446959) (lf 1117024657037197356) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622395033) (lf 128658163056740) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244351) (lf 7969669056758351577100) (lf 3244351) (lf 3244351))) (node (node (lf 84023517546408279848181766) (lf 1080947480969347096) (lf 972885284000301124) (lf 84023517546408279848181766)) (node (lf 175926222913568) (lf 139653278367796) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789605) (lf 130851279847436) (lf 15369789605) (lf 15369789605)) (node (lf 3375481) (lf 7305586274501646270484) (lf 3375481) (lf 3375481))) (node (node (lf 6375596059) (lf 123151745187868) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 125351037157440) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 5903624711100845686792) (lf 1974385) (lf 1974385)) (node (lf 3490021387) (lf 8191291198819703324692) (lf 3490021387) (lf 3490021387)))) (node (node (node (lf 13221798021) (lf 128656283328584) (lf 6494001599448057430048) (lf 13221798021)) (node (lf 12416589991) (lf 14630256684) (lf 12416589991) (lf 12416589991)) (node (lf 123709085556881) (lf 8486511192379956658252) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 891813890416492552) (lf 3277079) (lf 3277079))) (node (node (lf 2214731785) (lf 1117024658043895920) (lf 7969876236634862157862) (lf 2214731785)) (node (lf 169328347742228) (lf 14630256692) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913153249393488019486) (lf 9150612004428334268512) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342663) (lf 7674566187574735667212) (lf 3342663) (lf 3342663))) (node (node (lf 48929945329673) (lf 8855355973274968883224) (lf 7969876249829001691198) (lf 48929945329673)) (node (lf 55530505150531) (lf 139650191065142) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175128805) (lf 108862389141536) (lf 16175128805) (lf 16175128805)) (node (lf 109960223064075) (lf 7453205263087864905748) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 1318945) (lf 17046175772) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 139653009899584) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 6272568599774962565128) (lf 1728691) (lf 1728691)) (node (lf 131948911886347) (lf 7969714098252183502870) (lf 131948911886347) (lf 131948911886347)))) (node (node (node (lf 10268844169) (lf 14630838358) (lf 891813892027105312) (lf 10268844169)) (node (lf 129204361715875) (lf 1008918473160097836) (lf 129204361715875) (lf 129204361715875)) (node (lf 14564352197) (lf 123159932829782) (lf 14564352197) (lf 14564352197)) (node (lf 3178785) (lf 8781532959386884407304) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 83567179038744) (lf 936849888971980842) (lf 1204243)) (node (lf 9076653868811560468630) (lf 139651399090228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 1144046262049177700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 7453250294686092181516) (lf 3359063) (lf 3359063))) (node (node (lf 119307280490633) (lf 8855446045267516456984) (lf 8191327257303536304202) (lf 119307280490633)) (node (lf 47833655337027) (lf 8412724203990356328502) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 114361021104176) (lf 131407411962059) (lf 131407411962059)) (node (lf 119856969080856) (lf 7453232284685629177876) (lf 119856969080856) (lf 119856969080856))) (node (node (lf 123705863905425) (lf 125351037157404) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082829) (lf 1053954476413124680) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711884985) (lf 7969687068957837836296) (lf 16711884985) (lf 16711884985)) (node (lf 14630871092) (lf 7305703369191469744150) (lf 14630871092) (lf 14630871092))))) (node (node (node (node (lf 1204359) (lf 1080963975187660854) (lf 8191246163922941165590) (lf 1204359)) (node (lf 8338730055520019054755) (lf 139653278367772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 7674584199774221926408) (lf 3350935) (lf 3350935))) (node (node (lf 79174300680324) (lf 17047437447) (lf 7674638258362913259556) (lf 79174300680324)) (node (lf 7449600047) (lf 1026943867054456876) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 136355146301526) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178801) (lf 8191020978444014092300) (lf 3178801) (lf 3178801))) (node (node (lf 10268876947) (lf 1080947480969248792) (lf 7674755358550294872112) (lf 10268876947)) (node (lf 1432179319744348190) (lf 136354072559668) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15772475619) (lf 118756383326216) (lf 15772475619) (lf 15772475619)) (node (lf 3162479) (lf 8191246158425383026700) (lf 3162479) (lf 3162479))) (node (node (lf 18143888187405) (lf 123151745122332) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852103) (lf 1026930672914726976) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735727) (lf 6272523563778688778248) (lf 140203907735727) (lf 140203907735727)) (node (lf 9060401180) (lf 7969849205141493235732) (lf 9060401180) (lf 9060401180)))) (node (node (node (lf 4630618117) (lf 136347495432203) (lf 7969876230037792391194) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 131948911951916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62127843385361) (lf 1026932871938097228) (lf 62127843385361) (lf 62127843385361)) (node (lf 3211535) (lf 8781415865796572561416) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 1080989262411497483) (lf 7305703377987562766374) (lf 1302663)) (node (lf 11216124835161333678096) (lf 100061329932340) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245066907) (lf 1080990369036763238) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408193) (lf 828747003226963980) (lf 3408193) (lf 3408193))) (node (node (lf 819738705199775878) (lf 900803494129762328) (lf 936857586492899398) (lf 819738705199775878)) (node (lf 1450199766641705027) (lf 131957099724852) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 1892455) (lf 114359142055956) (lf 1892455) (lf 1892455)) (node (lf 3473785) (lf 8191029990041315360788) (lf 3473785) (lf 3473785))) (node (node (lf 86441664369572614550798358) (lf 136347495333916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14564335817) (lf 136347495612480) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792661942320) (lf 828743704423596040) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 109960223064108) (lf 7010456384819777716246) (lf 109960223064108) (lf 109960223064108)))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 7674593220167616217120) (lf 188423)) (node (lf 12416589989) (lf 131948912050220) (lf 12416589989) (lf 12416589989)) (node (lf 132506252353681) (lf 1053967670821290060) (lf 132506252353681) (lf 132506252353681)) (node (lf 3424537) (lf 999900281473581064) (lf 3424537) (lf 3424537))) (node (node (lf 5436088337) (lf 139654620708875) (lf 7969885243834116915238) (lf 5436088337)) (node (lf 170428463505430) (lf 15703998516) (lf 170428463505430) (lf 170428463505430)) (node (lf 140202833862863) (lf 1144040764222521440) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162443) (lf 7969732107153134878732) (lf 3162443) (lf 3162443))) (node (node (lf 10330573015638421454856) (lf 1026904284635775000) (lf 7674737355146901635140) (lf 10330573015638421454856)) (node (lf 13490495683) (lf 8412634131997808754742) (lf 13490495683) (lf 13490495683)) (node (lf 16712081639) (lf 12349374500) (lf 16712081639) (lf 16712081639)) (node (lf 17046757387) (lf 8781370836397368541204) (lf 17046757387) (lf 17046757387))) (node (node (lf 53330676293663) (lf 1026930672914726940) (lf 53330676293663) (lf 53330676293663)) (node (lf 8634004080183119200394) (lf 139653278367808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130743) (lf 7305586267904576503816) (lf 16712130743) (lf 16712130743)) (node (lf 136348770959404) (lf 6493992586751244533782) (lf 136348770959404) (lf 136348770959404)))) (node (node (node (lf 1138699) (lf 131950455947350) (lf 999900283084193824) (lf 1138699)) (node (lf 26941055131685) (lf 1117004865827602476) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497235092) (lf 131956025983062) (lf 14497235092) (lf 14497235092)) (node (lf 3178789) (lf 7674755336560062316552) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 119856968335384) (lf 7674737340853250474026) (lf 10134659219)) (node (lf 16711622809) (lf 1026932871938015284) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457250336) (lf 9150666050922397696102) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))) (node (node (lf 6789122479188201341064) (lf 1053967667331629080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687899719) (lf 8486529194683838267446) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139978) (lf 13960151120) (lf 130857656139978) (lf 130857656139978)) (node (lf 1026904286984699928) (lf 6494019607249497178132) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 123156108132496) (lf 123159932829724) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968260748) (lf 119860189904968) (lf 114362968260748) (lf 114362968260748)) (node (lf 140204310257855) (lf 6493974564656153624584) (lf 140204310257855) (lf 140204310257855)) (node (lf 125351036878859) (lf 882806692101259286) (lf 125351036878859) (lf 125351036878859)))))) (node (node (node (node (node (lf 155659) (lf 131950724382772) (lf 1071957876451164182) (lf 155659)) (node (lf 2885984291) (lf 136354072559644) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 139651399204936) (lf 6376005711) (lf 6376005711)) (node (lf 140203706269886) (lf 7453205256490795139080) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1155211) (lf 125358956118023) (lf 8191237162221244547104) (lf 1155211)) (node (lf 1351106279510458380) (lf 126450683002924) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 1080987063388209238) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 8191327221019652587528) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 1116976278525018136) (lf 936849889374634032) (lf 12013723795)) (node (lf 1400987) (lf 14630436916) (lf 1400987) (lf 1400987)) (node (lf 123710025113761) (lf 139654621642872) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490145) (lf 855785093665898508) (lf 3490145) (lf 3490145))) (node (node (lf 1269787) (lf 1144040759390683160) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 1053968768856539190) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999)) (node (lf 1116976279532273688) (lf 7674638249566820237332) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1597579) (lf 9060401216) (lf 8781623039076013375510) (lf 1597579)) (node (lf 55528894275589) (lf 17047568412) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714439) (lf 1144039663100264520) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 7010510420318724866056) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 1080987064931844192) (lf 7305766427282834440228) (lf 385055)) (node (lf 12819226795) (lf 1117018059967332396) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 1026943874973335648) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424565) (lf 6272568601973985820684) (lf 3424565) (lf 3424565))) (node (node (lf 47830433718291) (lf 900803493190172696) (lf 8781623053369664536624) (lf 47830433718291)) (node (lf 17114325151) (lf 1080987063388209204) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 90169349013516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342703) (lf 8191327223218675843084) (lf 3342703) (lf 3342703))) (node (node (lf 1279039888305586188) (lf 17046011932) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933166948361) (lf 1026932871938015296) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773452463) (lf 7305541231908302716936) (lf 140203773452463) (lf 140203773452463)) (node (lf 15704580124) (lf 7453376399873705295892) (lf 15704580124) (lf 15704580124)))) (node (node (node (lf 10000343173) (lf 119860189790215) (lf 6272631663363885400096) (lf 10000343173)) (node (lf 12282290339) (lf 1008906378532012076) (lf 12282290339) (lf 12282290339)) (node (lf 123709085573325) (lf 1026940575498928204) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178773) (lf 7453277314084833198088) (lf 3178773) (lf 3178773))) (node (node (lf 1695919) (lf 1080990363466727526) (lf 972878685722574886) (lf 1695919)) (node (lf 12282388643) (lf 128655074705460) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 17047568602) (lf 120410617757850) (lf 120410617757850)) (node (lf 3547567) (lf 6125039685380314759180) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 8855337958876459368472) (lf 972891881070067792) (lf 13745439023113)) (node (lf 13624729795) (lf 139654620708916) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 114359276273686) (lf 16040911075) (lf 16040911075)) (node (lf 3416479) (lf 8191048004439824875540) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 109955995140124) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 15705260096) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 7969660047360073564168) (lf 16174948529) (lf 16174948529)) (node (lf 14630092811) (lf 6125039690877872898070) (lf 14630092811) (lf 14630092811)))) (node (node (node (lf 1368199) (lf 139651399639112) (lf 7231916398394055458848) (lf 1368199)) (node (lf 1450121) (lf 1026930672914726956) (lf 1450121) (lf 1450121)) (node (lf 8855446076609906933904) (lf 9150621000632472748108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3277083) (lf 7969849198544423469064) (lf 3277083) (lf 3277083))) (node (node (lf 14026940557) (lf 1026904284635299864) (lf 8191291208715307974694) (lf 14026940557)) (node (lf 105015642841255) (lf 109956934729780) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 1144046261780742240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391821) (lf 7453232280287582666764) (lf 3391821) (lf 3391821))) (node (node (lf 88520954929289) (lf 128657491427352) (lf 8191327254005001420868) (lf 88520954929289)) (node (lf 15369576645) (lf 1008926175513018422) (lf 15369576645) (lf 15369576645)) (node (lf 1974501) (lf 12349390886) (lf 1974501) (lf 1974501)) (node (lf 83572212269080) (lf 7305649324896429572116) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 53328528744465) (lf 1026932871938015260) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535388921869) (lf 1117024657037197376) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 8781325793804024987656) (lf 2039929) (lf 2039929)) (node (lf 4295393291) (lf 7231871356900223533078) (lf 4295393291) (lf 4295393291))))) (node (node (node (node (lf 548883) (lf 100064618348598) (lf 8191210135125922136086) (lf 548883)) (node (lf 12013838499) (lf 128657893621788) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 128657491820616) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 8781370829800298774536) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 15705260043) (lf 7674755349754201849888) (lf 1155085)) (node (lf 3288719399) (lf 123159932829740) (lf 3288719399) (lf 3288719399)) (node (lf 1540282755513507862) (lf 128658162090070) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 918817891967991832) (lf 7305793455477668479024) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 15704178740) (lf 12013887643) (lf 12013887643)) (node (lf 123709958062240) (lf 87970057289736) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391845) (lf 972878683977744396) (lf 3391845) (lf 3391845))) (node (node (lf 10671579283) (lf 1144046256948903960) (lf 10671579283) (lf 10671579283)) (node (lf 1035937878814244998) (lf 1117021362663129142) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1648378493358686254) (lf 118761215164496) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 2953019403) (lf 891813891221798932) (lf 2953019403) (lf 2953019403)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794048) (lf 7305631313796454940698) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 100059182432300) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192783) (lf 1117021363871088712) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293449) (lf 7674593206973476683784) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 139653010219104) (lf 7969885242734605287460) (lf 1187979)) (node (lf 16040583343) (lf 139653412601900) (lf 16040583343) (lf 16040583343)) (node (lf 16711885001) (lf 1117015867520909408) (lf 16711885001) (lf 16711885001)) (node (lf 3359031) (lf 7305586270103599759372) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 1008889885857677336) (lf 972881985465417790) (lf 47832447049751)) (node (lf 35738356162593) (lf 128658162090036) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 108861046964236) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 6493929535256949604372) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 112155286732828) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039095304) (lf 139651667558464) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9372026984762365821102) (lf 8190984947447971807240) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 136347495137291) (lf 8781541973183208931348) (lf 136347495137291) (lf 136347495137291)))) (node (node (node (lf 13221601413) (lf 1008916276754251848) (lf 7231862355198526914592) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 109955995140140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178579145) (lf 1117012568046501964) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162391) (lf 8781442887394336833544) (lf 3162391) (lf 3162391))) (node (node (lf 2214731789) (lf 136355146301451) (lf 8781505954281794551846) (lf 2214731789)) (node (lf 20669964324) (lf 109955995140148) (lf 20669964324) (lf 20669964324)) (node (lf 53332690001951) (lf 8486529217773582450784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 7231844329804901122060) (lf 3227975) (lf 3227975))) (node (node (lf 48929945346057) (lf 8265060162915189489688) (lf 1071975470918910040) (lf 48929945346057)) (node (lf 15235375299) (lf 1026920777310011446) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 90170691190816) (lf 16577781927) (lf 16577781927)) (node (lf 9060057099) (lf 828750302298767380) (lf 9060057099) (lf 9060057099))) (node (node (lf 14966579351) (lf 126450682822684) (lf 14966579351) (lf 14966579351)) (node (lf 129206509478091) (lf 1026943867054456896) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 5903633718300100444168) (lf 2023603) (lf 2023603)) (node (lf 125351036813323) (lf 7231844335302459260950) (lf 125351036813323) (lf 125351036813323)))) (node (node (node (lf 79791760533807327459983364) (lf 1080976069815566412) (lf 8191147090228696973344) (lf 79791760533807327459983364)) (node (lf 10994466657705893576714) (lf 1117002666804314156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728659) (lf 9150666036628746534988) (lf 1728659) (lf 1728659)) (node (lf 3490077) (lf 7674728314962298044424) (lf 3490077) (lf 3490077))) (node (node (lf 14027071633) (lf 1116976278524887064) (lf 7305703380186586021930) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 128656282812468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144036915530023070) (lf 1117021365750136932) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178833) (lf 828755799320117260) (lf 3178833) (lf 3178833))) (node (node (lf 88520954912905) (lf 8412724187497681911832) (lf 8191291226307494019142) (lf 88520954912905)) (node (lf 15369543813) (lf 1080983769551077430) (lf 15369543813) (lf 15369543813)) (node (lf 1974473) (lf 111062083518506) (lf 1974473) (lf 1974473)) (node (lf 900803497418096664) (lf 828753600833699860) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 87046200935750735069642768) (lf 139651667558428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495237412451287052) (lf 981896882375196744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25233924184) (lf 828747002958528520) (lf 25233924184) (lf 25233924184)) (node (lf 14630158343) (lf 7231889371298733047830) (lf 14630158343) (lf 14630158343))))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 8781532967083465801750) (lf 1204357)) (node (lf 15235080355) (lf 128658162090012) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 8412724213885960978504) (lf 14027448523) (lf 14027448523)) (node (lf 3293443) (lf 7010501413119470108680) (lf 3293443) (lf 3293443))) (node (node (lf 81000833945388945089052676) (lf 136354072682616) (lf 828755800930730020) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 131956025983020) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 128658296324182) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457325) (lf 7305577262904345001996) (lf 3457325) (lf 3457325))) (node (node (lf 29139004497941) (lf 1026904284635496472) (lf 7674737344151785357360) (lf 29139004497941)) (node (lf 35738356211743) (lf 125358956118068) (lf 35738356211743) (lf 35738356211743)) (node (lf 15772459235) (lf 108860778528776) (lf 15772459235) (lf 15772459235)) (node (lf 3539301) (lf 7453376395475658784780) (lf 3539301) (lf 3539301))) (node (node (lf 18143888236565) (lf 109955994976284) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 109956934729792) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 5903588682303826657288) (lf 132507192090799) (lf 132507192090799)) (node (lf 4295196683) (lf 1071957876316946452) (lf 4295196683) (lf 4295196683)))) (node (node (node (lf 4630585349) (lf 15703998475) (lf 7969786158045244817434) (lf 4630585349)) (node (lf 30239724199971) (lf 123151745187884) (lf 30239724199971) (lf 30239724199971)) (node (lf 53331750395921) (lf 1144050658216706120) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293453) (lf 6494019600652427411464) (lf 3293453) (lf 3293453))) (node (node (lf 1695889) (lf 1035953267949748324) (lf 8191327236412815376420) (lf 1695889)) (node (lf 62126769446957) (lf 139654620708908) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930329) (lf 1080989269525135460) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309887) (lf 8191029985643268849676) (lf 3309887) (lf 3309887))) (node (node (lf 87421443301523) (lf 1116976278525181976) (lf 999906881764573252) (lf 87421443301523)) (node (lf 1597507) (lf 128658296324148) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 90169885884436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 7453160227091591118868) (lf 3408249) (lf 3408249))) (node (node (lf 4228112407) (lf 125351036878876) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013063) (lf 126450683002944) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856716849) (lf 6051198663690790535176) (lf 62129856716849) (lf 62129856716849)) (node (lf 9060220972) (lf 8781587009179482718228) (lf 9060220972) (lf 9060220972)))) (node (node (node (lf 7231862348606289805445) (lf 128656282812427) (lf 828753601639006240) (lf 7231862348606289805445)) (node (lf 1450151) (lf 123151745286188) (lf 1450151) (lf 1450151)) (node (lf 132505178579089) (lf 1053965471798001740) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293463) (lf 909828288926007304) (lf 3293463) (lf 3293463))) (node (node (lf 3288473609) (lf 1117024657037197323) (lf 8191237165519779430438) (lf 3288473609)) (node (lf 1499191) (lf 123151745286196) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 1144039664710877280) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408201) (lf 7969714092754625363980) (lf 3408201) (lf 3408201))) (node (node (lf 48930482233353) (lf 9150503878454858579992) (lf 7674737351848366751806) (lf 48930482233353)) (node (lf 55530505183301) (lf 981894682143948854) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 114359947362336) (lf 16711999717) (lf 16711999717)) (node (lf 9060401163) (lf 7674566191972782178324) (lf 9060401163) (lf 9060401163))) (node (node (lf 35736342749213) (lf 109956934729756) (lf 35736342749213) (lf 35736342749213)) (node (lf 129207314800843) (lf 128658162090048) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255098540210) (lf 6493929528659879837704) (lf 135255098540210) (lf 135255098540210)) (node (lf 131950724382764) (lf 8191075027137100775446) (lf 131950724382764) (lf 131950724382764)))) (node (node (node (lf 13490069641) (lf 123154362794070) (lf 909828290536620064) (lf 13490069641)) (node (lf 15772016811) (lf 1026932871938015276) (lf 15772016811) (lf 15772016811)) (node (lf 14564352149) (lf 125358956118102) (lf 14564352149) (lf 14564352149)) (node (lf 3211553) (lf 7674737322161552801800) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 900803493190008856) (lf 999900283755282474) (lf 1543675923)) (node (lf 12416639129) (lf 112155958018100) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 1144050660095754340) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408215) (lf 7674611223571009454092) (lf 3408215) (lf 3408215))) (node (node (lf 119309428007061) (lf 9150593950447406153752) (lf 8191327260602071187536) (lf 119309428007061)) (node (lf 56629748359235) (lf 8486511180285328752694) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 12752191550) (lf 131407411962027) (lf 131407411962027)) (node (lf 119856968171531) (lf 7674593213570546450452) (lf 119856968171531) (lf 119856968171531))) (node (node (lf 88521290481808) (lf 15704178716) (lf 88521290481808) (lf 88521290481808)) (node (lf 112713566560397) (lf 8855355999663247949896) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708208312) (lf 6051252706886319079432) (lf 136905708208312) (lf 136905708208312)) (node (lf 123154362794036) (lf 7674638250666331865110) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 1335431) (lf 1116992772206690358) (lf 7969903249436533407766) (lf 1335431)) (node (lf 1351717) (lf 128658296324124) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 1144037464076976200) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 7969732104954111623176) (lf 3449251) (lf 3449251))) (node (node (lf 918813498284261508) (lf 17047437451) (lf 7969786163542802956324) (lf 918813498284261508)) (node (lf 11879702699) (lf 128657893621804) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 17047568470) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569))) (node (node (lf 10268876933) (lf 1116976278525083672) (lf 7969903263730184568880) (lf 10268876933)) (node (lf 12819292335) (lf 17047437364) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 81373255860236) (lf 15504007363) (lf 15504007363)) (node (lf 3211631) (lf 7969903243938975268876) (lf 3211631) (lf 3211631))) (node (node (lf 10477894764999764770828) (lf 125351036813340) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120453641) (lf 128656282812480) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485287) (lf 6493884492663606050824) (lf 140203773485287) (lf 140203773485287)) (node (lf 123154362794012) (lf 7305793440084505690132) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 2483200005) (lf 17046757440) (lf 7674737332057157451802) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 136347495333932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192721) (lf 1080976068271849548) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244303) (lf 828759097586614280) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 1117018060974129252) (lf 7969786164642314584102) (lf 1433735)) (node (lf 16174686383) (lf 119858981683252) (lf 16174686383) (lf 16174686383)) (node (lf 122610245001371) (lf 1117019166055792742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 7305604284502109274124) (lf 3440961) (lf 3440961))) (node (node (lf 819742003801809030) (lf 981894680130682904) (lf 972886383511928902) (lf 819742003801809030)) (node (lf 13356277955) (lf 136355146301492) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 87970996813846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506553) (lf 8781325800401094754324) (lf 3506553) (lf 3506553))) (node (node (lf 10805829787) (lf 17046077468) (lf 10805829787) (lf 10805829787)) (node (lf 119311039013001) (lf 17046356032) (lf 119311039013001) (lf 119311039013001)) (node (lf 202317723467824) (lf 7231790284410349322248) (lf 202317723467824) (lf 202317723467824)) (node (lf 109955994976267) (lf 7305604289999667413014) (lf 109955994976267) (lf 109955994976267)))) (node (node (node (lf 319495) (lf 1117002666804314123) (lf 7969741125347505913888) (lf 319495)) (node (lf 1450149) (lf 136347495432236) (lf 1450149) (lf 1450149)) (node (lf 8855446076609906966728) (lf 8855464088253328293964) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3490073) (lf 1071957875511640072) (lf 3490073) (lf 3490073))) (node (node (lf 5436219409) (lf 83565836730392) (lf 8191246172719034187814) (lf 5436219409)) (node (lf 170427993604118) (lf 131948912050228) (lf 170427993604118) (lf 170427993604118)) (node (lf 140202833862815) (lf 1080992568462671968) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195211) (lf 6494001588452941152268) (lf 3195211) (lf 3195211))) (node (node (lf 10330573015638421438472) (lf 128653061701656) (lf 7969885260326791331908) (lf 10330573015638421438472)) (node (lf 13758931139) (lf 1053954475205165110) (lf 13758931139) (lf 13758931139)) (node (lf 1974503) (lf 108862657576996) (lf 1974503) (lf 1974503)) (node (lf 83571943637016) (lf 6125057704176870785044) (lf 83571943637016) (lf 83571943637016))) (node (node (lf 35736342732825) (lf 128656282812444) (lf 35736342732825) (lf 35736342732825)) (node (lf 8634058124478226456714) (lf 1117019159478976576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17114783975) (lf 7453160220494521352200) (lf 17114783975) (lf 17114783975)) (node (lf 17046757420) (lf 7305649325995941199894) (lf 17046757420) (lf 17046757420)))) (node (node (node (lf 106507) (lf 136348502523990) (lf 1071957877122252832) (lf 106507)) (node (lf 26941055131661) (lf 139651667558444) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761350267028) (lf 136354072559702) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195173) (lf 7969903241739952013320) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 1008889885857513496) (lf 7969885246033140170794) (lf 10403094675)) (node (lf 136351858475160) (lf 128656551280692) (lf 136351858475160) (lf 136351858475160)) (node (lf 12986944728738332016672) (lf 1144046262183395430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342687) (lf 7231916387398939181068) (lf 3342687) (lf 3342687))) (node (node (lf 7969714099905612644488) (lf 8855464059666025971736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 56630687883331) (lf 1053967669344895030) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857656139946) (lf 14497022040) (lf 130857656139946) (lf 130857656139946)) (node (lf 1026904284635267083) (lf 828759098391920660) (lf 1026904284635267083) (lf 1026904284635267083))) (node (node (lf 1008894837821472912) (lf 125358956118044) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713499443340) (lf 1008916274136924232) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773386943) (lf 828750301493461000) (lf 140203773386943) (lf 140203773386943)) (node (lf 15704580148) (lf 891813891356016662) (lf 15704580148) (lf 15704580148)))))))
set_option maxRecDepth 524288 in
private def p30465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2620c5c08103150636040818c870b01841c2409580fe02521c1c06107050e260308388870f01841c3424180be0902121c05f048504ce02e8132826b017409a413180ba04c21e4c0850791025e03f80968e2710d41f54271810609c237cc73b0df11ac639d86b08cbb1cec32e47118e761c42373c7470dcd1a4e3a386928cd31d1c33446138e66184a340c7330d01192e399864a8e131d0c913460b8e86182a36ec7430e391b1e3a186dc8d8b1b1c36246ad8d8e1ab234dc6c70d3519c636386708cc31b1c33041bd8e1206f2383c7090e0d1bb638486ec8db71c2436d466f8e1219ba19ec72f06791bfe397871a8dd71cbc37546d98e5e1b6237ec72f0e251bce3a487188d731ae439346c98d721bfa341c6b90de519fe37e87248cf71bf434146738e4619ea307c7450c1d186e3a2867e867b1b2419e41bd8ce606f2009c61b0025185e30b80128c2b185400946138c26004a307c60f0025182e30580128313035402d8188a3a7017c8e940f9835203e28d9c08b23650a9604582a4a33303bc8cc43db811a0f6a051c08701450f7604683dc87c302341f0424f80ce093a13dc08b04f50e36034838c828301940a0407b80c601ea04fc087013d0276043809c8143021c050413b80ca04ea086c089021906560448194871f01a41c7439180d20e428d2c347234946160339184a4a30abc902524f82c6492a90dc51906a1062690d806c81f3020407c819703114936291802ea49703f409ec0650279492635486978e5e1a5a8ffc0d723fd46760e0813f80ca04fa31dc507233902b6056840709ee18ec3a186750dde07c415b8444a48f1adc18e439380d20e4a922c395248717d425c52418a0a0714276523fa35213b291ec5930c0d484e07784628d6f1bf435b46e58d721b92331c7430cc51a2e00992130d1548ee07b8145026148e607f802ea46f04e408743b980920ee291ac2a90b6508fe02f823e815b037c20380ac8c83190405651e7a3ce0262919c2bf01911936391864c8d9b1b3431347318e621b1c3628334a4630bdc17651d3852a474a36fc7450dbd0f7e04683dea3d702b48f5813287c702341f151dd85b24772917c031013148b612b85c888871bbc22146458c8a02b2915c0ad0c761d0c3138070a453016c0a58132a44f18ec05651d5a3aa08fa31bc6370d15489602d803500d9488e0a580d5051e47728fbc32f0579477602d91f70dfa1a2c11e800d000647728fbc05b0c5e195c8fb4689802602b4344860e8d231bf43485221818e119a90fc065039e04ea36ac6b90da9479e8f380ac8c7b18f4056521da42a0cd290dd20303d94866315863484df020c13752178d2218de37e8636a42b1ce435f52138dfa185a908c46909f51ce639d87388c87190c056520f828a0b42906c4530b91482e8c58b64a413096417a520781c64792902c41d01911876070861c8e5b02cc05c872c8d1b1d0c34646878e661a1a901c6790c571ccc31551ff80be47fa900c0ef0a1207fa8f9c2cf239347242f5468f8d1e47cc15d51a7808e469a8ffc03300d918ce3a286328d3b1a7415d51fb80be47ea8fec1a9033202b404b91e78c761d0c318468581a20a0c15d461d810e011404e46198daa02b430e86448c1b1a14345860d0c32189c36991e68c7f18fc05651e7a3ce01c2367c7330d9d47ee104823ea3f30cec2458388a3ef01b40008130a3eb18cc8f9c7450d3d47c604691ef882e03228f6d1eb015947a68f480ac8ca71ccc32951eb8ca61ccc31f51e98c82084409846a18c321a828f3c00507094796043872c8c9f1d0c327461180ba18428f1c05d006a03540a591e180da474605691d10c4d199e3918666a3b3476434251df8e861a12366c7430d99199605686650d131d1431e461181f602b431e86110cca062a32ac6550e461a228eec13100da476e32791d98e86189a324c7450c91468e04691a2a3af186434551d58d1602b430c8642a3a7082411e469d815a1a748e8c7430c751cb6025809c8c43188439651cf8b32180a359c36308f5189631286b2842b085410b85d6a39b078427d51cb822205fa8e4c7370d4b1d1c352461f8e72187c35f8330a38f0acc19851c586fa1232311c7070c461b0c19951c383d20cca35dc33305ba1aec357c7490d5d47060f283328d4f1a9c199861f0d7d46fe09582dca37b1764301465f8c46197a37ac7490de946ee33591b98e761a9a8dbc493091d46d6014802b0a4d46ce10d82a904f50a96152827a8d970da41fd435b86b6004c36587430c1546c61ea83faa35f17a48d6c4f908d31ce439d870288bf117c05b8468a35703f409051a9816e03140fc438b80d20e2a8d3c06301d205bc03d42118e461952107c20f0422175a8d2c069083e0e2a8d1c42107c5468607481c102ce07da8cfc4290191467620d81c509cd1bee3a186fa840302c405e81fc83f7080405981faa33717642fb51998a0e465e20d8466a32b03b416151938bb2177c2b95191854616c2274c08d06824642272c4e9018a13921dcc06301d60ee403d519187e6105c1ed518f8bd64636296870f8e6e116e3a3870e8897112c22d80c8a317127c2f6410d821a06528c4c46d08de00ba8c3c2b70b7d461610982a5049d460e24a843122f546068c0849709362e6a8c0cb9709422eca8bfcbbd17a612545d04285856e0a128bec4330872316a8bdc37d0755) (ReplayFast.packedGroup 6 0x4ede2b88844a76b030405e93b4a75b02f4058806502864eb49db814f02ae07fc7e553b7a75a050c05e80b100ca400c0a581ff20f54ed62fb85d909d94eb60a180bd016207fc9d6806500c64ece72d814d1bb14ebe9d593af1b7a019403193b1828a37629d7c06527564eb60318dfea7574eac0a581511e614eae7a781471f954ea617c8810a74f02f405881fea74b051c0a58f5aa74701940318de51c1a05146e45151a28214fc8a853a180d245029c5c5f527154e7e40a81e9101d4e7635282d0a7134c849c48708a737213c3b781e910454e660a581511e714e5e8dc8702a72b019c032832327270b1417a538b8ae24e2a9c8c2d90ed14e3e034806500c63ffc72a814b20e94e363c0876f06fa1dca9c5c56d018202c42338d7ca7130c5416d5387818202c47a140058c5a1b441cf8383000a01ba18cc1ad063104d68ed8134a70b0a3c3a1460d8c1a08fa35dc1b103661aea9c1c9f5092e282a070c205053608fa022c04501c201ea013c01b0042009c016918908fd109e213838ca7030fdc9bfc34107b54df607681fd03ee14140c0537b8bc2180a9bcc29301a218fa371c3c90b1619fc371537783760a7418e5375816202bc1a08053005d4dce0848140a6e30dbc028853aa6df108c2ba834f07b94b7e01080150a264b7c2298370a6db4b9439b536b8b324da62ef8600a6cf17749b2c2f90bed4d8e1ab852aa67f4cfc35482d2a607070c981536187aa0ffa9afc52b07d61bb63768714a6bb12b4973535b809e028a93ac08d011649d289cd1391cbe0e6c8a153598e221caa9abc52d26ab4bac38b53538d4a0b4a9a8d1b9059d4d3e26584fca39f177c8e7534d8626180a9a5c56f08c94d261418eeea68f10cc2dc534586761a227a1c5c108cd3a4e7a78f4303323a4a9a1c2d10d5a4d063a085e8a67f1bf4296533d895211ea99dc6fd0d514ce639b85eaa66f045c1685335881e4cce2c6867f0c854cc6112918ea65f0234043845307f94cb6046808909b21312995c08d01124ca623584c68a8f151c2eb5327811a022c93c532585ba17a43128740a31b164c2e4421ba31a17a210cc2190436175a991c0f108c94c8602f82050c154c7e207833b0a7e0e221c3c53f070d4c7607d826ea63702142068708a633034406d8d96a62f03b498ac1c301914c4e07681c501914c4621383908e1f14c438785eaa61f16ec986c6210e794a8e9518382a617051c0aa8ff89ef70a3c1498f7aa6130ea41d29014a60f06c407d818aa60b478c31a530381160a9c06451eb8c1e18a2137c05d23d5081e103828104dd4c0628f85e30bad4bfe8fa82baa5fb071c0828140a5df107c97751ed835647b409a51d781260fc48eb81a4a5f746e435f52f988b614b297bc6690e014bd623586b2a5e711ac23d52f189564b9a977c34707194bb6073809ea5d71ab416752e985fa17da973c46b08f94b9622d852aa5c711ac24052e186ce120a96fc4590a254b761b4853aa5b7132c26152d98e7217aa96bc5170af94b561ea84c0a5a711a42f452d183d21402967c3530a554b3628d8519005d4b2e24b85e8a59311ac26052c78b9a1302962c59d01914b0e18184c2a58317a495fd21506654af624d85eca5770adc14352b986260cca95bd2b10cd54ad6040807f256707940d152b18e7217a28ebc6eb0cd91b4e02f86d30d9e475c957c63f0013002411f52ad810a103c38443b3867e0ecc1c552ab809e027a954c3df07c60d04200527781de49da1c2c3850d9a01c218cc291065e0c62953c51d0af94a96148832f0c861adc18c52a38d9a01ba950d29f22320e9c887529f87360e84889529da53a381c0668ed2a53b03540678da8a5370a8c2e2841d0b594a6604484dd09b2032425ec01d0329043625e810c8cef025433b81ee83130cbc0d68188a52f06dc16c8130a52b14e41b883bb08f91a3e13e82070d1d4a4e3138070a5231a2c11f528f839a04ea926c52524994a3620d84eca517149c2eb528985420b0a8e9c1c303ed0d2e1a583490bad195616c80f723a61954098528788320e32942c41b077e119a941c59b0c014a06102922523b208f293fc065039a032293ec50703fd058e0b18120a4f7168430052798b26160293bc50703f9467e0e8919ea4eb14742c1527386720e0a938c595019149be07e8140a4a307340329250a4db07bc04b86778c6619da931c42924c549ae2128392a33f0abc8cf5269884a0e42933c5170b05192e3258634a407480c0f75265884a0e2a931c5ff24ad475614091d4a4b7106492d526188320e2a92fc2cf0d4a1af4198525d8266084430a5217a42e189a92dc33f07154966016837088871c242215257855e16c292ac0290465494e08d864d0c29485e1049216a477073409f522f841e08ca914c62b00e1489e2139223867e0e3290bc68d04e11a3e146868f04dd47f602691f981c602728fbc5ff09d9479e2ff82af0659478e315806ca3ab00ec1038095242e09ba8c0d1db00d90d0e1a283430bad45fe35786a28e9303f409d4747872a12e2179c68704790bae17585cf05e502b606f80ac8c2306d4308474580fe479a3a1c05f23a91cee06791fc8c1b018430647338356478a397c29123ed1c9e20691f88e4b46048bf4723835648ea38ec1ab24511c6e0d592228e3301fc917407180b601c2036c05b00d901be02d806e847b017c11e409980fe)) (q (ReplayFast.packedGroup 6 0x3c2a370c06300d239540198111017a019404b8719033a066c83a9039061a4df4879827f2205193603180691caa00cc0328fff028e01b207dc38700d2019468b80fb1e6a1e9c80e40fb887610c41c3875b1a2e4f7c9ee817b028610b421580c1017a01a43268fad1ea6139c41290df001e000407d8f45097e3e9c1e491e30dc1437e0348f5321be48941308f66a1bf06ac03380691ee602f402c86270c9e198c94b813103163e6416b8f4523ce12fc7d78fa705364ab2858c031260a025a412c06903ca410c74b81991e8a12fc1fe8824a08702c400a809c8c9b10ec21883870eb6345c9ef93dd02f6050c1d280bd016201a400e8015006603dc3d3908d22c211d430c8f1d0c9a065c04f904307ee13040ca464d80ce01a486f803302361934316922523fe42c412e911a8c33067430c47a78eb6004421883871a2e4f7c9ee817b075210ac06080bd09ce1e9c4388869205f17bc39a86f509191e9e0588015013a01a41fe84bf07aa1e9c768d3e1205e066c76853e1833a065c75f53dd8752030405e93dca7bf345c3ad83a9072a004406080bd09724f769e493d9a5ce139a68bcd1727ab05c49d34d178eb60ea41c38d1700d205dc6c551ed8ace0dc268bc1110eb60ea41ca801109724f1c3c385ef0e6e1a94168876490df0f542be481d85b20a648f6479b8942125443f475b870e192e03180691a2d0e1e1cf839d00c60e1c3258e5a870f10c421c879b10de004446a839d0bde1d043628397073e10b421d806500c64f549ec817702f621f49ee836904ca0bdc1c3881d0eb6375c992832f1b9d1d6e3cd843900220bdc40e838706ea23541ce85ef0e821b1439b86a5073e019c031875b1bf20b6419953dd818202f40318e7327b71204929c46b09cd1d6e0a184390eb6016445d82f7070e200c40e81e5025a0b44167803f0446494a9ecc75b00ce019403180591bc638c473883691176099413082f7070e200c7258e1f103a089414782d90d3a06ac19953d5802210e43cd88d5073a17bc39f865f086221bc3ad8397073e10b421d8395017a02c40338063278a4f549eb8e311ce20da42b9826504c214f47258e1f051e08143a181ab03fe382a9ebc01109714f56033806500c6374c6ed815d06d2076c2b9826504c214f46eb8dd127a708149c253cf82f607fa908d2110bdd1e6e1cb839f073a0e5406080bd00c61e6c7388e531ce6139c008846b09024efe0bb84b8a74314fc2c644bd817a12f240bc0bf017a0cb23cdc39f073a10b421d842b018202f4031879b2792396c9df84e725ce4e849ca8816a2f3019c0318e3100b23a248bc829b2665205e03380631c6201946f1801d002a04840a181711c16205c73385ff239f09942e4481786260b649e791cf06fa205a9d0c06700c638c40328de30bc217e42ef85fd22f24e8473353cf80b20b6414c875323d91e6e1cb839f085a10c421d879aa68b1f644048225117d4b960318d109b471cdc436c6a5059d1e86434837d10d91e6e00884931b461eb43cd85ef06d21cdc97287a09b4702f405881fd08f202c400a809d017a019c032806300b20074685939f06060c1c0ca93451b36364c6ce8d971b4603dc04182970356051416c91e8a68b019c032806300b201fc01c819d1c1a37e46e78dfb1c0212fc07b8297041206dc9a28e069a17018c685539fa73e365c0cd8de8a73f06740cb8d9490730894298464b872e0e7c0318e5308f20e54008864a905f02f4058814303fe4eba325c06300ca12e4100817c8c33025c325811a8abb0a6c1478e5f0b8638fa008c0bd0162018c8b7939f0bea00441ca84b303fe18641cf83971ca611e49d793c50aba4e3230cc4b30bea4e3c9e745f1a75a39521c3c82f087220e2008d39f002215c4259876e80234e7c2f885f500ce01940088385858a0bc2008c571017a02c40a181ff273e17d48b7806900ce019403180590eaa4e6c408907520ae37fc7e5907d080a0b6406c8129025641c48f3907f053618641c340038022000c1c253d1874a40429e7c5710ada4f143b753cd80d24f341cf83a51f3d4f3603480631b820e5c6df53af80ca018c9d753cb88f23e3a9e1c56d10f94ed609481250d114eb61cf83a522614e8616c8816a73f4f0c9d0916f275a4f249da82f9273d4f2603480631d0e0e7c8b8539f817a02c40ff806500c6158c2b693c5277a4f1c6f18e0b273e04ac16c8e6723ce45e443d53c780d201941cf901b0296422a9e2c77908721e0a9d6c57127864e8405e80b100ca1dbc9d682f903fe4e6c4088fd5025621129e1d3a105fa4ed48a653c1a44a189c11d8708a74345bc9e082fd276a17dc2b885d9274239ec1d48862a74321141ce93a0a78315c49dd538b80d2019c031839d075238aa8b7d16f05fa4e2a8bcc06900c63a2429f8e78a2b702f40348065204245b416c853f22b6479c8bc538ba71645bc06080bd016201a4033806500c607fc2b8826504c2158c2b6846727763a0481090e522da42cc848912102964e6c147874b0f020dec39953bf818202f427653bd80ce01940318e311fd6052c82f53bba7764ef443b84a310894ef624c849d109d4eee3bc876f092a1dca73dc06900ca018c7438de5091239ea9dcc571270d45be9c58063276a39749c593b52771408e0328069018202c42339177204645bc1d0848910894ee60328069229a450480283a10912) (ReplayFast.packedGroup 6 0x3a548b8925308f53e7600487591a1602f4034806500c63e7421584791f223a5473c913f22e2406c13080d91a2e099488c828f27aa422c9e381ab0e361ccc8ee82d7081245648f3917283f305c40fc4f9d8012004445583531d2a3e6e1d586d91f2f1cf42f44e958012004474a88aa9f2301a403390dd2716436a68bd0af075242b2685c0091a1601a40318dc11a2e3ea47c783a91f5617d47c888ab205e21da7c8cd0b00d2018c6e08d171f520ea47d584ad00c601a46e080651e6a3eb47d585051ea6052c7c785f50f0e40bc3b94f7b80d2018c6e083a91f564f341ca8021002a0dc425687710866159c3c14d1780c601a46858dc11f5a019479a80151a2e140c2838fab02fe053c1d38f9f0ee6126c3c392f1097a20947b2c3f925d920960348f451ea6209474b4d1780120e5406080b1002222ac233855f114a345c74ac49b10ed345e00888ab0bd21cd437a91c510ed342e685839b073e00241ca8e951eca345c7da4f65818202c40338467270e1a7c7cb8f6f1e8f14fc2af88a49a2f0e841cf8f931f663cfc1328d171f0d3a561ca8d0b07360e841cf8e951a7a030405e806900ce019403185030a0e3de479d8f5902fe052c9c692e708fa13bc2e685d10baa154c2ff8f9d05ea4e4274ac0651f723ed479e8fa30a123d6c9d28e9d07e63a547a384bd08ea130274ec0c10162008400a846306e21554256938c9d2b03541f283f91d3a37260cc90b0904b06643af479b80c6019c6dc828f04ca36ea3a3c14d09121dca372cdc7073a371232ec3530a6614ac4514009872a030405e80b100d2019c032806300b213c407d800900221e6c32e8dc51b8236f46d98dc91b8e119c23083e50e8e05ec6da81ab09ce11ac24083f307f2370c6c8808508160cec1e480cf0b8e4e1c3728dbb1ef61912368c06500c636cc0d580c10162119c0338db900d2370402c85c7270e36ec6e58f7b01b6104c29f80070712002c007826e800f1b4436782110c7e001c099465d8f3613c40088009072a01a4031865d1caa4efc73c479b89e2209232ec0110f363dd400880fb00120e5406080b100ce018c32e8e591c4a119c9c38e951cbd19760bb865d0012018c1308e1e9a7717bc3c3465d8012004407d8d3b0f3613fc381865d02be1ce40318f650bde1e1c0bb8f909ecb00240088d3b0f36018c72d8e0b1eca4e9a7c8c1731bfd3d960bb81711c1534ee1ca80c10162002469d84670b8e3d947c5821f00ce018c1354f6580123d9274ac53f0abe3a527b2c0fb00223d941a987ad094217bc1d886db0e7d1eb63d681e510753d9606080bd00c611ec23584e71d0e0e647394d3b81f634ea7abc2651c9134ee0318d1a80130e540048d3b1eca3d5a7c5c1771eeb007400a81209ecb00449df4f5781f63d5c1d091af1ec908b6102803501aa052c036862905a2186c295822c9ed7019c03290bf2226449c7fc909f07e6104c14d911f010a1cca7b4c29923b93d967ab83a1001203ec1ca8011018202c40338f652046119c8728261216600d410282652242035c1478f690f0e01b494082f70c4e456c8ef823e9ed3019481080bd0162050c0a581f921213d967ab80110abe23241be887e9ebb458c9c391689eaf00443cd800901f60e5400880c1016201a48b68467235e09842b39345215d3d562af84669d2b46bc4644d3b9d2a01a469d4f4187ea3a5a74ac00901f60e541cd83a10d3e3a5479fc2611ed13a563718fb31f6a345e0338f77051e035c10280651e7202f474f8f57273206ac38d922523ba0b5c3138f9b23be479c11f853f1f6d1b8e1328f868d3f0304058846107ca119c2e385b5270e019c3718f711f4a3e042098d171f420fd474a807f04021a7c14182611ec9345e0338f710a7e0a6c20980c1016211841f284670b6a345a371c3e50b8e16d41f983f90dc53a7e0bd93a68d3f019402c80d7051e1a7415d869f0c661c6474681ab1d151b8e05e80b100ce019402c81fd0dc63d2c7b68f2d1eea3a3c06a81ab1ef6021420580310e8a1cec13f8f41060e3daa371c06500b21b8c79f8f8b1eba3ec474f80d7051e052c0d5808508163cde01891e08dc70194031805908261b8c94e8f551e6e3e1474c814b035601fc018806d0c564de2004c0fb072a0304058806900ce00247c98f8f1ede119c230839b0b6a0f947c683f3270e3e447cb86e388160cec14d853f0dc50026004901d21bf05cc9d3501d81f60e5406080b100d2019c41290c7227e451c1cd846708c24e1c89a85b507ca453c1f98413053614fc8a28d1786761b8a412c0110f350026032800909464e3c1cd872108f21e9e7fe875b829641ca390d003029641ea004c0fb072a004406080b100d2019c032806300b200240c187870e96128489f9003218e451c83d839b0356119c23080d5226a16d42e083f3229e451414d853f2669002623c806300d20e5407d86e1270e44e406080b108ce171c2da846100ce019402c82bd226243047fe9073082614fc14d80d50356163439086b90d0e002432242bd87ca01a4033806500b20e6c01b90c31ffe41d4881829b01aa06ac03686270c5218bc95686330d4244ec15e83f503ca025c78546e1a27a19361cd913281f701a4031838701f639541d493ad227e4f2c07d8069070e018c72a914100ca3ffc03390c3086210ec0a380f70c9a189c314864f0c664a5c89586e12086))) (q (q (ReplayFast.packedGroup 6 0x205e004881704ca1eca6d3c4f51c11342e29f887a903b3774702848709ea21da40bc4cb072a030405f80b10b8e119c8ca850e8f6701a46d3868d8d1a0e84370c39f228d1a3689f8531875244f2116c06500c6382c7408de3008713dc245887680133e8c021822d073e0e84004853104ca451a298c0bf0162171c16143ab8a7e0382103c26522690026021822d07420e7c68586e11f46002470f91468013342c3708fa3008608b41d0839b00ce0194298850f0012421480a90d5253e03540a581ab0e360a3c8ee82d722aa205c2ff8303060245a481e90fb082614fc04082090e8500266858fa3008608b41d08065003a005400490031ff209847f190431d6a0a0c3d981208013342c3708fa3008608b41d0853100120eac884906d04c203540a581ab213e4894313862d0d1a19cc0f78067217e410c7818199206e0c1c8788295040d0eae68586e11f46010c11683a10a62002403380d70756431c82f93bd04c206ac84a803500da18b433981ef03e20cbc8658303208640cc0cc8eea8a63141c6f8914c87573e8c021822d1c8e1b84229904307560da4298474f802a007c1194531808608b41cd8531056e1f944188721844a4cfa298c8031176089416a933b0a610eae1ca80c10162008400a874f1e2a0a3c1d083e507e60eac7878ed71e3e098420587331db90eae14780d70742019402c8031013218d4315868700da1c840a5826120a608147dc8129047908b668586e11f46010c034822d07560ea470f913c875701a470f913e845b010c7d1806500d2207480d86e11a163ed4283908b0296035489f8009045a457c01b806d00ca01a480d8507211606ac0a580d500ce437406080bf017a02c402c80210c4e18b433981ef03e2099488c828f0e360cbc16b9159065a479c26c929922e64104956819922d63c6c1fa83da845b3e8c0328069103a406c3708d0b00863ed4283908b00ce437489f842b06a609841d590af0dae116c352822c903b1b846858fa31f6a141c0328063103a060c9c7877309361e1c2fb85d90f193c568f68462903b010c1d386e11a163e8c7da85071f6e420c80e80d708a6141c034806700ca420480890d102961c6c16c828f103a454c78a8031060201b490b90f8a107171c03492a1203b159c96f4fb780860e9c3708d0b1f463ed428380691f6e420480e82652541407603480652022019c868871b05b2454c034801d002a0c0409090430f6643e413f8f149f6f02c41ca80c108c60f943708d0b1f46010c7da850704c20fe480e8d0b003a005409082fd0f663edc24d906991aa0adc41d502381ae01a403390931dca00d438cc283260a1c6280ec06900ca09947fa90691e02426c0a780d50062489431486330e32025c140819921de0c1c81a4fb580d23ec48a04e75a29a099489240439f461b8468580431b4e387e2898df182e23dd26d3c06900c6395472d839d1cb1010e68586e11f463ed4034806500c6141c0218e551bb2396c33bcdff03061d1a021c6e11a163e8c7da8009008640741ca806900c619dc6f8881d1b4e0e646d24677a03a02c41ca80c108c601a403380630042005433b8e2b073247b47144677a03a02c41ca80c108c6391c33b4df18162387a33bc50700d2018c2e385c11be219dc736853f1ce919de0348063073219dc7224df18a0e01a403185c70b8237c472183991c8937c6047807f00d201940318059051e4c6433b8e6d1bb6380c73a8489029a06ac209826f000e003c1c4467780c6023c98c806900ca0e6401e8ddd1c0a05340d58df10cee0a0c1308e1a9be302f40348063033237c4086847aa03b02c41ca80c108c616d4283806900ca018c73c8de31c1606ac40e8dad00fe033c2e08e89082645e2723c0b1072a387e0608463004200548f6481d802a4bb2021c6e11a163e8c7da850700d2019c032806300b20f9440e82611c8e39e46f18e311c16387c73881ab0086099472580db1f72410c6d64fb9851e0814141874501320dec31a8687047d391e685881d04c2391c03180691c36018c03482651c8a02c400e8015024202746d382830f65391e03280630732376c70c848904ca390c0588063002a1f04141809d1b4938860338063051e0a34710481d9a1609841fc83f30dc2114c7d18fb50a0e01a40328063003a00541328121028620743d98fb71f720a0c70d8dd10912387a3d9c7b305fa1f646f6d1c905a12076034806700ca018c02c8e451c46392c6fe8dd71c8e367c0d58489010a102c067881d1c820c0c1808ded1c6e0a5498e4fb980d201940318dad1b4e12246c94fb790fa209c15b87c09f6b018c72e8fb1817a02c4287817103ed3eb62568f749f4b17849ca4fa38dc212b47ba8d0a9f4341e41cf90749f3b42041cf90829eab459428490869e8f099488a4e95a266140c89b46e180123e743708fa111491b8674a8d0b08f2342c7ce8e950dc20e5406080b100c63d1c72983971eaa39627a3ce9500220e549df8d0a8dc311e41cf8395018202c4034855f08ce3e2c3704e959f3a002400888ab072a030405e806900ce3a541cf83a11e8e3e8445285e90e6e1cf422d86210cba3e8c27685df0aa6161c2cc85b9114d3e8e2af90229d2b018c74a8d1c9f430df443b4f4787360e7c1ca80c10162019c8b190d51eba3d1c2334f9d9f3a124c004801111563e7e9a187f69f3b3e7406080bd00d2) (ReplayFast.packedGroup 6 0x122c34f8e4702be144234fc869072a0304058806308c621f42198dc4801707e423c800a89a3019403181af0372373a09ac06700c638bc06e8df88017002405681f90eae002c268869f09160d4c24985f5026a0ec436c873d0d9b17bc43f413583f21d5c00480ad0016134434f848b0372104413281350d9a0fe469e46cd80ce016474d8e8f1d220fcc2848e991d1a02140a58826826b10441f2869f03720994245806700b201fc06686d307e6142413086ef1eda3d347b186cd029648949e081348ddf0334018807f00ce0164377814b104e01b47af8629050618cc04c46ef80ce01647a58fb91e911b3602c8f4d1f0a3d8c0a587270d9a4892369c6d31f0d1a7e1f280651e720fe42848e8b1e5206bc34f82651e5d1a7e03280631b66033401880671e5a01647dc82611e5513460058063015a1d5c1ca835300120194268848b1b661a7c79c44d1801600240568757072a0d4c268869f1a791b4e066803100ce3ddc02c8fb91e7d1346031841100ca37146d984d107e60fe40dc8dc31b220304058846700c6019c6dc8059270e171c6e58dbb263e1b3c9bc400b86d2002a268c07f010a36441fb8dc2881b018c3cd80651b6606e402c822d89aa1912005c0ad073e1d5c031879b03f217d400480651b66122c0dc80671b720f942088395045a10342da843d0ae614f413086d31b6e0e24102800b0e85103603185f500ca36cc0dc815f1b6a037422286ef0df613420afc49303aa05ec3b9887f02be19849a0422d83f21d5c0568063073e002405e80b109e213dc9e78db4815b1d5c0fc8009017a02c4034822d081a3ea405684f109ee4f3c7a940ad80d2018c6e088250bea019479a81b9080e03640338f73072a01640108015015a205c31f86450c561a1c341873306e20f9422285b50ae614f4130823f040a3d9a399c5391ece0814912823d02860b5c17f40ad80d2018c6e08825080e019479a8395004200546858f53029602b41b88f7b0a721d643998f66815b01a426583e5015a3a5c1fb92c8815b01a40328f3500c637040a588250372101c06c805900fe00c43a280ad1039342e05e80b102f607da412c06700d23dcc147881d84ca3e0a40bc0c100d201fc0428e9727023e9a206c47903f108b60fc8009102e11e403480630a12019400a8dc11e6a3d4c0a5822d25da3a5c25687710ebe024c3b0422d80c601a46e080651e6a06e41f283f307f2114c7d38e97010a10341168f4500c601a46e080d500ca3cd40338f73017e02c402c830305863e647c182d9254908b60a5822c902f07e41ca800909960304058846108f20fcc23a84c107f2205c215835309263e6c44b481780d2019479a80631b8212cc25e93a7104a052c7a947578eae018c1ca81f900120304058806900ce019423c8dbd1f1e3cc47b7848b102e3d3c2848467274e171c0a18edd1efd205e0328f3100c636f40ea814b02fa1dca3abc1f900d2018c23c874f9b7a3e3c1cf8f928dcb196426ac6c909a919de24588748c230e841cc8e52845b03546e441f98012132c40b86110f661b9433b874f0eae142c05e80b103f208b23abc74f09960e54031839d090a142c9dd887702e2369a3a7c06900c6132c0328e771cf2377427984870a1621da33bc7b3099601a403286770e9e0ea480c814f090e1dcc17e817110fe143425088768e9f01a47c884cb00ca45b488c901b080e0a3c1308d170a164f5484584f70eb21cca33bc3a1073e363a308c8170012132c03286770e9e18443ab83a1103a3ec479d481d80121d5c40b86770e9e18441d0881d017a02c47758f891dba050c0a581f71eb1207626580671f623de23abc009102e19dc3a78611099601a403287571f623cd23abc009102e19dc3a78611099601a440e814f0ead207633b8009102e1d3c30884cb103a121c3b982fd10fe37b43f6481d80d21d5e7d88faa8c230e54034806700ca20749c387571f56446480d90dd22e6035c14781b9082a37c4845814b23ba45641808303208643fc8208f1b010606643084757872a4e1c40e80c10162118400e801507361a7c6f88d0b0eae3c0c0a181208eaf104403380651fd643ac82f848b04c20a4c3ab873321293c0e06b839b07ca019402c8edd1faa40540d7826107f23f8c75a80351f713b7620880590372122c3ab88269a170e6c83682611ed5209e06b828f0e1209bc313800100d920761ca93bb1c3e125424d82fd11551d3e33b8069102e019c031881d227e0e6c3a79134903b01a40338063074e0e84898874f84d614e43a74677902e00241ca80c1016201a4033806500c6207471f8e551c4a376472d8411090a0e6414781b91ca6387c685846310fa0fe46d0867707ca02f405881f70eae01640a18827056e0ae43a2800104dd342e03380631c4a01a472a8021002a114c2e083711a16397a40ecedd00120e547818f1f277605c440e84851c3d2076034806500c6207278fc0631a393c0e0048edd1dd7132c7d84edd902e00241ca80c1016201a4033806500c601646dd8dc11b7a36cc6dc8dc7082206e4245828f073236fc4138e1f1c8e118c43e83e507f20ae415b8d910e8a098401d8db69c8f018c0338db900d23704010801508a617041b88dcb1a1715546854e1f872a0304058846710ee16d425093c310fd1b9603486e51c3e3eac1d48fa89c3f0e841cf8fb28dcb01a403186e51b81)) (q (ReplayFast.packedGroup 6 0x8400a8f1507e60f940a380d7006602f403686270c52193c319826120460a3c6d992771b8136ce03480970132066c377827f1b6640c418690989b8301a402c8f1d1e2e06e498d4dbf81ae00cc034839500ca406c1d48155203201b4314862f0c661a846dd8eaf1b7e0f9404c828304c23f7a6dfc06500d2019c7f4828f018202c4010801508c60dc42da853905760a0c7ef4dbb802a3d9204ac283012936e668580f89b6701a40328fdf214e03dc94b4da7817a02c40fb4d878c9601a400480f91b4e361c0bd8db3028e36de088848108d61dd26dac2b7066936ce034806527a240626d3c111090636462848e9e9b0f361c1d483a722b9361e8af83a522d935360db8f6881f303e40348d548da313c4368464981ee054401986290c92046a43ac069051e0a6414a910d061a43ba3abc0d5006601648f04733a3fe0a3c8e840f98eae192c004815100d202c400a80f90a22144c43a8733013a3b4243ac64b0012054407c87570a26144427880d5006601a4032873300da18b433981ef035606a47df4733897a1364256878c81f31d5c6c888750c9600240a880d5006601a4032806d0c4e198c07c9019207e065c98340f98c9600240a880d5006601b4313866300d20194368873301f23efa399c0d5006601a40d58733032e353243ac64b0012054406a806900ce410c43a81ab1b0e3b941328f0106060a3c8ee8f109b231d5c325800902a20444034806500c644f40be86d10ef1361e004819d208621d40d5864b02a20354019806900ce361c36890db060e0c0c87e9157052a47726c3c1ab01aa1cca43ac00900d2019480c8eaf0f3f1b440ce879e8eaf01a40328757035606a40d68fbf0606402a3cdc389243247fa3abc395018202c43ab846107ca119c32580092086171c2da815101aa00cc034806d0c4e18a431786630c661a841c48f010e5e3c4418180f91d7d1d5e325800902a20354019875723c619e23abc4f10c9600240a880d500d2019c03281ef033a410c7728ed11d5e0c0c1838f110caa3bca3a1c4870ee51b4627b80fa871306741c4420981060824307440d80720e26067809683f321d424992e68333067493640ad819e186201ec5d10901002e24a849b002222aa004c39500d2018c00481f9015a00f43a1800b03321d5c6e04199872a019403185f50f361d5c6d98db509161b440a184b88017030401e80b1072a1d0c23380ad00160024034806700ca018c02c8e551c4a376472984110372122c19c93870b8e44e471f853f07121b5420681988e8702b4005806900c61d0c72a8e53072e39623a1c00b015a1d0a6c2c06900c634f67018e09072e38123a1c74303f205dc01e92448dc70e5c71746399b560e5c6d242bd9c860e5c724403d815a002c0fc800900d2018c01e82bd0c7238146f88dc08c73018c31c8dbf1be2380a31cc0630c72142437182651bf91b8e03180650c7214246e7848b04c2410c3714639872e018c3a18df11c11135626a840d80fe0a3c0688644857b00f4056800b03f201a40318e551ca637fc1cb85091cb100f615e84f1015a002c004839500d2018c0d7840d1caa394c20883971cb2207401e8199a086368201ec639018202c4031805900fe033c01e86450aba0a6414a84631ca238e41f28097033220961868dee903b018c0348e5500ca3764245841109a9103605681f900d2018c2068fad1b81103600481f9015a103240bc06500c6376c3adc3971bc11d0e03193cd1b8910360328063081a3eb46d9440d84c2122c26581d50a22104427880150e86099497683f51f5a018c6dd8dc301b6021420647438dc609940318fad1b751b8e3e080631f5a36dc1418d90857b02b40fc806700c6007400a8e250eb636e2056c1f9072a01a40338065015a1b8c1d282bd21863dcc7f490db02ee490c284905b029605dc033806904c2410c132876121263b9414190bc857b1b8c01b80ad03f200240348743057a142440b81af103a3eb47c7481d89e23e2c03480b1002a027474b80651e6a052c41280d50e6647740cc8f9906063d1240bc069003a00547a990750eb705dc09042bd815a07e41ca82bd0eb601a43cd87571ea51e6e0bd92428eb702b40fc80691f1e437c83a42bd81821d0c058839508ce16d423086e3006e02b40fc800900d201640ea80d5035e1d6c9c793870b8e01b48a182bd0c4e105414d87590e111d6e0d780d5018202c4230806900ca01643ab8f35029620949c38faf082a01b4313931b0e123e9c03f8f408eaf05dc92147438dc60e9405681f90012132c1ca8069227a3ea40bb85f5097237c4288473382961c9e901806c8df7189c03646ef85060262371c00b015a01a46c246d38db23e5c3c340ad873e0e6c0058d870da602b41cd800b03f2019428486e31e66052c7a846e3815a050c7ba46d3815a050c1cd800b03f20e54921814300ca3ff49d3875a815b0e6c0058d79001207e4005839b015a019c36981771ee2099476e8f808da70024005839b015a1a7e245877282bf099488840ad80ca3512021c50920e5002e0fc8395001611e4056875700120304058806500c6057c0a184ad02f6118434f8db31b6a010c6e2469f80ce01941cf8f391eee3b74371415f83f20e540108015001611e41b880ad018202c40af839f0ace118c69e415f83f21d5c2fa83950972002c0318479015a002426580651b66) (ReplayFast.packedGroup 6 0x18c27881ef032e0cb494c8df489df1d2c0d5806301ee016433f91e901b619621fcc295008603e4004806307f23a041cb84051ce219fc37d865d0d1a06dc2778e668d1b03dc031805923d201fc0428dad1cfe0fdc6df44ef80861a34171939500c60fe474080090222030405e81b927924b9c277468d8df6018c07c83f91d02080420280bf017a02c43a9832d0dca142c94c8e4b23ce37d40d8868c8df7018c07c83f91d02080420280671c6202fc05e80b105ae0b64733832d0a16479c94c8df501021b940d8868d1c951b9613280428d1b018c74480df0b6e45e233fc06700c638c414786588cbb018c06f865984ca392a1fcc0f9017a02c4004829507f207f231dc3350a021c1c36143f981ee018c27885071d0e0e1e0dc841109161b943a1429580c600240a181451b4e382a021c043001204449d781431b4d010e031804300ca37641fc87b301f20e1c2458295017a02c40fe8611895a1dca2c5c4ad03ed0e1e14a804300c603e41fc8e59072e394c3d9849300ce389403480651cba14141c3858b102a0bac45785ff0bfa397c178853f0ba6154c452458b802222ac0318e5d00ca37640338e2500d20b6472888af0bfe17f472f853f114a154c32e855d8dfa3e5a14ac04300c60fe472c80f9080a00240328dd901ee019c7128111017e02f4058805902fa37fc3a581ab01ba1b443bc82950ca64a5c39181331ca20b5c1ba848b1cba1574320867303de065c19692991bdd15763a5806300ca376407b80671c4a016414782371c7e184c01f825f1c290a5603180651bb206ac0338e2500b219e431f81ef05320a540cb8e51104a38e21fcc06300ca010c6ec80f9001204442c586111cb60fe432b8659042219fc31d817d1bfe1d2c0d5855d09e2140c40e8e5c8abb018c0328dd9035603e40338e25072a0304058806900b2119c9c3855d0b8e44e471f841301b6190231dc0f900c6184472d80671c4a0e5406080b100d2142423393870b6a157489c841327410fe607c80630b16010c3088e5b0df6018c02180f90b16184472d800900ca376407b8111072a05f46ff81ab0266122c1fc93d68b17002403180650086376407b80671c4a03e42c583e507e6395c205833b0c96194494b863b1ca206c41818dee8c971b7c1e4463b8086018c02c800900ce38940328dd91b7636842c583e501f20fcc72b840b067618b46ff80f7252e04cc728848b1cba18ec2358303098d18b601c807f01ee06ac1c480cf0c6a18c432986130e1208dc098458b808603e40048111072a0304058806500c611841fc85090a0e396c0c08e5d090a1dca1fcc06300ca010c6ec80f9001204440be8dff0e8e1dcc72d848b0a063972021c58b01ae033407c839f0736010c88391011b763bea021c58b01aa033407c839b07420e5406080b10c5a171c23184670c960fe402191348c973b342848f0e8c5b162c06680f9073e02c400a809d1e19162e004803300da189c32780f9073e0024032864b0c5a162c3d9900101ee080428287432291162e325862d0c4e1b7407c83a1072a0304058806700ca1a347f290030a12119c9c385b50b8e401c2c58ff08d1b03e41d0868d0df71424100468d80c603e4004811100ca06049d385070d3e4532316c6270c9e18a4004803301f20e84088806700ca018c02c817d0e961bec316907b2006431c6d98723035603dc8a2840b06761a3237dc06300120444032817d0e96189c327862901f20e7c019806700b241e480090c50e4606ac07b813306ea0de4346c68d0c1d18b60318009022201940be83950c5218cc07c839f00660e8406080b10c5a11843bc83e507f221d437d84cb22de46b469d48759f960e24755462d8c5a19cc004806509e2140c37d8fcb200a06bc0f7819d20863aaa37dc06300120444032817d0e96189c32780f901ee1bec83e87438372122c09946fb801203dc313864f0c5200cc07c806700b21c7439181ab06ea122c1bc860f21921a3611b87088c97189c32780f9073e0e6c1d0800900ca44d48998ffd01ee192c2848e9520e6122c38e464b81f20e6c03390c1073e44cc31386dd072a0304058806900c6119c9c385b50b8e44e4880858b882614fc149858a81f302f405880690c9603e443a868d0df64eb489e850903f91bee346800900ca01a443a8fff0c96051c07c8033072a1d0c89e80d90df621d4325800900ca01a47ff814701ee0e5401980f90d1a1d0c89e80d91b0e14148a081b9080e345c05880150cc60c0c81c809d260e066c7854d87840203e268bc06500d23ffc03390c300b20bac895829905b21d4c8f4474380ca01a47ff80c1017a02c402c85091b76118423393871e160fcc2e3914300fe033489d806d22060a4c20786270e1206e493b91408d1b192c004806500d221d47ff814701f2018c088868d227e06049d385070e86450243ac64b00120e5406080b100d20194010801504ca361c6dc8d17261644641d491171e2a01a46dd8f01019a00cc1f288750c5201b243ac0cd00d201947fa8067217a00cc3198097013209840cd909b206a0a0443a90ef25020c3416c910c9a2f36e46c380f90012192c8218d169b7f02c400a809e9b674b9c2744d179b7e051c06b8033072a01a46e08f9123fe189c314864f0c66186c1308d171b663c641d48f1a9b67081401080151b660a0c1f2822b0a520dc26e0c0c10162)))) (q (q (q (ReplayFast.packedGroup 6 0xde41c381330cae1adc3ab87b30632383c1fc8e0c8f67018c72783f91c990c660338063065e0c640f88e3509e24e1a3abc0631cd639a41fcc503270d0c6616c831883db03dc1ca80c10162019c03180591c52380c7218e61051e06ac06d832f070e07c40f684f1033a0fe4230471981ee019c031805900821c646fc8e01252e194430782050e8f09846fb4719808203dc033806300b21c647208e23252e1944307820504c2384a38cc1ab008203dc08880c1017a019c031805901b61c64713832f05221bec1c3848b03e238cc27893da8e33036c0d580f700c60164147863f23d2184c16c820504c2385a346c207057a410c1ca80c101620ffc34646fb8356036c13746e380c64e7c03380591bf237f46f49319051e06c430c4639810201fc0418063208636541838d9c8577194415d863c857b018c05380f9057a410c31c461981ee1b8a15ec0f9014e0a5403186e5057a0a3c103804302f6361406d81ab0286002407b805900fe00e40ce838703de07b427886d1065e399430c86e38e12191c08d461980c6030405e841308223a148fb8e82870f19e433a86530e120aee1bc8132852b019c03186e31c51029e8218295070e00240198207008605ec0a1839500ce029c76382610dba033482283e504ca1c6482a40a78086099414a8387040e010c0bd80f90012186405380cd01ae3b2a053c3950dba0fcc1f2817b028603dc06080b1014e47fc313864f0e8619fc15d8ed90b6a140c23346dd818202c4346c4ad08c119fe8ff86290c6600cc33f8098814f00cc07b80591d96029c1309048857700cc07b91ff051e189c31786a1057619fc7698261010a0cec9908ec48cff03dc8ff86270c9e4a5c314863300660164053809704fe066c130904d208e0c348144619852a03e41cd80090066081c021817b028603dc02c8ecf019a029c130904e852b0e1c07c80090286081c30c84ad20860e5406080b108ce0164315839b0cfe171c14a8efe8cff03540199181072a0304058846107e60f9423380590c5603dc05e87430e3a4a5c1ba83790c5a11d433f84e7098e171c1818efc8cff171c7824641835603dc32086530cf207bc0ce82651dfd192606a8dbb230219063a18f468c330e1c07c839b0012050c1038395095a06ac06a80332086190406080b108c20fcc1f284670356035401980f700ce4e1c2e3868d0c92186476f464980ce19fc32487568d1b104c20590e28cff01fc0428ee68c93019c1488293051a433c18090b88c830304058846107ca119c03380591dc64e1c2e3807f0712436485d863108260a4c384438781f200240198207008605ec0a184ad048603541c3864100da0e7c1cd806721a603dc313864f0d8e1c746df837506f20f941fb83c921c1190606a839b073e00cc02c862b04c201b40af80590c560e7c01980f70c4e193c38e8dbf06ea0fdc132911d213a0214990462b8356035407b91ff051e189c315864f23be1c741be8379255d0e1e13080f7052a03541cf80c1017a019c7748edb244a189c32791df0e861c7494b8f2306fa3c4c27680e10bfe3c9214ac0d5006601b40ce8648814f01fc053424387360e7c01980f700d2019c02c8f9d20ba090c76a807f019a098482880a7840a029c912837523d5090e121826120a1090e033905d006601641028dbf07ee0994847906b010a0cec8f591fe814f081403f80cd244a189c32791df264204cc1bb80a7047d081e00480f7008603e4033829507420e7c0a3820721ca099489080d723fe0a3c313864f23be09848599281040a0b5c11f874322b645da103c009052a051c088806500c60e1c0bf877300120a540a380f900c60444032838702fe1d2c1cd83a100ce01641bc824321aa081c842929f01aa06ac399424381f20de41be8009052a051c031811100ca0e1c0bf874b0742010c03380591b76190476b905f019a099483691ff051e189c8ef8709025e090a320c111028e163497384bc8b1b018c088806502fe1d7c0ce81971d850e1e1c3858d0a0e002414a814701f20e6c1d0806721aa459c1038edd253d0e1e00481110b1a141c27880f9052a051c07b8db31b760e1c07c800900660e84021806721d23c9c8ba8e7500fe0cec8ff86272642098485b458d80120a540a380f90086163433f848b0c8119fe2c682950012051c088806500c600443c38673840205fa2c6c2950012051c08880bd01620194031858d0ef219760fe817e8b1b030405883950ce6119c2da8009052a051c07c839f07360e8403385c70cba4a7c86a8f5d23fe0a3c209853f0c4e1b742c6465d81f20a541d085ef0e7e1c1c1ca80c1016219cc23083e50012051c1cf8111017a019c02c8dbb25ce139c32e837509160de48748f270c5a13fa339c0f9052a0e7c1d080090222030405e865d09164f648bb465d80120a540a380f9073e0e84088806500c621dc3b985ef02fe1cfc0ea86598e0e1402320c87f05fa1dca14ac009052a03e4244811103f113be031939f0ebd0fe61fa8da4852b002407c811100ca018c14a83f902fe13bc1bc877289df0a540318009022201941fc817f0e96382c0338e31008603e41ca84ef05ae0b64733864100c60024088806502fe382c74086d10a261de2320c1ab00ce018c71880f7018202c402c82651c960a3c06d864104de19cc2458e7b0cb2119c9c385b522f1196605f80bd0162) (ReplayFast.packedGroup 6 0x2c4033806300b2051c6fc8e091b7609946cb8dfd00724c6409a846107ca029a09ac06300ce37e402c84f10a064e8c0dc841109161352056c6590e7d02ae34f801081530e5405280f90012008400a80a9028a02ac1b88771271a10cc2aa87828157002405481450da203740d583e5015a02aa07dc145073e0a3c0f640ad80720662055c009015205140528207008617d43c386d10ef21d2c06e81ab01f210141cf849301ee0164308837d06ea17a43a086c504c24b9401f80ab01f64c84056867505320cc40f840fb80ce018c13740ab8356019c03193d32086366a054c395014a081c0219243015203e41038043001202ac1038d0b008502ae1cf80b100c600546cb809f073e018c055803f0e8d02ae031839f1b2e0fdc703833b07ca0e542fa8405085603dc365808500c6019c6fc82651bfa0a3c06f84f1015616d4222864b0de102ae03180671bf201642b9853d04c208246fb40a981f202a41ca8021002a02ac1b885670ab61e84219887d06fa231a055c08f08560ff2054c00901f2010c05280d300720e7c0338063015202ac1f293a71bf209941308dfd1bee0a3c07d82830dde16d497f40fb873e018c0338df901a601649e280a7814e1d1a055c3950152008400480f90086029401c80f7002a0dc4294807f073e019c03193a71bf214e41328df71bfa08141478283045619f48ef932106ee08fa054c0a51b4e002407c8043014a008406080a907b603e41cf80630012023c2158511097e13649cf87b081530e7c03180671bf2034c01c808f085601641f2851104ca37f41308df7014e0c6427740a7840a0a3c3778fb90c6a04a417940a581f200240218207014e029405480ab080a10ac0bd806700c603ec09a8df91c5a1b44042823704df0994711423780c6019c0bd8df90356050c07b8237026609bc32982911c4219e471381ef032e0c346f5423780c6019c0bd8df90286030405e848b1c6608dc14882931c4e38d42ff84ad09d908de0d580f700ce018c02c838703e207bc19781971c4e0c0c6f540fb840e12b407d41ed81ba06ac20280f700c6016415d86df079234620c5c61f0bdd03ee07d8207008605ec05380631a1d03ee00480f90086081c05380a5015202ac1ca8021002a1b4443b837d0916229407d83e508660dc42aa88a681f703e40048043040e029c05280a90156124c3688011115617a43a086c50eb203740d5840508560d4c0a180f700b221ac36588a30dca03ec05693d30e1d03ee031828f1a2502b606e81ab080a0e1c8f481f105b20cc2055c39502f6050c0318021002a03ec1b884ad07ca02ac05681ed1cfa38240c580db1ead08261029290831703dc0318f5703560cec205808500b2062a0f6c395028605ec07d8021002a12b405580ad06e20f9407b806300b236ec6d481ed1b2d02b603380631c5e36ec6cd40ab802a0e54010837107ca03dc0338063007202ac0568df8815700e40478015072a00841b883e501ee030405e80b100c601640558e091c0e119c205833b0b6a08dc1328dfd26320af40dc81b1036e38346f48e0109da08242ff871f2742383a11bc28f053637f42e28e0e81f705ec0a180f700ce018c02c80fb00fe00e42068e7d1c5e3824205833b03560674067811b0c32191c327860b046e1c8a206c39506d21b721fcc38908160cec31886c707910826031805904120c346fd42bd80b202ac01c808f00fe03dc03191e905760b6431982091c02025c6fd830d273d02ae01c807f01ee06ac06780ab071103ee0bd814301ee0e54033806300b203ec6dd86dd1b52365c6cd83e503db0214205833b035609946cf80db03170a3c32582ba81f7018c6d580b1002a0da404f40a9814a029c103804302f6050c00480f9072a030405880630042005405481ed06e20f6c25680fb0316027c6d540fb81f20af44358869091603ea15ec431086621dc453837d0aaa22920c5c03901ee38240d5819d0236191c32786630e86062c74184bf1be507b637281ec815718d43198653057604cc05583750c5907b605283f7072a081c05480a7008605ec03181ed00fe36ac6cb86d1095a1d620f6c0a507ee0f941ca82070152029c021817b01f2002403181ed1c1237f46cb840501be0af40dc81b11c1a37a418cc4bf09790af601c806300ce37e414780590e8a0a0c3a341ed814a0fdc1f28395040e02a4053804302f6050c00480f701f202f4033806300b200740d581ed1b56366c6cf840501ba1b4414786fb070e122c0f78daf273e12fc0ca41ed8356029c0a1800901ee03e4033806300b200e40ce80cf081a066431986d1057638bc1478e4881530fcc36e40a5814e081c021817b0286002407b80f9072a0304058806700c6016437282bd0c721a3405481ed035612b423083e507ea02947148e431b4a0a3c06d819d081a18cc15d40a5872a0304058846107ea0f940d580f700c6016419c8041063202ac0528413057618cc1c493871b610c6606080b108c20fd40d5806700c6016418c8d9b1b3e0a3c06d861906064e7a18cc0c1016211841f281ab00ce018c02c819d019e18b430c8e2305264e1c71a41ed815203dc1ca806700c600546fc8e031bfa0a3c02081ed0a0638340dc8411091609bc98c83f525d907b603180c1016211849c383f51c1e104c18186e2815303dc1ca806300b207b419c8719015602a405284130822)) (q (ReplayFast.packedGroup 6 0x612277c1e1126113568dd82d489a300243cc44bd85d61792234c1e5034111860f488e0888b079428092f70341109e2ec8604881b07945f343f98a66175a1e4c1bf03f90ec615485ae8757002442a438980aa4a52002c0d900090e1e1ab935e867706dc32a41898ba6062218cc03b0ddd0af615093168577039401942a583a2479a14ac1c524ed04360e5810c852715dc8d9428f87be0f74235826f86821202001c53f0005090e8dd82d0847f10d427c423782221202114c0ff0901082e11282888413089410d42078952142a0fcc08300fe089414481f1a6a21a520f6c2c505d906d625585f6833312a49794189a3660c420c2c5bf261a17ba0afc5d505e1054e09f926f030903ee07380a081f3108c15485790b59000e001860c81c3081414c823c819f11ac26140ab8bae0d0c054c521005d029e881925b220d02962a68426812b084c152406d8a460f4c2be40438416093a020c5a9018e16aa019c04f0139002e9b685ea80130304058806700ca0e5400480f900860294020800b074200cc1cd839f1fd640548108dbb04ca3ad47fc80cd00da11849c383e5204e14fc1308fe30dde18dc070406d80ca010405280f90012010c00583a1073e40841cd901504ca3fe46dd8eb5006601b481285071faa06740a881890b1a0c0c806406d8996143c05e80b103ee0194033800b07423fac1cd9015073e40841328ff9051e36ec75a80cd022236cc80f840b010a01640a191ff0c4e1c240da92e7097a3f02005c06500c604446f1839d073237846ed8dbb1b26002c0368de5090a019403181f91bc501b603280631bc60444283817f1b9e054c0ce875e8017387c242800a8083029c052804301f200241ca80c1016201940318e9f00da0d4c1cd8041102e11849c38de70826410c031806500ce374c1328dd7051e373c06d83e501f601646c983ff033a1cec0558dcd09a212f425f8de480db010c0538e9f00ca018c05280f900120e5406080b100da373c6ed80951bc211846dd83e507e6364c6ef803907f1025603180a500ca02548218d92812b1e7c004406d9d3e01940888033073e01b41308fe11fa64e6406a92250c5218cc0548065012a410c7594095833a0252036c03300ca0e5406080b100ce119c2308d910b6a0f940678dbb00da3f1c750826504c203347e48fc505060a3c97f86ee80db0e546dd80c1016211841f2826504c24e1c0af815101aa00cc033806500da189c31491df0c660e2475283ab1d71057e0a8803300ce01947518fd90f363f72067c0c10162119c2da80651b22019c7e78fe701aa054413293871fe6405c14791ff0a7e189c31791df0d4247ec3978fef06024022053c0a5008603e400480a7019e140c284806502be06640d481ad035e3f0c181900e833301947eb81b503763eec1818fcc82bf0e6c01985030a120194033805902be3f3c7e38fd71b7609942088ea11f9201fc066828f0c7a1c24319861b0c4e01b41308fc5040a0a0c04a81170451057e1cd8503072a019406a815102be06640f690431d5907b6032806700b236ec1f98ea51d6e3ac41328411010a1ccc754419980ca00549768e9d1d59057e0a880d5006613c40ce8726819f019403180a5208618e46c9806500c6029405380f9008614242818de509a210446e780090072033c0ce80ab80c601940338dd300b209946eb828f0c7a18cc04a82611ba1029e05280a701f201940318de1008617d425682651bae019c6e982611ba2081407d80df080a124c8218d9305061f643b080ab0f8104d631a8681045503ee0328063010602046ea83071b9902ae1be93850bd21cd439f86f50cbe05740d7848e815309947fb40a7814a019407c839f1a8d029607c8069040e029c054839b073e03ec05280ab1f3a141409a8f548157010c07c80a907360e7c05380fb00ce434c004814700b218ac0af40a5840e03e40548009028e02941ca80aa81f7081c0218d91014a0024054814701f2081c1ca80ab014a002405481470e9603e41cd8033014e081c07b804300ce0164278850301f6035409a90d70c5619243204135801202a40a380f9014a1a7a07dc06700b2421c82c81b90822122c132882720cd02a605380a5040e002402180f9022202a40a2924500c6120423580fb1b0a141409a83970cee39ca09ac50500c619dc74140fb80c6142428186771c1902a6052820701f20e5405480ab815612e2054c0a5040e010c05485f50f0d02a6052874b014e081c24980f9001204441ca80c100d2019c03180210ee64e341ba848b090217a42e685d108d61cf42a986210b0e1e342cc859f0f060f8c2dc85bb08560e5c21982951ce603ec2828e02814f029c0048207008617d405281450f0e0d4c24980f9072a4e342f4873708b6156c295877c814f081c02185f5014a002407c80a90332029c1a98493026a1b4c1d84135840e002407c804301520664053839500ce090c6dd8265026a18442818e9d09160f94830906f1db2035c33f4135801203e40218207014a02a40cc80a70bea124c09a41998086081c2fa80a9014a124c07c80091b2209840cc814703da04d609a84691a7507b60a3874b006603dc03385050c220dd424590e7216a4c8431391ff04ca448a0ccc043040e36442fa80a906a6029424980f900c60ec436c873d274e1414741848b0d9904d624985010ef1029e1ca81110182) (ReplayFast.packedGroup 6 0x128449e4dcd897235fa4adc95b093e129c5ff495b9282126c4ad4dcb85960b340174dc98a3608726e2d0690fb1370e21c91869b83125c252895e8ddf1bbc1ff4dbf87fe36e607384669b4f0adc1984d91853e09ea68cc5d50b9a338e19182ee985b0da459bc34107b92386165851b0bad234e2b48ccc91a3125c2508c06907310d42188c108e8b10d42188c2c8def1d048c5469582224d0a30dc61b0d29061615b81848c170794305469f856e1832347c5870b750fb621a809307d919de15b85ba8157177c055464b8126349a31bc6a50ded0f8610f91f287bf124c9a1438785d20c42114c2291a3208a41c3856d19890e1e31b822907be108c1c38607062636445e3438787c2159c0168341069a006c0158677078e11ec13784b1070d18de1148b190ace08a42b6864b1b7233146558cb50c6e17a439b86a50f662a52325c229198d18de249849709421acc600445983ca13ea114c46b045218dc25592f10a1611ec38f84590ace36ba31bc22908d6130c0c887471b4e114c288850b092612b40fb80e308020d4c1b48637167e002c597463791a217a439b845b0d4a18dc50b8839134118de22288390c334cdc4814445a66e25f219ec1e1034108a62b6846b0986061c1148b3f15ba26e45928567165e17ac005873706a61a7a114c229067a159c23584c3030e11146778c6b144a2f8c6708ab1044a36a4169866a888b18642228a1726622682222c46b0986061c222811125ce0a3c240849308460d4c303864b0e8918666689331153d0cf6683846b0986061c1148ce3067a124c24b92e7022227dc222c24308d206945d4809314b50cf61148ce3144e11ac261818717ca31b495b8da9156508a623584c3032202341e68229075618dc19e936b114a161c2ce83070192159c2228b3f15de2cdc4708b0e888b11ac261822925de0f940c3844506a60fdc30c88d106ea1a3a468ccef104e2ac2347c6190bd21cdc39f87410d4a1c1c36282d10e8a2344088811925ce1a3c25c48d18016285a3a2c00b17ad1a3e33480cb03ca4acc8e084fb066a140414881bb080e0acc03a80f302f61a3c3e887448d1f09fc6b6461999c2002c6684445819616d4240847b0802044424984b9240e03940bb84450c3228945f18c2f19f232740f2837d20e9186630886190d1e43d483184f721ed11166688a9f044a36fa19ec46b098608a41d583d10e8e0234671844506d600bc5a0820306a611ac2618187078e0cf21bac4970942300219ecbe51a0e289c46988d11862079425085ef0e6e1cf439f87410cd21c1c3628469256613ec28091c1066a044c08c80d30376101c148863d0c1e327c1ba833c888b1d1c23584c30c6e338c114848108f61004025812102ea05cc0bb91a508d6120423d84930222061c5f28a271862079422293ad1bfd36fe6708611164918de23584c304520eac1e68191011a115c06486370b3a229231bc46b09860fcc24081110e3e124c0c38ce317ca341c31b8a269b7712cc9744db98b9a11b494183e28a43178c29085d69b67012c072809c9b4b10c427c4d3b8ace32ea2d7c1e50b5d346668c85111a7603146d242d3a3721c4416982370a5d36c6235847b25ce36be1a08dab80a60dc26d4c0932565092612485210439113e1be812b1ffd08a61b18229089e120402584009b4f36941ee802d0042006c13784ad0dbd369605b84170a22162c285423786a608da6d1c11125cd366e249847c9b2f11ac6cac05500a212026c9c2c50bba175a2ccc59904f536463a58d878566187e30f85ea9b0b0b141884d47a6622a52316c05f0c590e1e6788ce318da0e1c61845998a36166268cc4171a3134ee1f192a9003647e268cc45307bd23861be849b11c1345e0c883270986344e2e6860491c323842f44d0b8de61cd2470c73d0dfe1502453c1d52571229630386010b9a4b0a451c313238d21f606181f690eb114c288486b858248ca434c1e503be245242ac5d90c01209e1129356904b089440ed3550a5d205e1f786ed8dda14ba3f4c42b0b0e17223e0c04d01451ece11282ce8f43024c1f7479f8b9a130a3cdc56d1a0d1e0e9b685e88ee3105c2854761869e149a3acd39d0d791d5e10f82ce8e97105c21185c88e8f11cc0c984c2870f10c41c34743882e0f7239dc3230e671784302472f858a4c02393c009109d1c8e95986690d791c7e1f9841708f611b423583e28e3302dc1f1470f83ca077c4b746fb9956125c63d46118c2217a2378c43920f11bbe1f18417080109be046802f024209ba372c11d246d13be27789cc8dc7079447546df811a11ec23e834124711a0607f812084530d8c11486808dbb0794369c4390a011b46250849b19091b3600488628d8f002442e46a78012208a340c3630d011a7e334868d8902044423446818d66120425881208cff04441684677804219da33ec4530a1519e690e85e88cef03041f14663869e0f8a32bc3230bc2182232ac5df0aa5193e0e381050329192e189858c8c93087c1a9853a8c8303bc23346399b4617ba31bd2b708d118d635382d08c630c4c960462b86264702314c1e5034d186e8dc82d48c33441c83284f7221518469a987368c1b0b4497d83348c17090c0d345af866a16ae90a85ea8b53054c0c14599841a14ea091c123091d16360f292c08aab22ec004856b10b1141e0df80c88a0b00243f441858872))) (q (q (ReplayFast.packedGroup 6 0xacc1354d0d80ca018c6864e0d8bc6019403187e50d4e3436258820123964d0a3aec5e30bd21cdc35285cd1a1a1fb22f1c5e70bc61d7417f8e0d105e1dca706c5e302224d0c3f6475d8bc222022f1c0b1017a07fc32e80c100d2019c03280631e2e178c2f088cb107e13b4405875d0f1a07a40048fd720c242347068679024e0dfc0a380d7171e184278bc65d0bd21cfc38380b1017a07fc78b876b08b21d7a78bc5e705fe007400a8121275d3c16258869525cd3b0e1dd84b89c4b197424b8e249a1b002442284b11a1a19fc23f4e25801221142e680c1016201a403184930d6634349a583c49a1b0024422835306ce21e60058878915f0d4c1b3800b0ef922ae2528f0090ef125c2f4873f0cbe21dc08b87b090ef056c0f087b0909f161c2a1481586a610ac1e247f78bb21de62b886cc8d1710d42b788d48cbb197443b46738ba6172c178465d8cba20547d288ae8cbb197434588ab00ca018c0958779001217ac3fb884f0e6e1a941688111096219ca5c3ce250a7e395232ec009109e19742588b86971f00d49909292970f1a2c32e87791156124c2f487370d4a02f4058806500c61fdc0ff82d11a1a054469f465d8d1622ac5c387f70cba2e360888dec8cbb02f4058806500c619725c3c06500c61a2c4558779093e4e9c7618f9e949701946a1472787761202345c5710e4d0386102868b01c10c6606883188e3b177417d8f1c8d77017c9e0421180ba4ed2007c05d23d1001e0d486ba800b01740034001829600141cf82110e3a003c00092a29033206478b8f1890332e3c40c8f051037176430082af084d20665c38b5f08a62e345c788191036395c26f8b53084e0c4c2158e0114952e3e7918b8716be114c2158b8f171a3ca45b24b87970e17047934f03808e01ea5c3cb87171a2d942158f230b0e3c0c2b88f2b171d3c0e5b28f0307ca10ac23180b50b5a3c8c5c685871e56158c5c74f2b8b724c348c54f27970e3c8c5b2856d171e3c9c281860706262d4c8c587410d8a0ccc0ef89c49e4f3c5c7934b879e5615c4791814310aa137c09f850316ca3c0c1f28f1716b612745c3853d16ca2d6c231839106fa03ac8458e790296406a5c3c563170d3cae5c6842b171e2d947918f29893e17a439e86210b7e2d4c15b8a4a9e07137420e84170c02173478145a78bbe169c3014f239e0a3c8c78b850e9e4f3c142874f25a5b21caa791c4ad12453c7e2ec8f1d896e17da78ccf050a213c5e40d88191e2e3c14300860503860abc78e8b8f1e3e142c78c84b712453c7e07792049e33050c78e8b8f1e2e3c1430281c30c023c6478f80b703ed3c7e15785630b593c7678b8f050c0a070c30082af16a60c4c0ea881b10323c7449181f501921074285849325813c765a981d506661afc39c920a9e333c1478b81d510362064300860525060abc18981c301922d4c077850b09264b042b68b8e9e2f2b1c2ec8b8f0b9a17ac39b86a505a22714088811712463c56256847c9e270c4c788d2bf0bd53c1626c8b6c9e0713045b64f01822e4d0a77fc59b25893bf61e684c09dd70a8c9894ee989b21442773cf951cb6051c8014ee5810e02341ff4ee3811202342634edfa5de4a1c1fd4edd85de094417a451b8a3608bc12382c704393b6e2e985cb05dd3ab675685c89db30b942eb4ed7a75637fc9d88dbc9da70df46524ed186d21002767c36108da1202765d0ed2692425a762c08d1d893b1e27684c4853f0a7c151857e838f071c09d4ec5868200ba6e3cec31eb2371c0a58f3a826703dc0994ec39d86378c0a88fd49d8705140a38e0a9d7f0bc494782ec8b670abc2d94e499c9244441cd91169d733e846ff4eb79bea131a75ac43107e1256e2f18ea50bad24f649e895a9d670bc4758c1090bad3a961638ea49d5f073c0c14ead816a02dc2d94ea5859200ba750ce450916375a72ed0c91cba442c802871b20f93a7621885009d3717541764e99886645ea74bd12f22120cbc83d4e958bba3a52080c1010206175a74ac2c905d93a462ad91909d1f2c042188af09d1b2a04531849d11f93a2e23883dc9d132c4424d8af09d0b328c24d8c349d072e8c24d8bbe87970ff495483cb234539fe618849b193d257e253895e9bb7404c6ed839f202139f65cb8b490256249a2aec55d26c539ee10f826a9ceb0cfc1c74e738256400a735c12b06fa1242347c2b7044a1ecc92f86a9062618843474e678d360a2a730c3250b3a180a72bc455088e032228fc12b1a8502a628f80a89c9f0d7c2404e4d83d204ac7e54e478d261af2720c4cb0b0e182271cc357001538d68bf82d08c6f0b4431b848e9c670c4c8df4e2d8db61c52713c6bd1b69186e112861b05111a6e34d87169c47461c710d2f90e51387e0f4863a9c2f0adc398c7310b7d380615b91871c020cc2347c68f23791d663ac91c28cb71a9432d4e1588622e72707c34b0725381e3828e038c42461a6eacdd5098d380631086c09bfb4c8c07880c7058537ee084813c9bf3177c3014df7a5621cac2dc4df588420f726f9c42b099613e26f8c4cb0c0937be0f483349bd70adc30f4de988360f341fd4de780121dba139c4391219007e00f821d04e603226f2c13b05d5378628d822f0a75377e21a843915c9375621084ec9ba33744486849915cd374625184951221373e6e78915093e2c226e7c4a5092e244249ec4a5092e) (ReplayFast.packedGroup 6 0x3c942df403b80760a0c09a83188ee34ecc0ab814b20051dbe3b7815702963fe23b7cdd7029a392a3b5c02902411da67fc8dd707423fd23b2c10102411d7e1a2837082c706b47de406f81fa058a018c03100dd1d7605980c508c51d5620b8b368ea70f1c260475194de024c5fc474d8126241a366c0170d991d2e0e7813e8df3020c0408eba8d9b00ac1b840978076025a35dd0c305b244aa0e3ca0d11d207a44e74105820a071a35ac0472355107e09f813d0166005c03d4347883e0d1c1c946b38d662f5449c81e113a91ace3598a1303be25e2359c1e903ca23c2345c05d00be0b7a33fc3d5098d191e26c84c28c4f260c2568cd68bc7135c3b884c080870ab4021405580aa08ca1a7c5d10986131c1a78df48b2b10841ed44f58b724d64295448d8e9616542be43b187b213021c0c0551d890c6e0df808901de47ba171c05b245507761fa80fa83b715e41d8409981ce105c1fa809f00360f6a01cc5170afd00762c9857e802b0acc73d40118966466a003c059000e1fb4008887f0c8e19743b984a500710046171800780b2001c32e806900ca005400e81db0022132c30093a701324e9c00880090cba178c27b81dd025615c43b741dd80ca4ee481041db8cba07740ed865d002a04ac0ee801d05ae02f405881ff05fe1dac83d81e50ebd079e86382d9225d077624b84990f0d076e00e801505ae019417f9002803b005402c801d03b604ac003801109961814189865d00120b7435886bf095e470c41141db801212bc3b7401d892612e400e87650f0e0eec6db9342803b007400a41bd862637c2093c4cb09f50076095849305ae002432e80bd0162019c032806303fe0bfc9d78fcb1bb23f9423c81e903b6079c7fe883b006e4c9414c831b24521ad200ac00900b2197405e80b100ce01940318015099600440ff801d092613d40ee87e30ea60bfc407881f275e4e3c0f4918b022211e47e58dff20ae06f43089073024e0e020eecfa500b1007624684991f4a0bfc40781e920f5005602c84f50cba00540f48fa5101d00560ee80b1017a07fc02c84f5002a002400e848b271e189c323cfa505fd189e25793a8803b02c405e81ff00ca34fa00ac65d093202f4058806500c6007400a81ff0242371a2f1c06900ca3f54245908a89eb123402c41dd80b20774246cfa50ed10776008805903ba110e7d2881e83bb06bc32e84990bd21cdc35280bd016207fc33f81dc87030ce45c741af9f4a1f8a02cc80b035e01641c08443091a0bdc410448d80b206bc0038443092619742f487410d8a019c03288210f1a20fc8e183132725110e02c81af11020024431844309621e32221c65d025621da1c0c4930bd21cdc352806700ca018c41f82cf2686087c088882f0f1a05f40ea8f170cf10b8e00493b683bb01949d181dd1eb6052c79e41dd828e05447eb41af80b2236c25786cc80b30164973889c80b3007400a880b00b2048444081af02220bf49a188da835f19740348065092e126446d878d002205c404cc487090a13d47e8405991021974032806300b212643c682010305016644080c1017a13b402c806900ca40148a68489228100861218468800f00842ec889d000e124c97382010042001c249806500c6007400a812105fa060a010c0071c4a19743d688090cba001c24985cd00d20194031820110fe125424c885d0d661e1c438817f02220b4434586ab0e0e13f424384851fa1001e05e80b1000e02640d781dd03fa004432e80210bc2207c03387ad09f61c0c38586f90d8a123c19982d91aa1077600380990022236a0d7c0070132004443f4099800e026443f85d91101026600380210cba02f405880650fee236c2f0881f01321e1c0ff82ff1c9902663fb80070cba019404c848b035e1eb41008fd4835f12c43634099800e1b1c32e806909621eb4100908a80b301a4032913f0916400a010c83b0bb220fa003c00700421dac3f285e7107e178417f80398d2a20ba010c0070fca20ac78286a6800f197404c81e50f3a026432e81e903ca1d7c32e8007099a008404c81af03d207ac0f281dd268604442f487370d4a0b3c01f84f703aa19a401c87350d5e0024034806500c601640be817f0f621e642ef87a505c601a403182db264a1aec24583bd1ced0b8e19783150e12189c03882651d4107763ca85e10f61026600380210cba17a43a086c506660cd414881bb0e6e19a401c873f0e0e002403180590a02101c06f87090c4e18e49a1803f00e2343c68a8e9f1a3900e695a874c8043001c265865d0b9a01643a881dd0a0a1f8c1ca85ed0e6e1cfc3a086690e0e1b1440587ed099e13343f882e306260c543c881e50a0219e406f863d0c661e7c0c392b308d200e4260802107ca110c6da80988043030401087eb07ba10d491e880285c747043c841dd8bc2202a003c5e3018202f400385e109da20fc16b85e90e821b14033806500c60774199833103aa0acc72e82e3219a39a438d900e83bb019c032831302370bdc1754007800e177c004856510c5001e32e85e90e7e1c1c70684590eba1cd437a86af0e6e1a9400485e302863434282881110a61d5416793430702001c08d81bd8e821b1439f870703d613fc06f8334800f07740978317000e06f21c0c0f7091d046e01f80590236191c246838106fe4e22686c65d0bd21cfc3838e0d08b21e4468685e29e2f)) (q (ReplayFast.packedGroup 6 0x381c28048a785f62b1c0fd89b91a32246c57784af114e17da48dc56d167a2b7417d8b251372079448d84390a021c143108a3a9a3317d456e82fb164a246c7634ac789662d0417e919a92372c3c5a082fb164a126448d82fd158d2cbe0958dbc9477461c51d4ac785f62c94249849723362cfa534c2fd1e3d229e2ec8b40900312ac23e47ff82761c740a0410989561ffc38e813b01fa042423e47ffa6e649bc23e440586ba11ea17dc2fb08091eee98785ea8a2b145496e4631a5e6152c9644405968218c420284ab167d101631887bb085614440ea8493080a2cf42f487410d8a2b746da8a3a8f7718c424987bb158e178430085870bd21cf431088008f7718c43dd85870ffd200620285b916791ffe2028b3d092637da3ddc6310926181c2f487350d5e1eec256891a8f7738cc587463195ba142c21584050c62142c28787730ffe200442787bb10aa2cfa3ddc5ab0f75213e20e862e8f77229c28746cf893e39ca318cb3d084e181c59f85871e49101617d8b41080a18c459f88550b82142a318c40505f62d042b78aef15ba143c28581d5161e126c2e086310c0d10163678aff0ade2bbc3dd835708091eee2558b3f00161012367c2fb10ea114c11487a507fa1a8e02791f8880b159c59742fb9682136458c42df9dd645b216dc77308c6142a13fcdd71ca1052e83f90070296397a02dc07f00b6033479b423989c6131426081c90b9a1822108c4c5098217342e88609061a16120acc5830afa04b615485b081b73c9c13f8ea6800b28c40888e3505f6290c2b18a690ad2299c2b68a6d146204443dd87bf000a0b7c16e823b0626293c18b82d1267e29c435486a30d56089c21391bd0dfa1bfc31086f50cbe132c2c3852b0a8216ec2dc82b9065e101406c863f02b21b3c47b927305fa46dc8cd400585f6290c08882db149e158c53482d90ad2299c2b68a6d14621eec3df82d1267e1aa435282270dfa1bfc31086bd0a560ccc1988a7101b606ac00285870a7e21545308563025649a447b82fd1af5001611c823b0a8216e419c840504221a24096800485b70bec521856314d2044451882db06260b4453886a9237a1bfc427465b8256196a671c27904390bee17d8a7091e312ac9b242fb99c628c417d85630bba04040888a6905a20be435486ff064646f479c858711e20baa17dc2fb2336059467182c50bba34642eb4ce38bba174c79d82fb14e2466c0b28ce29e770be479d832314e13cee2e985dd05de03f45388f39a43e109a155c2ab049d3cd60fd8ed68b6f161c2db934f0c113c9679285b890db08944364f339d46174433f4f31986e307c24b8c069e5f49342c14f2d877a117a795c49f1089000620280009e53055429391b500320482750c5171d463a6c9b0820d009a3a822d2c5df09ba16943004f27811e09fc7ed82831fd921f605a887c9e47038c0504f198bbe181232dc11702b6196c168434b86960e3a733c6e90e224d8a44ec89d161138de2928ea282eb05d471b452d9cce14b278bc4350b713c162c986029e07165c9384ee786d612026dec5ef02b6197c39f41558056006c090414f9dce053c79881551bb1053e0a781491b793bae68583a51cf13b6628e85170ae53b1e0f28d588ebf4b5c3af857c90ef397443b80c885031dc41404ebb86c6120a759c58700713ac69b0835f1d5300bc29282791d470f542c14ea1813a02d407391b104f53a7e1fd83ff0cf7039c04e462f855e4c522e2c2a30b8a0b0a210c0410b62108c2c141318262476c91242418a9a4c42115c3f308c500d61028035084208ac33d862e80e3090401a80709d37145c29d4e7181e239c2749c09506213a0630085cb0af939ee204829d0c7d0b2616481091db139c61519204800b00141c14e69803601ea3aac3b70f19036606c82e2847b041c7584071a3b201c2006c00d0479108606c807085db1084176454b87e61d522a3c54b0a8d342e6858e71073e458a685c39707363a022a2c5eb1a1615120cbc1971d250a0683d8dff029e3f2a13fc27f050209f4754427f9d4609fc7ee47a78f4e394a007c0f7001d397626e9282826f04dc0874e4d83e6143a275c4eb0172032271bc0eb1e05389621a85009c270da47724e1189524b82706c4a908f902e605d80b9011a02247634df5850209fc7b14df181260fc26ebd07102963fea6cfc1df022e3d226ccc0bb01724cac25584e69aa335446eb8d9904fa367a6ebc27f0502384a6e3c08b01120c8c6c24db7811a022c2c14d519b3a38441418e36807b0da401e92dc9a1f3f542fa8fca9a1b0f3426b84c0971f022c0469266941b0c3c2eb49d582260b4234dc28b0d3614ba4e7c977086a255a478c2350a8523a61e7857c913b2c4421c8ae68483081412046ed8dda0fc243bc45d10e307d4289483f8a3a15fa25dc59f0afd0d3617385d685db0d3425d83e2839b0bb417881cd1d6604ea417c2b70b760cc42c3934c9057124c10d48239c3a0e84856481180324962407cdcb0bad200e10f918e8fef0da423d47eb88523baa3d8c05b00ba01846ee46e588d60b140c986e48f3b12b4241419b80a611ea0cbc79d0336065a3d6c0ff0206130a3d2c45307f516462c892a68f3b06740cb47998b9a3a6a001c41300051e560d680dd0c891e4602085ad085218123c6c41907211dce28580ef0a1d065e76681971d79066e0cd902a826b) (ReplayFast.packedGroup 6 0x1642f5873708b600242958353035e15bc05e41afa5e6224a05ed2f31091016600385e700b60bfc2da85290bce14f42b986a700b20adc7d287de80b7001c00480bd00b60bf442e405b817a141402d80bd0ace002442893310f79016e00480bd00b6179c0bfc57310c63c941d5405b800e098400480bd10b214143538143018202c403185eb1bda05fc39b873d0e7e044415a86e70c421c1c01e884308c62124973846b26ba124c240865d108a0d4c21a8713047e3c5c1f8840f099e016c68d417f8d4e002403280630bd637b43a081110d8a00f419a884303aa05fc09a84ad086a19720b8c497242102f62b580bd000e0bf40328063096205fc0888171101222fc16886a90dfa14ac44b835325e505c62f5873708b61a9416887fb0a560d4c97987f0817b15bc00380bd016207540bd817103fa4b9c7088f1106a6001c17e88970bd61d0436281af001622ea0d7c6a71b6a002c3e6414f8a5622d202cc06900c6002c40a8134802b0c4c91e4007802a01640a78007095206bc9798774835f1de402c814f0f0e22bc00a4007800e053e0a78015017a02c40328063096207f40c1414f829e06bc10087ec835f018c0328015096a060c0a783df0886292c0d781d50d4e3c4c35d444390160f7e0a78201802a12d45c68f0c829f00543bc806500c612c4786818303aa202443f814f1f4a207c10083130f6d080608886350d4d053e3bc88da817f035406b867880b301640a180150d4e019403181e7029e044405f8ded0d9e1fb205fc06500c6053c088877100ce019405f87e30fda0bac8c58313257d02fe168806700ca1ab435287410d7a462c199881306260baa02cc0bf00b1079e2548006817f1de443f8201088501663bc88db002a019403180bf050212a402c40bf8286005405f80bd0162019c03281ff09520f7c16b832d09a2079c80144d1893e22021efc821017a02c40a18065002a07fc25481d500ce0bac0af831308f60d4c1b383df093e21e21efd2c10d4d0806032851e802b1a9c28282010ef21b1c00483df0cba13449cd93bb00291346004806900ca018c0c1849309a221140f292111f96122c83a43df80ca018c1ef8de7095a060a1efc8310222019403183df0501080605e80b103ee20ec78684ad040120ee08887790d8e37b4282483180ca018c0be8ed71bcd00562f487370d4a019c03182cf002a19e23dbcd430d771edc03480670d760b6424490c68f6f01943db8ffb091244ba3dbc06900ce01943db47798ef2466c3f2c4b30956001a3dbc6bb20151a9e353883b0fca15ac418918f044a1eda41dc57110753c9603480670a3a167c32a4f1f90de174496a4f0d80c601940c044eb8892115c2754efb8e9648ec213450786463c12069c0890a0d03460688f0d01be3bea068c0d101a6441a760c07f010a3b02788c4a909053bae8c484809d8f3f2c7fd832f1fe112162428ffe9cef11cc238802e9ad7070c0fe4d658a2607142854d1d8c0a143c35a850a836311742e440359b1e35ac68e8d65086600d20d4caeb1bda30720b1c163036206ac0db902c82c7058c0d481b31f99058e0b18fba9ce706541884e6f832611cc0874e6d816603142334df38a4614944274a61a36237cc96a4a4384524b22518ca6111ee290c518865b132d38d629183d90b0937d66fa8d1e8fd7180c3f586049c5b03c42334e07927a307424c89489bef020c03f8ef289ab13540d34dd7927a258460284a3191100ce1fe803307f51fa62158ee88e1b178426c86048de71fdc2e892dc8db70df438687150de61b6c2a087e922f536f62588eba9a3312c497a4d178d4a13ea685c2f913810c6618c91f50d09311630287070996116259fc59f254d13ee38086bd03d2470c0de84fa967b145c2eb436586ca3a6a592c42307b52c663b981f70a1d2c3e59089b703ca2b6237cc6e317a2283c0ef8972881b33942068a288daf238c4e381e913b518262f182da88ff4dbc2604373830e4b6a052c2cb014a1754034884f1b9611fc2ea80a500a611f2052c2cb01490c2637386d6814b01a4258838b0176213c8d2842525920e3c0529261096612b424985cf06e61be41848609182a333466385d50b22332c24083531f36174e21c843318890c2625880a5234a174c58783090b092c3e25891a5071610949648cc709620e2c212838f014a4da2427c11d023e00ba37cc5d50df23b9c6e546f988f20fea35ac0ef109d17160e2927c877f03c42e240cd82c21ad2018c0cd0061076e21181da82eb0efc0ba462d80fe1be200fc2cb003d05160a2862c95ff138c68b4521858e1482577c33f0692120256ed1a524b60ff2343c0e32555194e090805325e500363298687001a4a5a115c417045526e625f91a282bf17340af42df85be342c1d0839d073239ba16fc2df13720e9c1d18e76937345741d48e6c85bf0b7c8af45f18be244f2499c4ab0a150d2e2e585d306951b8e37181e103d22742371c6e3126508de2f7873708b64d0c11b852a914f129496991cc85f72d0417d8b2515ba229c59f89b9161e125c90884cb0d1a2cf458c82291e220c4c963860493732b7417d8b2503ca26e2563c4b125c118ee0f2863a8d1b2c3c4538b3f05f62c9424b85e90e6e1cfc334870713720bec59288a7167e125c56e81e508b21404265843508722c640678aff15de11ac0c383630d1928ee71691829237))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c6178c0118324b2c39f842f0e0e0da45fa89df03ca116428084cb14861d12004d32b08d60022217cc21012e11ac002848103530d4c9b6400980061cdc22d848106a614ac6108ecf06de14cc4074005835217646dd809703520c9c2ec8111085e124c23c81fb00120144025817f1d364d840028443091a2b3c4e38b9b173a2e5404981e1087d123624689ad15ca024c0ef8d24891b0b4435284fb13b6305c5f8809303be10fe11284d48013025c0d4832703f610bc24985d9022211ac21f85d70242064c3a380fd098e132c0bf85170af619fc188800506260c8c0048443924e238c4a1893b12822434049822503ca1352004c44316922b3c0048b968887110c55d8ae7135a04ac27f44438eb22ffc0048b5882ff2e7c4a28c1902fe0bea21fc2cd024110be04b846b08f6014c0d483270bb210bc21f84c70326194a21fc00308d611ec995834107aa372c59e8db0885f07ec4a28c01183210bc24c8d58864f1764255840e8353044404b846b035210fc8d2832709b2191c57f873b020a2c6424982ff1af636046a1848b180a4d0c57343278006025c995846b035212e423d8053087e0d046e582b503f6356436b842f07aa36c428b85d70bc2492c6a483271cf910fe0d4809708d64b2426384d9032612e4329443780064932217c6e3183106a604b811f0352000c23584d9095a1dcc323840f0bc611ec964850b0dbe172c31883f308c609e400e41a98006025c9958111085e37cc23581a9098e0c1c2c141a98006025c9958111085e37cc08f846b07aa0f644278dcb04f2175c00e857f0bf2117c8c9822f1bc2087423c8259035235fc6c084f31af910be17d8c2f1832300424b9342881f000c26c932d1a3a07ba1efcd812592122c8d28d7a87572e34973432783ca077c4a0428788d6175a0f7c4d90c0106c615b8d70828310d427a4097981e025c60881b1028230245cc83270d7e1c0c14382b30b9210ac0f78313065e4d3c91e41ef864e1afc0a08c09173207bc1994327812e304439c85eb08850a1e0a08c09173207bc19a409797320f7c5318097173206c48de831306621af460782870a2e302c4368ae8850f025c0d88c0f237a0c042bf40978b6a06c40a08c091732303c425884718260eac2f587370e7a1d0434986210d8a3b6453182b7230e36d41988839085e10fc0d681e5053a18f42bf863304da0a1404b82868363303c2c98c110b0e050460481b1173107be0f289d88363298c4ec81e5035d01a603486768283303c20785d9182605042c38593075630420a0c40f0b96303c0a082770afd05060018c0f081e172c5318b990bb2304c2f08b570bbe30345fe84f11096211c426848d064e181c26f80c9019606c415b8deb075617ac09a829d062e162439b87410c8a1c2434986c50d0619d419a844107ca15f42bf937f07b609b401582870282024c1f48d45025607ba0d8c003091a2134193860709be032460882c103610c9e001848d081e298c5cc85d91826213418983271bd6032421b8c10891b303c20785cb14c62e642ec8c13016e137430383131bd63044246857d13b20f3c1328bef014213460498d2a881f303c267840f09ba49ea267c3250b46180a207cb99099e3044282840f0b0e075453181af835e36d2207c40f1826133c6088b99237a2ff4189832316ae298c15b84d08a0b103c60988f114d22ff45ab8b99127e04ac255850f13b21d2c27fc1df1a7d13465cc83310d7e1ac48df8a69127d133e20784438ada304a207c0031732303c426840f1822164c7828313064e032421bcd870361103e5cc85eb0e821b141d585870c060c4c19883df856e298a1d5c5eb0e7a18845cc867714c50ad67038dd6851709b4759423d8b3e4da2100c4d90a1d079e3a592fd019d06be36086210ced05fe68b82d0829f188c2804131928213644a540d7837e07da060c35f08f502f606b8130816308f409d40718736434a034c2251c41019e24f8b2e80cb1a9499b4063a27e431c29f914e80b710dc34440598736422201ac093051500260958636800f1c4433540038006001c02d81e6800f001c02d80030fca0bfc0048fa510c5000e00486a7006a0164060800310a602f4058842b026a0adc3de40038d4e001c004803500b2030402d857104c215943c088c9016210ac43d918b093e04d439e873f056a0ae431087070b72000c0bf814f1195000e034806500c6000c73c848b1bc5000e034806700ca000c86e901b215e04ac038400380ce0194001848b1fd505fe034806700c63a1c874800322e1053e215805b0f021a9c265814f0cba1364446414f83d213fa060c8590aca231a05ec5630aca2172058c009006a02c42ad856b10a502c6034806301620f141a985eb0e6e116c01a8565029d02c62f38059001205fa02cc0350012157c2b78852806b016401a805b000e1a9c034806500c602c40608787117e15bc13288d50fb2371405e40c18ae202c205ec1af0ede1cc435e842b08b64b3c1e240b180b20024428850526ae08943de4059806a15ac2b486c6806b016405e85550402001c004885100b6379c06080b104ca098437984631e56002442886f3108617ac3a086c500b6379c0d7806700c600d2100c05900b608042b5877c840315ac02c80bd0aaa001c2f587410d8a09943e681af8d4e019403182b70ede36d205ec059001215bc2b3885080b3) (ReplayFast.packedGroup 6 0x2fc53880a3012634b410d83d707b212fc6e58d2306222e8c0d9838b04f209dc0ed82b71a5e00bc69a8d2901ea104c14e82c3031a032c332421b88d6499c18384c6817f00145fd8c1508d6001c618851700a630d44338747098200c41eb89e304f200e453880a31746024c15b8e911a51014e1b793710901001e0028c1508d630c44338c2700a64b5433f81870326278c538817f011e001c05f843700963b9a0bfc0031d620dac9b04053800a30d45fd8053183e117c21a800517f6305423589e314e2024c698815d814605169ad804b0901014e001800517f630542358867028a136c60389e314e2024c0ae84ab25e204246d8847b098e20449ad8053032634cc690802f09120cfc697415d800a2fec60a89e314e2024c613846b186e001c0c384c715ea36c4112882a800f001460a846b02ba124c973847b02220d4c0d280070a5505760028c370436089457a4145800a305423584c11b62278c24984ad0956252c61b8f0115e904c6051935b009a3a6a05fc67f07aa160c4378277141a10a42ed85b08043000c0028c351862305443380bf0042307c09881d108d605045fd845f02ba10d428b814525ce11ec02983611b96175c2ed84ed24c60f5c96b414182820c3433f415d800a3054235813103a2008460f80bf186a2fec22f8435028a36c4973847b098e04441a989e3030e475c5384145800a307c259894b13c648fc0f08d5682830f5475185810a3a498a098c005182a0c0c067412383ca246a08cd2d50ba20292010c0bf000a30c460a8867004211ac25592f108f6014c08c81b10682131c185830d068638d42ed92628233145c6c982a5060200e2010c005182a02fc618846b0956008205fc005017e3cc408c80bf000a30dc60a84f1180e127c0988005182a4d7457a81111bda30da08cc0bf000a3cc405f8493000a30c460a846b004102fe0028c37062602fc60f89e30b1a2e8a08ac08f04da4aea05fc005186e305457a846b13c63c044a586951e2902961ea8ea3061a131204bc593114900c60018e77076200ba010d2d50c11002626c85d10b9613042ba81ee800b025c23580310012005c0108aff027600141918d9305f23b6a002c09700422bfc2358005090200241b7804f00624bc40fd80170276365c024836b25ce124c0a280a50bea3b5a052c92711c6243405289428043025c002803125ce12e404b80090062365c235800509020dbc02492e709261364323873b020a0bfc0a28d391a86357468a814706e10026001809708d60014240932b004204647678dcb001230bc2ec83f8801300c44a28b9f10ae025c00292e709264d042f486610c4a1cd400486f50bc22d6c60089df025646fc18b81df02b6123c248815d062a045420880bf05c504660188945012e0014973849305f6048c08c85d902fe045c4ef4119812e001497384930231048e04b800525ce124c2558119985e10bc2f44021800600c404b846b000a1204973932b0232008428b8ecf1b96175c73a85e10bb212e427884d90c8e4b2457f8105060e0c0c1eb82ff007235b46bd8d771a8636042d18083052e01840dd83df08220324065822c8043025c235932b000a120408c803106a64b9c24981b1005a0cdc1af834115de0d149ad92c9098e1364082818703f612e42ec8d93099e283412792790b0a117c2c380550282051418783710246089408b8b9d0042305a091c12315d90dc6486822512850c3e4d6822513b9051652788f71462077c4cb41419a6e349c6b08d5f1ab6358c6a78d4108160f9c0a2412395d62b940a08af0814b08946cf8d27012624ea018c09708d60014240932b087e00c405281230363000c1b8867f03263aa2091c09708d64cac0028481087e029408c803125ce12cc1af83410ae6164c3af41198006177c28e859f0bae0b2c1668dcb1d8a38d418784c6814b00c404b800525ce12cc235848106d6365c02780a517f22bcc6128a6f044a349c04989e0814b025c2358005090200c41a992e7092602943c18b9c814b025c2358005090210fc1b5801b024600c497384b3092604645338bf30bd21cdc3a086e70d8a02942b981b10b9627743158f04836300c421f809708d6001424083530b2615f44ee83c70f410296018843f012e4cac23585df0a3a167c2eb80a50caa157c12c82570362308a08cc097000a11ac240835302324b9a0b4c4370bad048e002809708d63c540188c1725ce12cc60e848106a6046624987828063001404b846b1e2a4b9c2598493024600c42f68c1c8063048c04b800525ce124c2f48003012e4cac00292e7096610fc767846b09020dbc28b8dcb0bae110c2ef8e7506d2050c5d0885f10b6301461489e115e635ec69c81e506fe04640898d5302d205e43438e6f1a2a34ac0178031040647aa091c48d02462e5a246c09726560014973843f1d9e11ac240836f08860da478a848d13b62fc49ad84d114c912363a086c50e7e1c1c04b800508d610fc240836925ce124c09189d717da47040f2845906263894265923d1805048e00187350dea025c995846b000a12041b78ecf1b9610fc9738493091a09e401787471cde132c091448d8006025c995800525ce10fc767846b09020dbc28b8dcb0bae1784221857f0bf21e7c97e83df1a85110e0018dcb0a2e05b4737802f04f208bc12c821c887f001404b846b1e2a4b9c25984930902)) (q (ReplayFast.packedGroup 6 0xdd66f6811126624d7454a405b888a1e9417d8ded022217ac3a086c500b60dd450b8aa519a207946da8ced191e32d43af817086eb17ac39a86af0d161cfc38393310fa62a7c4d081e51b7a29ac1ba86d30859016e3d2805b08891e965eb8a5b26620bea266c1e506ea04be74e800481571ea44fb8a0f144e280c23592e31d9e2b1c1a9836f0c4a0dfc4ef81930156460c50f405b8bd61cdc35282fb05a2044422d805b18ba14ac1a992e31895016e2f587370d4a0bec16881110e7e1c1c22d87a500b64b8c9738353092612c429580050dbe334202dc5eb0e6e1a944ea82d123e600fc39a86af0d161d04362873f0e0e116c63d8cab196a223c24b812f03ca470422c852b0446140418a84cd06aa016a3d2ca170f4a280a404c111101111a62b5800480e701cc02b43738cca481c3f842dd88b20dcc234412f862e04bc16e480f89a21722405c497187920261a992e28fbf0c2c2eb467d9c260da43fb8de10cf91ede26c93688cbb0da4971462588d63adc06744458c4a17ac39b845b088a124c3db89450fbe25f41b3865c8fbf1f7c29547fb971a0bea312c445094a127c2498c85193e189463d47ed83c2295a30cc09308660fc213dc27b06211136226933d07f60bb4103446190d21182222c6190ad6111417d47df86a6197697989668c3318644e287ed05f518663ef85e90e6e1a942f382ff05f61864222863926863c0410f8111007a19740498d2b12ce4d6c97147df8fbe17a439a89df0dea23ac50f8e6b13ed019e08880668fdb3c04491470f9d32001232ec9531e0227a2277c7ed0e1e13bc5e74349871e0d2423d4137859a04da190c3210cb9000606a80008617173c18547f188a610022e2c0ef0b8903860408ec080bf11b4727402580be038200fc025003d05fe995817e8fdb273447381e91415118623089b48fd710cc8c347e996021f966da8a328fc736d452044458bde1cdc35284448fbf0bec2f787370d4a156c222c6192662111450b46198c3226823ecc4a70fb10c2e2ea830b0c8d1f6624d892a8f9b0d8c25c47bd8bd22f1c3cf8a948f6f126c4af47a5a59e4b8a3cfc7410d8a1cf4310882e8f2320645c84787827a492c237847c8f07061c0d1478182224b8a3becb11093e24723bcc1e10a011dd60f28e24880b0d8c200435d86861014090802f06ba000a202c4b108fa12c420284fe8ee30644263469d859a39ba2f6c4b125e511fe2538f008877172c23f430b89b20c2c302442d894217b43a086c50e7e1c1c8e081e5062a0c5c33c8501087610b434e475f8996290a09bc18f026d12362ce85e10d8e12b4246475d820a4e4a3acc5a70a1911fe2e884d908fe07ba1edc03924ce16841ed462b8c5613742a947538bc20bd4125862e8b3b0ca42ce937a8e7311bc38845558aaa1302388c231045e00ba371c3430dc51c2626587528dc713fc78a465b81fa03fc32d41c7838e077c0f289708dbf079474e44ed9bd213b236bc45708920322367c0b7018a07f2080d1b502011b1e2f0832b09be181235dcf290ec91ad61ba8c188d63066c017431f863e0c8406446a78cfa11f423d835f09fd19f6236834309fe0dac241430f858a07b41878e9288bb032422e85108337066c23e4183a4fe060a0c4c10503111696235867c8b1316942c4862a8d0f0b14191873b05ea137c082813b062200a413d462b896a18dc1a2862a8cfb365c917467581fa0bc2332c4530a2519862658187019d08b611692a68cbb0b140e781cb0cb73a4c17a465583ca024c692463d895a3c542e6863c8c8b092c158463d8c6e3984246463789be393231ac20909b2290a319c1e10932196a317c7910c0518ae43880c88c4b2bfc26c8b188aa7154c300462383be36d2304c10f1dce00ba2edc75d0a21169e05b80c503ed0b9e173826a8b17162c0fe45898652169a2c2c3b105e1028607280a08aeb077c32d400380063baa069c00301a515560018e768aa7000c68e4533800637ca282c0030fd513fe001884e89d7000c35a44d1800621aa247c0031e5d02a600180a8891b000c43b444b80063c0a221c00323e10e060018380887f000c738442f800618ba208c00312b5102e00192cc8637000c18d43f980063bfa1efc0031d890f2e0018e568763000c752437f8006372a055c003015509be001826e86e3000c98142bd80060af2064c00301910d16001844a805f000c01743438006462219fc25f0b910cde0f28db4861f041417742e39b6a461c0ea87e8854b136496a429789b2191c74584c4845b46942a9421ba58e07ba104c59309b207bc004923d0b9a00741868646828b136420782db0b9a178a003c4530cfa144c1e580e323f200cc00d91a2800b001c2b38007000a30c460a886708d6051407ac0f503b70d7c0d9c36b036105160028c15174611ac6138bfb0366061c4f181451b62124c57a8237186e12ac2598c1f129629c408b82431b51051600181b3000a30544f1819317f611ac6138c3110ce29c4049830715ea3cbc1128d97028a349a0d9c005182a11ac2638db109262bd40028007184e29c4104856d186d03d6001867f03224b541ea87a52362115c2758f0304ee160205fc0030cfe064c96a83d5061a3cbc2c0919f08ae008604d83fc800f00146188c15000e0084051c3691d4100860018005182a30c4010846b000e145c02989e3186a2194433886117f6) (ReplayFast.packedGroup 6 0x16bc1be82831e3506be2f4873f0e0e117c16d83eb04ca09a4002884d0b2a0a0c42241378bd21cf436c805b0a2e3a6c1b392dd06c20d4c5c785e7026e00140d792e71afe0bfc12c8ce309fd04de00284331b1d03ce02d8e9b08f211d428b80310bd21cdc35292dd06ce117c0a3935b06de0d84079813707d627ac53d8bf7175631645808c65187e16bc167837d05063c2a1f5c45f000a35ec6be84310f210b6e4d18aa114ba1b7c5364137826e00140a2cd7b1afa10e462a837d187504de46d800481e7179c25c85e90e6e1b9c22f8e9b26b60d4c28b8b8f04ca0964134816d02f6338c079802f026e1a744a292d7078e051462683eb107232b20a2c5e90e7a1b640a28005035f312461c85d322f505162f4873d0db21cdc3738713000a31d474c8ca88063016c74d836f06c20d9c28b92dd171e00c4087c14507b609e41a186e305b6175a018c05b0a2e179c74d836725ba4d6c1b7836106a62e3c23a8479095a0bfc2ed85ef0e6e1a94373810f24ce0f6c1e3803119c6096c12b81af0b763b2c6fa80db11da1e844aa45bb947a268c99b8904835f016c01c85871d360d8428b92dd07b617bc39e86210e6e1a941b385db26b6253c2dc85bb08563ba40ea81af10920adc4cc93371465253e9a38004821f09e4183810f005d251e5d781df12b125165c7893c8653140c1e583290c0908b628e822c92870f3c064494184ee032249fc20f251524f62d185a1019115660f2843909421402056c1e1015915362ac854c8cbb0d1428946258cba189249dca8b01263102494ccd5143607945ed4927814203ec2e4401588b2079426580150665248e26c8ee902f6142a48dc3431e292146642849f12e51e0672488510f0123e61be894891ef3b4c61b480f8b264c9c36b880e91e30db429d48eba512181a315c81b0b5912d625a862a91cf12d42b942ef8bc20bbc90f860491c70f6c1a0926691b710cc6be484994a22e944248b4a8ddb12ac8cd44cd88661bb2155c24f0556133236dcc9d0db614aa46ad2e31d864b9a2edc74b027e07042ed40998b26172404c857c908f1d2c30247cd8f9a211a331c6ef009619ec04e83fb016e198a465cf071dc23aac6a68da0919337d47b045959abe00146b1839f1a2106be4aa88f9035e24a216dc59505b6031458c45958bf216542be48c7889615fa449c8931b6d123e01783d9091d22fe15a8d7e917703ac13548b5800a22be24d8c80910307a444048a58852056244bc353085646c2449c5d11dc5223e49e8dcc911b114c8e740a589b2002415280a51a2500c626c8747006106860ef81a09103077c4ce40ad886a02b243fc1e903be284243dc56f00092196432887903d2284243cc93710ca274a02ccd3d1f3a0e9402c414f83d2053a14fc0f1053d051e97792270af9036e06d81471aa121de025867a90c321844774845908a36b2438cd6503ee144a14fc29f058521ae75785a890d3024c5534213818e02dc21082c3042609aa433c0b5016e16c2151c2a30585212e8be884a90cb07840ef8bd290c717446db834290c325dc0f2893690bb3fa41d08dd290b7030c05982c287270e4c1e248599baa130a42bc39b215921164228f2090a74dfc0ac4851874a0e7c887484fa0424c246f1484d9c9644841cf9118909730cc5fc84351839212609580da908f251c49d8435128121161d4839f1e351b8629886e090870e746ee47cd908625d4219894e8eb7469498892d68c9b376c326875b1bb90ad63e682b4908710c421c89548f9b24f43e6483b9c560e64714475f8ebe0012418c5f100091b8689f86e11cb51086210857e8a9b46942a692d6905f15fc2c0808d086d20ae2fd85e490432084717839d1c5520861d083a921b5206640c8e30903f440c880839b1c7d204e988835080e301c44094819a1aa0e6c86e48159c3638741cb8e18902738bc71483971c5501c603883a5073e4342038c07121b51e0672183971c8919361d2839b203117c62f887810c9a39623e6c7cd094612544b047cd92ee127464445318a6239641ce8e548a630e8429847bda4d24c4442a475f8ebe44d23d4c961191207844fc47a5886231ba3c8ccd9190e0df460d4781a75a0e5c729446581de11923afce5b073644fa369c4b31afd1a266158cff155e1fac6344625807a0da476786ef009a027405b80e707c61b2a226c3230e1911161b1844c81534c040548410846f4b9c3e692e280b7189411b868900b62de422282fb06d210b45b2821f092e18443c08b6c8d1308dc02d8b5f16a627145bc844516ca079424b92cb16da1cdc39f846b0cd21c1c16e8e9d02222b1c5ad423780b62dfc17d8b7916ca125c5b6846b046d189602d8790899b0ab4301442d9c2600f496e811d023e102a055c2b90d11016e17d8ded022202ac02d8445158e4d7478a8567000a31ec66385cd1986126c3de4375886a461a055c5eb0e6e1a9417d844500b637b4088873f0e0e0b3c10f86e706ea10b40558cab140616bc15b8567198502ae17d8ded0222016c2f587370d4a0b3c10f803d088a1cfc38386e706ea10b439e86d90cd24b8c7678ac706a618940028187015613343698c570c32337a369c5af05064aca266c56700b502ae05589e8885b2a7c4d0803d14f22b1c266437594b62f444e8803d1752024c5e392e3158e0d4c75a8b9e80b7111417d8ded0222016c1ba935d1969))) (q (q (ReplayFast.packedGroup 6 0x178478283590706009456a8b15163628d415b8112804b0e0c1a992e325e617b40128111092611842f792b70cf2069c39f828307d21c1c2808a36870726ac4da899313760adc21a813486b3371c19185e1058a1b1c30284a909ba0ebc9bd84cf0cba383c49e834501d20f120d7c1af06ab002c1a98ded02224b8c154d331153506be4df8ae300160d4c1ab8005163e17ac23592f325c61cdc39f933d09260444334870705ba2caa0ccc46b08761f7a0c6c51d0821044e0f284350e61024626784b48027004c0cc82a9012202b66f6811100160d4c971865a81232b4457d8b01135e07942f587410d8a1f92009c1990552002c8c7835306b20d5c1aa8005002617ac39a86af0d1602b49988ded0446044408981af01224b8c4cd40918bd61d04362873f0e0e1cf431087370d4a19a44ea85af03ca4ad48e086170c2a184c18b83150d42199c0c692b301221a141f4863f1e2e105427e41afa6624b8c5474113a5c62952056c5e70bd61d043628025015a044c0d781e50bda2c6c6da8a34835f17b44d941138bda2c52056c1fb05fe11846a9402595be2b5456b89ab25e617b424980ad1215004e154819900160d5c002918f06aa0d641a98609035e37b408880130d1200940f285651712155424b8b62804b15945bb40138222088c99885eb0e6e1cf43a086690dfe1b14523868903ca044c95a91c1004a15142a180610826185c00986b70daa4ddc0b883828d134b8c4e041af95922b044d481e5035e1552304cab91bda04449718b4c85530664304868926622944154887b0bd61d04362873f0e0e016c53a89990942005232cc73f09421962344c05b15a22bec4d785eb0e7e1d0438386c5160a005424b8af68c9715bc10941af892e2af20ccc64b033206862f587370cd2002c1a981a11bda044424192e3092612b40d741a195a226bc5828af909b2033c97192f3030e044425681a1121d06662f5800b06a60d5c00281991bda04447884491864a181a0ccc199092212a499e92f30b9a2c6c3cf8a348333066456a464b8c12016c32582a90412196e9988a728c97016c582820915f118262b78e3900091576250855c8ba70d5c412421189c20f5c10845bb92de282c7808b208b63089432541af835e27922aad2d31c49144624f8f00897725fc25d8c910d5a1bda248c5eb26da2c141a98357163e124497945078d4a21b42dd44bb92fe286499b8b30892312a4002445da6622c7a1f3c52519c5003616c800c87bf147425d40c188da0302166c08908b9050602f860882330b3432d40bf817e050408c400d853200321d7c59f1bf10d3e6e0885085534cc453f421386ae00120c4c55b0061051e1ef855481631784283403b89ae0f5c9644031875e00c4058856b028d00c60c480b10076159c2f783af00620aa41098c4a85530c8c16285e1050e0d3c08292091db5084e10982a906ce0bec34a92e28313159c058803b0bde0ebc01885e11b8e15ac2f3818918960aa639f87071406330c6558775178d0626162846b0dca0a1c470851907ce102a058c567075e00ec01886c705521784162832326f61d4c0c480b0855300ec01883af089a1b1c2b381398bc20b14191937b0ea618bc09c82a91ce510860bb92e287cf0dbc0a243af806200ec2f08b8f1d36145c1b783610762175c143834304f2238a109c00503f6117c37c8d570866108201dc213092600ec1d7836725e6331a1d7c03b1cfe084e109836700760bec9a1811125c6331a109c03b18da00c401d856705ae17bc39a86f50e7a188436c87370d4a0bec64f8a2719f630c4682837d13aa3c0421983af092240bc31c85bf037202f20a3c6d10d69051697992e309fe12e201dce9b06ce00ec2e9803b0062145c74d856706ce051c1a985eb0e7a1b6439f87070e26084c1f3845f0c421444344800505ee3a640a2421398e230d467f918319cd00ee74d85670bd61cf4310836700763a0c74280050936310c24d8433230e2a3201dce9b06a60d9c0188517171e0d841b783b10ace17ac39e86d907ce18840a3852902621a2428886e3095a0bdc3f582471b923c3c86390a50a7e09d48a785b10af2084c20e803a8a2317ac39e86210db20f9c34485110e821b1441c884510a62124002485394fe251c6da48499d323c044b148459482188c4904839968a3c044c743e787ce2fa23f5c4ad05ee44fa3c8c4cb0e8d1d161238ce28e27310c6458bbf180e1b7c4fd461989362a0a2edc47d03361a022e9c8d1183e126c6454595839e033a288ca231456278c4fd89ef08660df47cd44218e8a337a1f5cb050fd62bd21f3cbe1175e2e8c74c8bbe815b02b42f742db962a128457441af95f23c044a6413787fa14441e784df019100ee8a3914507ce00ea018c55b0061043e0f981f5089500c62b3803100b63a6c5c7836106de0dfa018c05b1d360d9c28b810f0062179c2f282871169043e018849300b63a6c1a9851725ba0d9c1b0836f021e17ac39b86a5092604dc74482d102224b9c002849b18f904de2f587370dce001424d84a1187627cc30c8a82821f145c5c7810e81e70df46bd403180b63a6c28b85e725ba0dbc01885e501e500ee12d8267218e4424102803a81e7175c143886310a609e406384208063016c28b8e9b06ce051c96e935b0062117c2f487370d4a03cc09b81af13d629ec5fb8bab18b22c046328c3f059e) (ReplayFast.packedGroup 6 0x11ac1aa872f0a4213fa1aac46b1dce0b1405443298d8e1784194432b86561b5a18ac35f00da0f4c40942db8b264634782860103a21b5a163c32303d908e601482c7048e3afa0edc8a50af9072e23584e11df905a61a18168835301b42bf8279005d04de2198004825f24f447440f5895a144a00ac01300b6005407a812f026e17ac0e581a90bd61cfc3838ded022e0444998800b06a6295447e84831b7a124c25680050dba2a3a0d4c73d0c4206a20e5c01300b604bc2f587371bda044499880150a521f5c2838dbd152e070602f846b25c63b9c0d841378bd64cc439b873d08b618844d1899b259e039a097c137002a17ac07a801300b607040e58b1b0bd61d0436287350dea1cf431083e515aa1fcc3f78a351bd619dc8c38db5062a0c5c20480dd03ca1e5434186c90d721104269858f025e2c1a0e5c73f0e0e1cf431080a5039606a60d480e787aa46c49b08ee50856039c2dc85871e3e08e42c084e11281072e56f8b271622079424b800b112e14020e0c0150bd61cf4310801300b626ac4d989bb1326461c44b800a826f04dc9988a451bda20240054137802a03d402d801315722b2451782b7157e26a405285af158103d600a805b00260d545a28ae3148217ac39e86210e6e116c22e918707aa10ac96783fa802b03d409b81c10ade17ac00280150942186200ac01300b602fc3a086c50e7e1c1c547899b002a29520e0c05b002603d409b80bf0ade4cc42f5873f0b561c1c16d8ad5162a00544d940bfa64e164c43785d10b9602fc782413781ea004c02d82090abe04dc1b184a906e63c4209bc59308a6172412b806d264e00141c7833f111a0b0413382bf006617c429883cf27020dac6bf880f026e0dfc23c84750382034c1f3814081eb016c00981db01ea0d5452040f58a52117405c846b039603d20edc56f0026016c99784530a52076c22e8a9a83b711ac0ed91b086eb46c49b0845123c90d669b091b110ee4b8a171d3311565072e1ea846b06c64b2433f81cb09d908f624081bd80a206be92a812080ab204402a41a187c202b60c480250026068463185e113ce02b46298ba703ca30f424b8171037a4b020d0c0250312004c5d389e7015a314c631805b03ca17ac39f87410e0e1b1453b8db518be202c00a412f89364712056c1890026009457e89e71bda044408b895126ba311a012c01303120094056812f034237b4088823d0bd61cfc38381af19a232d450b849711561b7c973897d096230820d7c18900260094056812f047a17ac39f87070e7a18842d581af05c60d6465381e5092e00542aa8cb686b306240098025015a04bc0d085ab0bd61cfc383873d0c4206bc1718ded022e0444973849306b2079400a86df0aaa0014258897e86b306240098025015a06846f68111035e4b9c24985e10bce16ec25882c506460a1c7828ed885c7178450583231e0a267c1ba8a18835f06240098025015a04bc11e8a1d035e32ea11ec1890026323c0c48013004a02b409789f50b56320c8e08313192a17840f28f05192236d454241a196162c845878497242215542658b31166a0bec2c98656825f27345da8bcf092e17a45ee87370e7e2f0c5eb85e10dce1c1c1918f0517b2296411f846b0e120fb2056c0130312009402d80ad025e068465389ff1976079424b92cb0b1a05c439f831309961c1c91e8e25196d06be009818919ae079424b8aa902e24adc3308da883430624009802500b602b40d081af0bce17ac6f687370e7e0444373870725ce4b8c46a849309620d4c00286df19ae2a749ad80931be234ac215843304ca463466941af8312004c01280ad025e06842f38a0b2706287496593430e7a1cfc08886d90c421c1c4cf92e306a64b9c50588d50962001421891831b4a461c50a84cb26d628620d0c12f0312004c02d802516422c3c0d0849702e21cfc59a8b1709961c1c04b8e25166104be0c48013015a00945858189002627d464188ab12ba07942f58ded0e7e044463b870725ce124c258812e815b06240098025139a2ed456c8bcf169e18cc24b92cb12624d0c39b8bc302221b9c235847d25c6296425883531c2a37c2012c189002606bc05684f1047a17ac1718ded0222045c01285e1089a222c4b2848d15221e7c65b40258c4e0092171cb35089a2c5a11eca1d089a27fa056c1af06b20b8c0c4801307060ebc28884f10bd637b40568111047a32dc4b28f15152217343cf423d8312004c2f5873d0db213c402d835905c60e0c1d78511015a37b408884d9047a4b8c23592e726ba0d4c706849309761c3c4bd43af86b20b8c1c185110312004c02d84f11bda04440569327041218f44b240ad8c4e02b21c1c189002637b4088811718ee4d744ae42e38312004c0d7805b166a0e0c5988189002617ac2d5873d162e18841718a388707082458b4359835e004c0c4805b143a004c0c485eb0b561cf44ff862104122864171899e835f06240098bb5139a2b642888ded126204449ae8bc283432c2c9658b208227125c00a40ad9bda0444012d2e71975004e01280ad004a044c0098ad1135e2bec0f28b050bc20c8c2d582fb1e0a1fa2089c1a1004b002c1a980251bda04449718d470026002c1a981af06ae00140128ded02223c44971933106461784782899b14aa2a3c0f28a971502125c2aa402585f606bc009800b06ae00141a9918f0646)) (q (ReplayFast.packedGroup 6 0xc440e885fd09a2157c21485c908a64a3204ac55f0ec208a417683d1011a175c1bf856d0ade3b9c1b5804b0fe2051200fc67907aa0f4411482ed060a157c00f85d70432149a00fc67907aa0f34183822905da0c0433d856d0ade157c04a83d10116172c175864709c617e42e4845707e6007c0a242eb879a0f5491a85c908a60fcc04a928d0bca073c175834b0e3d19ee2b6855f012a022c6c884d104ca086427181cf097919e618393288ceb2fac67481e5145919ce91d884686cb492c6fd848082e30d940c4406780ce02b410f8171231e2cc20b8c4691376019c5808a3d012602b43e08171164e0e54218834188be34c20b8cb1b02e2124c97983531d12002c1b38b3082e32d140b8844d163505c6033817103122c6c4038ac9168a0d0426c84a9095a079c58892c915e224748d2812b0bd21cd43578e331e322ce41be82611ffd05c65988015163611345a240918dde027438c8e9e80cf2d1456f89bb02e22c9c03381d503be062c25682011635019e0b88b2701222c442e685e11592005459887f706d212b42408067123902460b88b27100e19cc744877d01221112339c171164e17a43a086c506660c4c30284d9163505c64dd81e516224b2c0b887411636132c362846b06664b54189873300b519a60f292c10bde0c4c622873e8317062c48e466780961a022e1c56d12390cae2ce85c906564dea0c5c5c30bc216740c5876705b60bea2e1c56d0b85062e2b6818b0b87247c00a8567122d062e2e182b30cce15b49bd891f12160c4c6e7818a8ccf17843b386c71cba1342330c9f906fa278229bc5d10a6e1202119c02d003608ca2ffcb871cbd16ce26c81ef055e1812214c4290bfe16ca32ac3a90009011e023816f0241194e1d3800487470e8c002439d873a00120b0c161077118061d080048b8b0e6400241038242040c23d4585874a00122aac5f5223107fe0e281fe854b3c544b0429582f607ea047caad14422f7c04782b3056e33f46808cbf19f2164c05f86350b92249c04b8c6719b60a5432a408f9a02023c5108aad18ce024c65f846b02ba34a40bfc2651a55023e5ef8a21197e33e41ea846b054a131c66d8187032607940bf8335011e1c8a247c193091d141e1f984e90456117c40886cd26ea4bc2020ce9b008111be3708004851b11bc146415185ae050c09585f5038e141c134919d249e39e484581511f55071e1ca81c71cea0e3c3c6802b027a213a283c5f5203513b656b8b27056e28da272cadb123207a459140db81b6155446444cf80321daa248c491099e38241ce8e0a899f0e7c1d090908923422470283a9211511be1d483a122ad10868a58e5f073e450a1d7c3af08f90f9e17e8010876b0c8c30143af88de1744241836b03510e1e41183a9073a386a170c2e105fd0d0626c846b25e64b9c10087730a161d1c96485e30682194c0f980c90e8624f424843859b3a3bcc1cf8ef687031d1c388434d86fe0c42085c5d7041e042c1c0434b8972108427242f18a7e104c9c24087810e02341fe42ef841a08ca020c55b00810ba61128aca858f12a475d42a1876a39d20e2c1c3038a109a146ce63073a3992116c59f0459092e93483910f1a1d6211cd1a90c8107362e28552838f0e441c780b71cd104162ee85f6819b3c2c6d0839b1e1102f62a2838e80f701142f3888e8093252c4c3837d12c5011605e82c7008a01242b188be8093011405e8049038e011405e85dd099e055409083b10ce9012602492e7199901260e6847c808b12e42b182390972177405e8045019a011c0aa8584808b098c25c81cd03f601142ee8481009201ec13380b30196141c16282f1020a065c18086b3051908e605e84b90496177411c856d075e09ac42d87490709092e05e84b9039a0a8412584ed0ce6364a150c34b1b25092e25c85dd047202f40e6856d05d214c477383e7005e09ac74a82a1058603c412542b5a4d24c4430041c7856a12e40e38155071e44fa05ec0bd0ada12e445f41c7856a12e40fd907b10f21ea443f88f9038d0ba622f824b982a07ec3598eb8817b0934125824704b6095c12985730cba00148cd87bd05de117c2f886cd08f20ba40fd845f0e9e0b5c75c8ed70f9a396488390a3200203dc0d580bc85d30ba479c428da0ca412c8318ecd051a4752177c34d0baa11bc19182ee869b14c42ee834d0646364c8de8edb0aee0e1a1a6c62f0a4e0d3232ec1fb0d66354a1c3c2c5020a0e1a018c03d0061196e393847c8c7b00a400b82328c57273c4c646278c56215209cc6c7089a04e230cc4ad0dc60d0c1b0847a8c2f0d9c99e461584c614ea304c5e10c11184e1a3878d1cea0fea304c40f06523ba22ddc5dd036916be25c812125cd13fe2ad84fe8b2b10b40c444ff8a2e0da42168de104620d0c001831509fd163e06086f30e721fda2c6c49305b9155668f8df505063df22a2c15515dd14c60aa805e8a43076c96445079d2a3792278c0b7079e111c01941cd8bba17442ea81cc89db04142ca83e889a70d5c51d9362899f005c0cd85d51d7d12ee1128e22809b013433d445da34a2b741ff4451a15242ac1cf8814858f17841634441909633943d28c3284ef231c2258277128615f220ad1e507fd104647b8d0087db31041be8c6687d311ac42c43e79dce48ba1d7c05104650e4e2f08323061d0e0e05b845107250dce162874486ab) (ReplayFast.packedGroup 6 0x11ac06792c925c60a1c08582e105cd010e068809f055a093c10b804305fe006c7748047001210ac10085c1077a095c12d85730b5a062c74d81e7011e3b5c49b8961131a2524483837d056e029a068c2ff013e002400d8ee904024cb426c85c1077a15cc0688ecf08d64b24971843f07e60ee41c4826a81a302cc06792c925c607242a5923d0455027e04f84d903de1734260885500363ba4023800904020ef42b9820910ea0a3a04fc4d90c0e07bc2e68647061a130400d8ee9008e002401c809e814b00249ae4097927627e2023c4d9082e107410d400988d6011c004830b012e17642eb4097814a011c26c801b1dd24cb457f85a3068a025c00482010f5a12b409080530ae5029626c8047012e006c774932d10aa07bc30385cd0c8e0c340e48039064a0d142b9404780363ba426c804710ea111c05285cd0c8e0344181860681a3006c774804709b221d422380a50b9a13042a5862704024cb419481752536072c15684ad05fe09cc13540a58b6616b40f7404780363ba402381ef083a029414b40479dd2080426c85cd0982011c3a140a58036136430285b303de072416685ac808f12b40aa401b89b24cb457f80a50b9a1304323801b0a161dcc18d83250c0e24f4318401b89b202942e684c1068e006c22683270f5a011c284817305fe11e42548830814b006c20785b303de05cc2d384790c6a066411485ac8037136439d863500364cb426c80a50c0a181c2e68647037e034449e842700b6181c2c38d0305f62ac4677806917c5034605284d9084e006c07782070ae5029600d80d1016a02dc19380a503de173432d8572814b17ec2d680a5033103460e1801b265a136406882af09d617ec28581f7096a08da068c1c300360c9426c81ef0b9a215499680c90bc6239c2d3401b89b2159c00d80ed054623aa00dc4d925924d7426c801b0c0e07bc2e68647061a00e42d3809f985a4b8a00dc3c70ace108c07c801b0b5a0f6404f80d101d2038c2b484d90ee602940698189265a13641c040d3814a034c2fd819881a7029426c86050b9a1d1c24981e70ace4cb425492e306a61c4412280db14be293451f8a8b0aea2692068d32d09b2034c2178d130c8d027e0fa81f31289006e21180b50b66173432392fd09b2206c2d1805b068e172c2e782ad055e030c2b380f9028e0f7459b801b013e092428581f70ad6050c491817901a217c4465875113c109262b3856b2425051e99684d907a21d1c12481470a961c4429d4249a3fa1a8c29d4147a65a1364200836d028e08bc6e44245811e00844ab82a5131a252474c830907dd08de25b85728397136405288750b5903962b781cb08d6039425884af0952262411b862b004205747968d30846f12a425784b106c60dd411b41cb81ca12c4257896a83174b740c4402587ca0092072c493096203942b784a9095e02e49a1811111aa25a2072c4b101ca12a4249856b12de17a439b80b910da23fa072c4b1092603940b8c5ef0e6e1a9416780b881cb124c2f7821f031612c40728171077602b411489648317087c1dd84b101ca02e439b886d015a08a447e40e5896202e425884af0926039425493430222254c11b896681cb17a439f87070e7a188478b823f0b0e132c4c5865700b502e6122891f0396245c2ad892101ca062c122891f0396245c2b5853106d224344858edf05f63a6c05c825f04c6098440f4245848a0922072c0e5122e09160e5891f048a170a072c0e50ace2472072c0e50ad2247a139c46b09864b8c6cb8680849315a448b4245848a24840e5891f064e244a122c1cb123e245448588f308c20adc48587310ae209ca0e5c2fb122624840e5891d0316082448789150aba15bc48641cb9216179c47981cb056e243c0058897026908a69b0846b25c6199c33f41cb923e0f94009417d8862399c1f840e5921e06240728367020624546e784350bd2244c39f8d9725c61c1c090879109f1040e1b38e110952014408140e5921e24444868433257a1cf431085bf121602e615b88f2813b0c7c02d409586fa0542043c5190a7500ce209853f266500864ab874d11dd007e00f80330042028c04a4033803e159c1198a4300660f344dc82ed0abe021c49f82eb012b365c17740878b9e1692027c31f1b0900ce52185672656007c2af825f04a611ac6cb85a50ee2131c17783030066170415886d6806700cc2fc833e803f159c00f804f00430f544498f331c6e160424781910b2e112c36b8020809f007c04a808700b6013a043c56d0ade0b140438aff064616742f0844d0e66371c6c2937b0dae04340c983f907fa0fec1af809b005e16bc10a9230810f157c01984530892115c2e385c101720c7c6c281910c8a1b5a019c3fd01ca00ca027c55f012a05f41fe83fb009e021c04e80e581ca3ab2043c55f012a05f41fd856f1cea001457f83fd009e0d4c043856d011e290c23581cb06be18d430e91f9098e13441bf8193060617242d7802f0bf2085491892fd0452124c3928387051a2084248832f15621da416c82e9170508a636d8cee82fb15b42b78095003e114c22b85c70b821e6c57f81fd265611ac19586d7098e0c940c992fd0562096c1228259045212e40be8479082908a606086b0812b007c04683cd07a208a425f82eb012a00641658249069a10a40e884d10b92114c36b832525190bae114808d0b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x14470985310eca09cc09086ef01fe03f40368579009e00442f2406d8afe0c0430384bc802324f441581d28003004499c80010d26036c071801100fe020c3da92bb100a159c3fe801501622032000c6a50eae0004056801080031a943ab80db00020dac74d807d07aa1a4c03f808300d901f61b5869300fe020c1ff804b25c601b6444820b0f8d000603e86a500be036c000802d005611b4060806d07a6148c1af835102d20fec2a883b70c250006352869301b601f41688111007a00042e8834304f205d406d80e3002201fc04180150f9e4aec45e801d11890006352801105a2044401e807d00be036c2f3847d09020d8c0008279005e03841fb8081060e05040b682ff031a0b2425c8577111a15ca040c0e30102021481d91f9061a0aec17040e1810201fc07083071d79038603e80db04f200bc352801105a2044423e805f0bce0c1c0a080e102da15ec16482fe80031a9416881110902069406d807f010a020c77a83cf0d4a038c168811108fa120403e805f076600f41b181b109d218b47778001086e00bc0ca821d039206fc12a8ef11d920cbc7764001810601fc316864f1d4e37dc77b8029031e0004764858b01d20e140024001810601fc77786a505a2044403e920f0002122c77c84e712361dda000c07f010600041348d9c834b021404183f71add017e2ea82d10222017c773837e83471d5c05640db8022036c17d93310fa5036e45c80db0e6e1a4c071807f0106068c95d87d28347159c46640e38fce1ee4008807f01064cc441980e30e6e1a4c144821f106e067e28b818a81c717ac00840db802204e42f7401181b600443b681a50f72068c03f80830fce045c30d82cc8023036c0d182fd0022210206dc0db0f6a068c06d81a501c61f2c95a86710e1607942b685710faa1efc21c8501092a1f0a071c0db034a020403f80e30ec6077c08b819f0cd646e499b40e381b6068c53487e081b706940d1807f010607e406d82fd01c64aec34c866f256a004445840e3834607e415a81a503ca068c06d82fd03f2020403f8d531a56352c07183c881b7068c15680db0ada1e1206dc1a305b606940ef81f90346020403f8117033e19ac33791b90d860b5415a80db1bdd0ad62b688a8855b07e40d2807f01064aec34c86970cde1b0495a86230ef507e60d182ad057a0b2c0fc82b4859729a42b481f911890af615681a5034601fc04181df022e0af430d82ca855b06940d182ad0172077c15e82da855b29a440641a58f261e3c0d181a50f2601fc3cb878f0106068c2b687ab03e24aea0d2c2250559068e44c883d05ce235c3d7807f01061f6c95d86990cde020403f81a503464ad408881df115a4d743c442e791321ebc41e82e7115a4ad400f82e91182233c439866d0dd61a5c3d7808500fe020c28b87db051219243d042e98f5e20f417388ad256a007c439866d0dd6021403f83ef06ae15bc42f42e79132002446e42e1a25a41dc1979104857b01fc04182bc85b715b440242cd8ad220ca165c56d0ad222f215ed2bb1c8e36d215ac5690efd0ab62b487a2854b004c1569331014a002c1a982a4855b4cc415642af8b72390427c42ad856a17bc39e8621055a179c4d9800b231e0d4c10f82fb055e02b215ac2b5055a125c4d842b5a6620292156c0152662463c10f80ad00160d4c15680a50b56179c2f582fb0e7a188415782fb0162042c19b8ad4855f007c073810a855b02940058353015a0a9658f846b25e6124c2f7873f05f61c1c53041c789561e1c0e3901a854727b45d681e518b50a5e2288815074a215a147c57f164a160a146c86510c10a2e881912b065e41d2141c28324c9043608685da850f46743a5850e85071584935425f816a4882124c4a308721de2013c38f1cea009a122c14302560df424e81c72036492c7d542378ae20012011c0230d9908ae40c883b074e0e84868421b8b9a11ea10bc3a9108508262a2838a840f0af428241398272327c1038139001231ea100c1f508aa03d209cc49b00b6081c100820900120014448848d027108262498cc707562d0209cc58902710246060862506d2047c9798090840f1fec24992e70df50806100834f0012262c24f8c9e840331ec24f896683ef14c433141c5838a48020f7d0010472343a0e5c1cb11be23d40f288fe839722043f68994804700a401186a6808b179c2b882f90ad201120e1cdc308d1066607284b882f30be42b8807a8083159c02041758a4a0dca0b9c5e10769051e709858e8217019c5a140f98bc21a1a06dc2830c15034e08b833c81a3087c088855b0061029e78288a305b5029605280d315d502960538b2b014a0f9c59440a7872a029c27680d11646029459480b901b62cac2ec919b16120ad41be849d04ca446206dcb2b072a029459487f901b60be42b4807a81b70294594839501a2176415a8b2316120df424980b915823bec09581511ffd034e05285711651034605285631651029e052856d1651029617d8b2b014a2c8400a85e1146e029c59385eb0f3e2b5a053cb2b014a2c840588014814b0bec4da8a37162a028c57d81890f82024c1308d2a813f17ac39b873d0d261884142828b0ced011e3798188808717d471f401b86fa12740a8400980121edc185846b0a8d002619380a5013e006c774804700124cb426c80430d8e17843868609087e16cc21d80c901d6) (ReplayFast.packedGroup 6 0x74c1ef859f0bbe49d428e805f075e09e42eb834308ea159459f8005234a065412d825900ae07742f841d385ae016c8f9821f015a49d46f68111002a17ac39b86a5143a4cdc03e81c11975074616b85eb002a2cd459685df0abe28e43cf8066839b03ac2819284839703ac20e8f428393074419641c781da07f2071c0e3014903468f980d11bd9070e17c807a837f4cdc9cb8248836300548f989b682e708c40b941a588720aba04fcad5013e28d2091c02515322f2c5038439024503860708cb8833b09d441741998a7e359a018c515031610b4018836903ed06562ef822c831f349414a8d2a831b10b425c41898ae20be42dd807a81472c3464d81891932028c6468a87176e4cc4347808e831315b40518c8d150e023c9988b0c81472a1c2b4808f161a4cc46468c7923e6087c0c480a3192d03fe06f840701fd021e1b0808683074cac0a2417988da486a06dc0db05bd05ce478818882db2d041718cf082d30f840c5414d87d62b8a06ec1ad0812037418e81498d6e03fa000c00124b9003e000800e80670004019414180020bc209dc0011cf5036600080d8825300043074125800218fa07fc0010c8503ce0e582a509dd038e6ef8e8e81b705dc2f840bb951632846528c7f001232244fc81e51b6a1af436086a50c420b3c11281c3192502ae2b6801a812b15a44b24043803615a465b401b8086006c0718027008a23f4347892c808b0f9c01340438036009c1f380b88037009400d802701c6010c583849d09561fd42ec855309ba1bb456a8a35056e011421584330a262be410380c1050609a44264045804e2b5451a82b709561fd42ec855309be042437680451c0207541898513237a0efc134876e808b009c25587f50bb2154c26f8109004a2c1c24e86ed15aa1cc415c856305f2098412c8abf01560542021cad5004a029425180db0089006e0138143004a038c1ca801b0dda010c04a8efb0ac61ef407980bb17622d342278bc481e731d45b3844f195102ee0718025072a009c00d86ed2336124c021809502863bec2b187bd087207a402281ef056e02ec0798a80817744f4057c23920e902560a180250a520e5403d4043804e050c0128395015e02ec416888503fe119c0f486f080370be402185f5004a009c0a185d90ce6038c1ca856304ca1ef404a801a815700040a18025004e0de41be8b6b02563f8c7f5902127a607340ec8fd480372ec45a6801b178902560a18395012a0ea474681571c2d025605582b71502291404a8a92815701ac88c876f073e1cc2021c2f904d217d40a180e3004e176401283950ac6096413286730f7a03fc01381430ac6176401283950ce61ef463c8b6117624d5c1138223008602ac42e8ddd042e14fc1cc84f4815705340a482d10d521a9437e86bd0a560ccc1a982d90455010e00087b11bc639e47188043024a04a41bd8377047602aa07fc49d1bc639e4079c12b06fa2daa071c529112a038c25584b302f2038c259896918fa12ac5b78b1b195a18cc50240e3804e466c17e802723360be40718cad004a25a4251802723362dbc2b18cbd012a31f2071c0272336009463e80e312d2127417c856316de025465e40e394d2009a012c00b004a21ec11b8cc8804b00142b5856f16362a5c9988cb6801708dc0058c130ad60092045c1f10509009611b8a990116209c65c400b804e022c0059331000a00942c3856b17860adc3dd402582e64cc42b58bc316d2000415b9331110e47cc30f8ded0bd61eec09a8221053a0c5c39b874108121a4c3628db501ba190c3488271257606744ff400b94c6002c2b58a908017009c52a80e3002a17ac39e86ff0bc20b14191800b0d8e4dec2c3802503da0bd4918875d0276361414982c8804b08d412685431525002e19185e114c6022c8f98223044e087c2b28a930016000454785eb0e7e1c1c39e86ff0e6e1a943e2808b133600940f289d50b6e0d6c19c854081c716ac19a8331000206b43e287bb026a0a7420480dd0c861adc18e82d7002903864138a9881172b5404580db856e28d2045c237163a2ba409a856b162e28d42f587410d8a10ac56a82a51b6a07542548512804f021466680270ae23052042cb1f055232ec013856b1829010e0218e4a808b10e470f4027808a021466682fd004e1b4a042ca9b010a332c58f93311a7502166638b1f004e17bc39e8621179a01141ca889f15364cc48c38cbb086613fc6284045963e009c4b68045199a3c045044045963e227c04284ab008a12ac658896d01163202042cb1f190225b444f808519620114045cb730c662822042c56326ce3204660837d12da009c5b9812b038d009e0138cbb115e234a013c02712da12746404027804e22bc666871d196212546404027810a2c7c1ca82fd0ac6009c2959363073231443098d7a804f330424983950e2e1ab416881111902009c0794085802a3332041c2a701160dc40c14021804224da03fc59d0726096407c402192d626440108981120e00242b3898d056e06646d1807e81030554767407f9322002405c828d0c1900864c88009033223bc03f8991001225dc05c92e70222090c010862880ff2644004819908d614a43c592f525e603040cd81b1131101f60728eba80db2c0c4de8093147d013e2b3804f0c22042a027c6110d19004628184ab088e142422a836923ca0ffc12985350ab6)) (q (ReplayFast.packedGroup 6 0x141308231045e051c2ad80031dbe17c400884b8810b00442f8404f804e013c70984ff009e009c0488027009e18940428057095a026422e84191b710266013804f0c4a05dc68a8005004e013c31281771af60da41cd8d78810b0da400286cb234a036a027c07d004e14e4042807d043e009c2f380990f3a12b4088847b25e61744236809f0272013a04fcb8f051e083430c409980ae117c04ac02700b601f4002807f04c217c2042c07d0462009a03fc54d0eb501f6013819f004e01ce06882fa80af159c013c015004e01560058b4e804f009c019800b004e00145ba8a49008a015c5c0404589420612021cd95245d00ce0048006804f002c5c2402588d602b402a823c803705c4010401989460012003c045000e006402184ad003632e433e807d008a001c00d8cb91136006402180270262009430c836f023e08c40394025805a09e41ed401b808601f400d8007008a332444d8019199a009401980a7153101f602280071989011602280188037001c2b68b1d004e010c2b38007003229a407040198036001c01080950036001c0558020800f001c009801b000e17ac39b801910da23f40218007002a17ac39b801910da47cc10f87c9095a1a9c0ba8a948033006c05c87f50086021401982fa800f001c58b85671636006c05c8595043e027c17d40078086006c00388e513fe16542b3821f140a17ac39b873d0d4a1b6416a81111c221e744f8855b000a0d4c1b4849b14023a644f2400781a2010c00d800b01762f0c445888712ca17ac256873d0e82188436281a10d4e080c5488007196e36d48c386771b4e0bdc12381e303ae04ec14e82f31acd001e0038665021e006200dc025003602fc0648cb900fa01fc08b8098819301f400d80bf1796077c03f81170ace3324064821f05aa1a9435e80d48193006c05f807d1796077c03f8117028603246278243034e024c54c40c98a620da401e92dd1d36198a05fc07d08fe01fe00d8b1d094e01f456a81df0bd21d04362802715aa28d46da80bf163501f600d8a07094e281c2f48737136601f44ff886d133501f64d98a030a2e05a200dc07f003627c424e8043072a050c2b1824b14020df489f81511a15006e03f807d0ac64d9c08b856d0ad2006c5b48c77048a32ca03fc4ab008501f62b6807e808701f42b68042817f159c02b407d8086159c03e8cb9153201f44138b1c80fb010c03e8567008502ee005801516d1010e02180bb0192006c05d4043817601fc05f80bb004e009400d8043037e0f9c04a407f803601fa05dc0bf017603d45b78cc901f2019a07ac0f515aa2f2c5a680f981a2002a07ac02501ea2d9c0898b7081eb009408a80f9001603d208acb1d014a044e2f581e50872196207cc02501a203d665780f508721b047018a9881eb32bc0f280d59b6a2a6205fc9cb13fa281405f8a0725b21cac4cd8dc3004902fe00d80d48177009c05f80bb0086332205dc0bf017632bc05580c98ad2329a05dc0bf0192009407a81e501f22c740918495017503e60128439064602ac21384cb09fa1c2c3628db50ad22a4207aca07015603562b489fe819b161c2de40c9979602ac2b48bc2817f009c01285e1064602fc5e48cad140a128433440bf804a17ac39f8707017e29545478559133502fe01285e10bd61cfc383873d0c4202fc5e084a1034902fe01285eb0e821b1439e862105ae461c33b8db51b4e370c204843d053a06b418e88830291029e58e8225140e313c1ab8093099902663908a9880ff15a458b407d804e015e02b80b106461ccc9bd85e10642166c03e80ad00fe1694273407f9b8e1674058848d01f209441c9407d8bc202c419187330642371c9bd859b003e139c246807e80af002c02b80ad002a007c5b44057843e002c00a91f31585002e16b80150016015c05683e115b1015e16b801500162ed44e6883500b62b6402b8bcf0a22125c4989343022236f40e08bc280af002c16b801500b620d44e68bb515b21444498803317b900662928029003206a2019c4ad0d4e149401480190c6e0804097893d033a0322005c2d7002a016c08a80cd0bd61d04362873f0e0e002c2c98033136e2c2c08980a508a64834159833503aa077c07a80b88067045406682d700b6015c29e800b0bce37b4088856f0c2600148f9821f0bd61cd4357868b0e821b1401985c708a64c9c2c983af097201f42e58e61014d01f699380bf0b2600742be809904f20fcc039800280674c9c2c985b5231a48b4159826704ca0afc1608d6706620cd42ff8421014e08ec189831705b2035401985cb04ee181c0e78ffe80170b5c02b80cd0bce14f42b98363001637b40888ebb00fa36f416383c305fe0d9479a400b819a015c29e85e70ae60e5403381351a32002a09ac363072a0b5c02d822900150336056821f05ae03340d880ad043e0b5c00a85eb23e61cdc51c8afd00ce1a4c15b8034819b02b408a82330f82087c02b853d05ae005402d85930ade098419f800500aa4a1c8f98263136e28e457e80930199045616b8015022a02b410f91f31669045604282d7002a016c554801f19ea0adc2f581350f761cdc21585870d2602141ea8581022a0ff202fcd2b04ba34a202bc2d7002a016c2f587370d4a07448f98ded043e04440568057116e285499b807d038232ca02bc2d700b647cc10f80ad1bda04442f587370d4a) (ReplayFast.packedGroup 6 0xc4d2407380062b82038c003156901be0018aa280cf000c52f405f80062ada02dc0030fb901660018bea80ab000c6844051800631ca027c003194901160018ce88083000c4e9403d800628b201dc003151500c60018a3e8037000c4de40118006341c001801117c500561ab817c8023000c0198ce100060bec5128ab10022000c5588a2503ca0bec2b38cc51a06006c6da8111022e1b0c31292e700421c1c0278c6a8023000c02582250f66331435486ab08d61bf433787070a5e0d4c97192f302221632005c0031a0d00265a38003801202b4001801f000d002600180a700a2159c001c00b00760da40018009043e001c75080948013000c01d8017000a002c1b4855b002a004416b803d010e3a6c0208edf00123b4402a861d23ca026c6d991f900de096403887810c9a016414b80b5019609f438d81ab040a166471e81411c75002601d800b0b2a051c1b48e9b0062002401e84771a1a062c2e580030082384c02280108013002c01d85e7002e06340a34003801600ec1b48de11c26005c2f38003010e3a6c01880090289000e00580110bc20c8c01d83691bc2051c70982c504623b740018e9f068603f40b2826e8077002c00882c5015a08bc118803b1b8e0c8c2f083430bae145c20581190a6d00ee0d0800b0ad600542f5873d0c4205340334015801600442b5800500b62e3c28b8099031605cc2ad83430eb602a42f080150f82017c30c80810e2201cc03c800700761d1c9208503010a11e413086150be102160c9869d05ca065a03cc00b00b6004428b8099171e05cc1a180a90bc2269a039c53908f5017e005856b00b6004428b8099171e05cc1a180a90bc2156c0c585e7000e14841ec8539030500565c780050bce051c27f80150971016e039800a808b1154281809d019e0c3c183819104b2099415883ca802b0da46f083950ab6184c0a385171d3605cc30a8261010a000a005c05f00160054003805b00f22f5c005805f00b600540228cec80f3002c02f8015000e2a9402dd32b01220b1400b81c100b605d408e811f00f101160058091002e001400a8045013e228400488c280bf002c0288090801702b400580518bd61cdc352821f002a001c16780bb0b49002e05687c1002a002c02889c3170229245ae82b70126017a05dc5e1166902ae1ec800681530b142eb40118ad60042053c56f0021027e16b85eb0e7a1d0431086c50cee461c6da8da7053a037204cc2790a3502568f98b408123005c008408388d6001a03ed32b000d000e772800280f300bc21b834301520c5203bc3d5000d011e2608006804b033c0034015802a17ac9b6918f06a6087c00383590159005601280150bd61d04362873f0e0e0b5c29482a5008e03cc4d0890314b61f4454f8333066a129445392d1052206ec92380fe804b00cc2948047000e4cac012805b02d900962358529015a365c01281af1c19016e298801708d606cc11440479006011c0564055880218742f84047800e005c00a85290bce4cac372801f008d014600a8054809733dc6498007009600840198cd509322ccc50d811717b6090c23582d1272e0b72025c04b19dd013e24984b10dbe0012025c0331252286c66a804b18c2013c679859319262a9c493809310f612540c78d32809f00cc4948cd5009631842da8051000a117c0278057886a355c6be817b1b1d01460258c610066335450d8b3317b612c400392e70222090c4348628809700cc66a8007002e0014025804f892a324a025c017000a286c5ed801f19e610e431d82b7154d011e1aa8572806f15242a785d6804f0b7c1e280048027009c5dd856d0025009e5698027176a294c4368729044a00dc5d2881d17720d4c5df80e7000d00de0138bb515a600dc00285d314a500de2b88012804f15a4009cbbd15a617ac39b86a503462ef42f5873715a6004c5da886d14a5004e5de80270bd61cdc3528ad3002624ac4148595043e0b5408884ff0c49009e00b8bbd0bd61cdc35281a315a5004e4e48013006e2ecc2528026802727245da8047002e004a023c143000a1f6401340379392009c0a18493094e011c0818004804f3c0456940178ae2001c2b28017004e013c2b58d07002a33c2013c56b004e4bd41de8404804f013c00b805b25ea03941b192e3095234640f383950096009c33380cf07861aec2fc85fd05fe199c0fd828d02c61e9c0a5827f20f237fc14e8409006e0362027cd1906c608a2013c46b06c64b8c68c83f50cce131a00bc363002e013c00b8445002e0d8c01383631dca005c2b5856500a2133c2988667009647943968e9f06ba02dc08083e30bc20fa2028c36325c6001a00bc01706c608a4003401786c63b9403c82f7096236f4299811f0d4e11ec0608017048e1e640af91e51d3e10141e79251010615fa027c4b10bda36f4060801723ca1bba013c40507fe0ef438f401b85f6340c558869f17c5005e1b180770aca0e0a008c01104c601f2008c027009e015c040807d0122087c2f382ff0022005c1b78051027a120c04a85091dae006a008c02700b6145c5c7801100fa026429c800325c60834147409980fa013c013805b00ae2e3c2678121068614e423d80950a061d1c0034091809e024202bc04f00ae02460138005094e034405c40578022015c22f807d043e18e407182611af90046027807d004e179c29883691c26))) (q (q (ReplayFast.packedGroup 6 0x2b8c259804f03aa07940528513085601440048ae30966173423d83530a56116c39491871481014617e804a809f002400584b3010611ec1a98b4515c614ac38b86c50fc5013605e80da804f0024255824b1266144c438810d01d2009c08a808301ea15a46d7404b836a0022022c2f9001100ae06a802a808315c4004403d8ad2002201ac1bd01b209aa018c443007500ae6df845e8043359c0319151090e121200fce51225e1804329912b1cea44a200dc28b0b8a3a5a00bc5630011004607c913e801715b4004c00b0012005c0088098802f002c1f2801b00b1002e00f8009002e159c041861702ba006c028805f007a01540498137056e006c004800b1a6201fc28b829e802f005c00f801b0082007c00d80550036017c0608e16803f0024008c3690062004200bc567001300242b7801e8013005c029808300a20084029804b009e002402280c100ae0b4c07c80d10e061402010c0e100ba014c025802100b61c8200fc05300be005c0158066802f014c01a801f002e013c0228057018203e49a8800b0e06049c026401f81c2007c256805d0096008608c8720803f014c0058021002e007c02984f104120164027803d01fe077c6c58d5524820132033c05300b100d60298008803f007c029803500ba0164015c053007a014c028805500ae002415b802a806b00d400f805300960164028803d00be015c0498069102e14bc34d83c70e2a0cbc041806680d3014c07d8050806b007c029804b006a014402b864b00d1015e029805f00ae012a034c053009614bc09d871680cf19bc3c180f4806b007c029804b00b2014401e805500be0adc19886bd0d2600d402bc2250011007e02b801100ba014c00b804b00b202fc02a801f00110176029805e80b712b408e405780a6005c0058141017d014e00d801100a601dc59f40538036005c0018572809b01dc01d4041825e014201dc083008d00e6041820e800f01dc00380f50ba2076a018c0770a2e14ec0a2804d07fd00be03b8158803b037407a80bb005d006e0198003003a00c4085807300da029405082b7003500760348033002201c400e80a7010a01bc15b809300560894025813102fe01fa015c11f059d007603880690066000c21a801d00f201040158827009500ae15b80110056087c167808b0d5209b431080cd007100ae0088e9b0ad6156c150845f011e03246c4401d80d201c421a80330022000c043805b00ce00ec00e808300ba012c28b856b0056014c22f80f9026a015c065408780e201a404980870096089404a809103c2045c26a4071802200cc0018070812b024c15b852c8123012c11280930066000c04f843501060b4c0ae86e90b6234c46f8804308be0d4c072821a810f01a404980330022000c0988087013e10d40918d30810f0044019813100d2024c00181e500e234ac6928435056e099436784651ae901a60198003012a027404d80910132025c06782b70222021c19a8083022a01a43618481092603940258707016a140203fcd2902620042012c1870996009202ec43501060174295935f0e2a1c5c1e387070d5a011c16884cb0222366c11f405d886a0d4c109848108f6044424980e525a24e74380402b8106145c029802d005602ac02e835d00fd02d61b480b4828b01dc1fd414180ee164209dd2eb001104e66d5847a81970bfc0fd80cb20f102b65a088271565020608085b880e301c409c804b044a02b40408f230f82353a040c071012a02040498225015a13540888d251a560a5408a4139810202540388093026215ac05a8340826b17841d885d681430294050810a81cf039c28540dd81ba02ac07a412f80aa10d402241238ad6117a090cdd9200618047ff411fa49200d2043c09b022e021a08ec0210012045c01e411982220456041847c81f7192c02540e18066002200dc01b1aea03ec694400780ee001a06ac5a101aa03847404005875a0012089c3770009043e1cb800482070e7c00241018872001207fc49d000903f61be800481f312540024007898a001a07ac4c7000d03ce264800681cf135c00340e389b6001a070c4e1000d03762388006817711cc00340b1800618ba054c3c1039501761b081788003017400040a1886a026a00dc00310b6006c036807303ca02840e38dfd1da9025e04d8099019e014416880030d4a389c04a4069844a4d4402886bf000636d404a401f844a01a42c3883f04da022a00ec07903ca019a00ac86d09f5000e003801f003a025c001801510f5000e2b685670005025e2b6809a802b00cc00e80a5000e007c00a856d00d900762b3856d006602c4003801f0ade001402580dd0abe16d40088593003a0844493839101c2098413280a91b1a35cc6af8d691a5e0a6c11280970632134c03740a986fa02ec0548097002903866bd81991b0503762af856d011d02c6058856d0021036e83a85f52115036610a82aa803b157c8c2801d0b96149415540d587ae001a068c4310009000e0018b328097000c025406d800601b2010c0030041033e00182a2812f000c04b40cb80060a32064c0030cc103060018674811f000c04740bf8006104205dc00307d902d60018440815b000c20640a980063222053c00317a5027e0018be6813b000c53e409b80062c0a04cc003175902560018c6e8123000c62d4087800627b2042c003142102060018a2880f3) (ReplayFast.packedGroup 6 0x50c00b80050002333c5be8ceb03d204ac0808014801f000c0a1800500022b14272800f025600567e5808f1af9004e05180050026147c5bb401380b6000c0028001092607a400a8aab028604046be82391aa5004600980010022007c02a8938803f01040018005000201544978935020235f400280410006016c00b80830062036402180928037000c22f80770055004600b851f16a22d54020807f001b03f46bd400781e20b0a002c053000301040328005002e01a45f08005002603f40348001004e35f40028013002e1e3400880188003000400380e30a1d001e0398007000a005c0348be0800f001c12d80271afa03ac02b85cb000a004c00b878d001601a45f2800d083a106c010400d805e118a003c005000201a42d48281127100160058005004e35f402b85cd007a11ec045830301e900160138d7d0002005c3c680050036003400383b90045001e0138d7d001a03ac00b878d000200141458e97007a002c034801f232e106c04385cd0b9611ec23e81611d8e12240034023a25244041979072803f009c6be800d01d60004005850f0046119a006c0271afa0004005800d10d602547268e6c801b00143c38001004e35f400b878d051601a41408048800b099c15980271afa002c12b80251c5a100c00080271afa002c73685a902a60a0400b878d0f620014034801f0242359c4bc81b7001a0a6409281eb0e6100960138d7d002e1e3400080690a1e21ac1438281003e04846b382d9124900160028017004a01a4005801719fe006465180f901fa44fa002c017001601a467f800b00d2001407e8ca2800b015c2e6847b004e35f400b878d000241d489f80050286055c1dc8e54800b002c002804d1375001602b85cd08fa044423d83530002143c013800b00d20b4435486d9131e0014035886a804f010400b802d0856000400b8069004e44d483d810f227e49a48a6850d09ee0062013c42b0002005c03483a3073a44c41c892690a1a009a016c2a11af60e746bf4027873a44c4212913709e60062000c0010d9e000401880e6804700c46be400f814a040459c40078116056464f4001800e010401e80170016003c32091990722009c0228001005a00e2000c045007a01040138023010e173400591990286005c131816f04b6359c000808b008d00062e28f8d21423ff489b80f7040a00fc24381b90002044c05140458082009c04385cd00164664022816f00e1011601e800b1caa194c0169130804707cc8d0806f004600e472a8653226100e62e286011ca5009e0f980410016466401e914d227e00e401391a100de008c3af402780c2010400b90030372122c0518113004d00e6020800b233200f48d3875f005b022c01d4027a006050c0c08f9504c6096c07b8133214a359c3288205007e04a2007cd7f002e01046be8027000e05bc00780870b9a01c2007c041073a005c013825b1ace001c0b781670286002c034800f24ae04b4016803921e63ffc19d8f8e805b005c0208390801f01041ce8017004e096c6b38267000e05bc0b380e9028635ac0128039053200e47ff91431f1e440c16c81b70812003a013c0271cb616140819135244644fa013c3a30caa0e7472992231ca9001e0228041002e002c03481fb10fa01e4040804b10e2009c08681c90b9e00b4003827a808b010401e8017001601a407780570b9a173c2e5847b08fa022c06b815910fa474c267827a801f037c0074039a2560e74897402d805a045403a84ce805b0244059802d012a0262016c02d00ba0114123803904d500b607880b7005a005c1c6826508dd025602885a881230254019809103f5025600b8065012a025c0fa8099899e045204bc03d0016219c0fd805100ae172c2bf80ad19e1025600b80e901da4614106826b00be020c10c409388ce38b445d400983120022048c3e70011023e0e280088117141c00440879e3a0022042c5bb00110206082800880ff1ef4004407992660022039c109001101c6400800880df1ffc004406d9b320022034d19b0011019e42a800880cb4d9c0044063a37a002202fc5f3001101762ee800880b7176400440598bea002202bc5f700110156259800880a712ac004405185fa0022027c08302720452018c0c5016e031c20d8030803300242b68a1317aa013c0fd8018809f00242598c8b0ac60bf466e80fd1af6009673a83488033002402686b3009e00640298117004a322c66e88b3266e1aac32f815b02562dec2ab81c2804b045c00c8051020203446518c710c662e4c01286ab05aa015410f8cf50a2a33fa012c66f0e0e034c012845880ab002429488d90385014e0048563130d006600c896301f225e200cc0ff0031013e359804d0a7a02f40278053009203f400cc0191915014e359853d017a3552027c04f0a7a012407e8ca319160404028c50100ca1c02027c0db00110136004800b009e02e402981df00a22c4c00b8b3b008203fc07e804d00122c4c59d80fd168a02e407f81fb0b4e12ac1c8913f04ca155415b8a4080a300240278053001600cc0fd85630082002401980a50172077c6e887bd00aa2c440288b3880ab002401980a50bb20404968814f0e0a0c4c31086030b0e00cc04080a480a7013c05c801315c600cc05281fb03c2126400b8adb008200243de805181fa036a027c00907ce002402785691669013e004800b168a)) (q (ReplayFast.packedGroup 4 0x72003c0050229000602f8000800b0164000400380a20006020803d0006001400080550011000e00180010112023423a806d01e5000e002800b06460004006800b000a018c1208017000620c40b580068007002c0198003000a017412f801b016100360068001011a01b401d400d801600cc002803d00f5002e00280850002015432e400784b6046a002c00b000201540028dfb027e04f40618029020e001c01b824e800f001409f800710b6001409e803d0c7a09aa003c005000201040b5841e800b00f402080050022000c006800100aa003c6be82390026097c00b8007002a3b5c05c895d104e23ea00ac00100aa016c23b8034801f000c44e80150202003a00ac0031922209c544400f9906209c541400d8082004400b807f001a003a009c003039a02a403340118082003c0088017000a006400f814303d2005407e8013001600640008b93020235f43aa80ae802b325400a88271519007e00a800100aa260c4138908802b01040078011002e00140008acd003e00640f48b130027050c07e812b1ffe3f2c8d48390801f01040088017000a003c00980150002007e02a80b8802b000c000805512e226144bd810109762402009c00f002e000402a8986801f005c002800f1716028c00c8b3b0c66288a007c011002e028c00780130006) (ReplayFast.packedGroup 0 0x10403e8007000605542678017007a00140008083009e066c35d868100ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30465 : (runProg 6 (evenMask 217) (s30465,get4 s30465 0) p30465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s30465 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4300 u53 53) u90 90),(R Z7252 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z5031 u45 45) u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5676 u53 53) u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6784,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4618 u63 63) u107 107),Z7461,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R (R Z5277 u45 45) u86 86) u107 107),Z1082,Z1082⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5795 u45 45) u63 63) u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3491,Z6874,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z421 65),(R Z4779 u86 86),(R Z7689 u28 28),(R u65 Z421 65)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R Z5370 u90 90),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5868 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3759,Z6985,Z3759,Z3759⟩⟩,⟨⟨Z596,Z4892,Z596,Z596⟩,⟨Z1782,Z5496,Z1782,Z1782⟩,⟨(R (R Z2769 u118 118) u125 125),(R u61 (R Z6559 u28 28) 61),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4030,Z7120,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4366 u63 63),Z7283,(R u65 Z27 65)⟩,⟨Z869,(R Z5049 u78 78),Z869,Z869⟩,⟨(R u71 Z2018 71),(R Z5694 u53 53),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,Z6806,Z3335,Z3335⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4649,(R Z7523 u28 28),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1163 71),(R Z5295 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,(R Z5814 u107 107),Z2259,Z2259⟩,⟨Z3550,Z6902,Z3550,Z3550⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4798 u63 63) u90 90),Z7723,(R (R Z487 u78 78) u90 90)⟩,⟨(R u93 Z1591 93),(R Z5397 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2548 121),(R u61 Z6035 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3821,Z7027,Z3821,Z3821⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4933 u53 53) u78 78) u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1827,(R Z5596 u96 96),Z1827,Z1827⟩,⟨Z2865,(R Z6721 u28 28),Z2865,Z2865⟩,⟨(R Z4098 u78 78),Z7146,(R Z4098 u78 78),(R Z4098 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4467 u63 63) u96 96),Z7379,(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5207 u63 63) u86 86) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2052,(R Z5723 u107 107),Z2052,Z2052⟩,⟨Z3386,Z6830,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z329 71),Z4687,(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),(R Z5320 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5831 u45 45) u63 63),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3617,Z6926,Z3617,Z3617⟩⟩,⟨⟨(R Z545 u107 107),Z4842,(R Z7751 u28 28),(R Z545 u107 107)⟩,⟨(R u65 Z1692 65),(R (R (R Z5414 u53 53) u63 63) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6179 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3864,Z7055,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4958 u45 45) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1863 116),(R (R Z5625 u45 45) u96 96),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2910 116),Z6741,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z4218 u86 86) u107 107),Z7184,(R (R Z4218 u86 86) u107 107),(R (R Z4218 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4509 u63 63),Z7420,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5249 u86 86) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2078,Z5741,Z2078,Z2078⟩,⟨Z3439,Z6848,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4735 u78 78) u90 90),Z7618,(R u71 Z361 71)⟩,⟨Z1368,(R (R Z5350 u90 90) u96 96),Z1368,Z1368⟩,⟨Z2441,(R Z5848 u53 53),Z2441,Z2441⟩,⟨Z3665,(R Z6961 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z574,(R Z4874 u107 107),Z7800,Z574⟩,⟨(R u106 Z1746 106),(R (R Z5473 u45 45) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2700 116),(R u61 Z6379 61),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z3982 u86 86),Z7083,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩,⟨⟨Z771,(R Z5000 u78 78),Z771,Z771⟩,⟨Z1922,(R (R Z5646 u63 63) u96 96),Z1922,Z1922⟩,⟨(R u121 Z3057 121),Z6759,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4251 u63 63) u86 86),Z7210,(R (R Z4251 u63 63) u86 86),(R (R Z4251 u63 63) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u90 90),Z7257,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5035 u45 45) u63 63) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),(R Z5680 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3263 u125 125),Z6788,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4627 u45 45),Z7469,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5282 u86 86) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,(R Z5800 u107 107),Z2198,Z2198⟩,⟨Z3503,Z6880,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4783 u63 63) u86 86),(R Z7693 u28 28),(R u65 Z428 65)⟩,⟨(R u93 Z1484 93),(R (R Z5383 u90 90) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2498,(R Z5872 u63 63),Z2498,Z2498⟩,⟨Z3763,(R Z6993 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R Z620 u29 29),(R Z4899 u53 53),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨Z2831,(R u61 Z6635 61),Z2831,Z2831⟩,⟨Z4043,Z7124,Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4436 u96 96) u107 107),Z7293,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z5054 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z6810,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),Z4663,Z7539,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R (R Z5302 u63 63) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2279 106),(R Z5818 u45 45),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3568,Z6906,Z3568,Z3568⟩⟩,⟨⟨Z499,(R Z4827 u96 96),(R Z7733 u28 28),Z499⟩,⟨Z1597,(R Z5401 u90 90),Z1597,Z1597⟩,⟨Z2560,(R u61 Z6059 61),Z2560,Z2560⟩,⟨Z3827,Z7038,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4937 u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R (R Z5604 u53 53) u96 96),Z1836,Z1836⟩,⟨Z2872,Z6725,Z2872,Z2872⟩,⟨(R (R Z4108 u53 53) u78 78),Z7153,(R (R Z4108 u53 53) u78 78),(R (R Z4108 u53 53) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4482 u45 45),Z7400,(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5216 u86 86),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2059,(R Z5727 u45 45),Z2059,Z2059⟩,⟨Z3413,Z6834,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z333 71),Z4702,(R Z7594 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5324 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),(R Z5835 u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3627,Z6934,Z3627,Z3627⟩⟩,⟨⟨Z550,Z4847,(R Z7760 u28 28),Z550⟩,⟨(R u65 Z1700 65),(R Z5431 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R u61 Z6219 61),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3881,Z7068,Z3881,Z3881⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4982 u78 78) u96 96) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1893 u45 45),(R (R Z5629 u45 45) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6745,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R (R Z4224 u45 45) u86 86),Z7191,(R (R Z4224 u45 45) u86 86),(R (R Z4224 u45 45) u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4518 u107 107),Z7437,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5253 u86 86),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2082,(R Z5746 u63 63),Z2082,Z2082⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z365 71),(R Z4746 u78 78),Z7627,(R u71 Z365 71)⟩,⟨Z1384,(R (R Z5355 u45 45) u90 90),Z1384,Z1384⟩,⟨(R Z2450 u107 107),(R Z5852 u63 63),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3674,Z6966,Z3674,Z3674⟩⟩,⟨⟨Z579,(R Z4880 u45 45),Z7814,Z579⟩,⟨(R u106 Z1755 106),(R Z5482 u45 45),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R u61 Z6423 61),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3990,Z7090,Z3990,Z3990⟩⟩,⟨⟨Z777,(R (R Z5008 u53 53) u78 78),Z777,Z777⟩,⟨Z1937,(R (R Z5651 u63 63) u96 96),Z1937,Z1937⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6764,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z4266 u90 90),Z7220,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4322,Z7265,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5040 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z5684 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,Z6794,Z3320,Z3320⟩⟩,⟨⟨Z262,(R (R Z4636 u45 45) u53 53),Z7479,Z262⟩,⟨(R u7 Z1137 7),(R (R Z5286 u45 45) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z5804 u107 107),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3524,Z6890,Z3524,Z3524⟩⟩,⟨⟨Z440,(R (R Z4790 u90 90) u107 107),Z7707,Z440⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5387 u90 90) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),(R u61 Z5975 61),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3778,Z7002,Z3778,Z3778⟩⟩,⟨⟨(R u93 Z641 93),(R Z4903 u63 63),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1816 u107 107),(R (R Z5505 u53 53) u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2852,Z6713,Z2852,Z2852⟩,⟨(R (R Z4058 u78 78) u90 90),(R Z7131 u28 28),(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4446 u96 96),Z7313,(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R (R Z5196 u86 86) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2041,(R (R Z5704 u53 53) u63 63),Z2041,Z2041⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R Z4671 u63 63),Z7549,(R u71 Z319 71)⟩,⟨Z1177,(R (R Z5308 u53 53) u86 86),Z1177,Z1177⟩,⟨(R u106 Z2283 106),(R (R Z5822 u45 45) u63 63),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3575,Z6911,Z3575,Z3575⟩⟩,⟨⟨Z514,(R Z4832 u96 96),(R Z7741 u28 28),Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5405 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 Z6083 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3832,(R Z7043 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4943 u78 78) u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u52 52),(R (R (R Z5617 u45 45) u96 96) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2876,Z6730,Z2876,Z2876⟩,⟨(R (R Z4118 u63 63) u78 78),Z7162,(R (R Z4118 u63 63) u78 78),(R (R Z4118 u63 63) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,Z7406,(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z5236 u86 86) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2069,(R (R Z5731 u45 45) u63 63),Z2069,Z2069⟩,⟨Z3424,(R Z6839 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4717 u53 53) u63 63),Z7605,(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5341 u90 90) u96 96),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u45 45),(R Z5839 u53 53),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3647,Z6939,Z3647,Z3647⟩⟩,⟨⟨Z557,Z4853,(R Z7767 u28 28),Z557⟩,⟨Z1706,(R Z5438 u96 96),Z1706,Z1706⟩,⟨Z2656,(R u61 Z6299 61),Z2656,Z2656⟩,⟨(R Z3911 u90 90),Z7074,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4987 u53 53) u78 78) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R (R Z5634 u53 53) u96 96),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6750,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4237 u53 53) u86 86),Z7195,(R (R Z4237 u53 53) u86 86),(R (R Z4237 u53 53) u86 86)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4546,(R Z7444 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5257 u63 63) u86 86),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u121 Z2126 121),(R Z5751 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3458,Z6859,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4750 u63 63) u78 78),Z7639,(R u71 Z370 71)⟩,⟨Z1391,(R Z5360 u90 90),Z1391,Z1391⟩,⟨Z2454,(R (R Z5859 u53 53) u63 63),Z2454,Z2454⟩,⟨Z3690,Z6973,Z3690,Z3690⟩⟩,⟨⟨Z584,Z4884,Z7827,Z584⟩,⟨Z1761,(R Z5486 u45 45),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2712 84) 116),(R u61 (R Z6495 u28 28) 61),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4006,Z7099,Z4006,Z4006⟩⟩,⟨⟨Z783,(R (R (R Z5021 u45 45) u78 78) u107 107),Z783,Z783⟩,⟨(R (R Z1950 u46 46) u54 54),Z5656,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z3105 116),Z6772,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4282 u45 45) u90 90),(R Z7238 u28 28),(R (R Z4282 u45 45) u90 90),(R (R Z4282 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u53 53),Z7273,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5044 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),(R Z5689 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,Z6798,Z3326,Z3326⟩⟩,⟨⟨Z270,(R Z4643 u45 45),Z7505,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5290 u45 45) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,(R Z5808 u107 107),Z2249,Z2249⟩,⟨Z3533,Z6895,Z3533,Z3533⟩⟩,⟨⟨Z457,(R Z4794 u90 90),Z7714,Z457⟩,⟨(R Z1574 u29 29),(R (R (R Z5393 u45 45) u53 53) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),(R u61 Z6007 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3784,Z7017,Z3784,Z3784⟩⟩,⟨⟨Z654,(R (R Z4926 u78 78) u86 86),Z654,Z654⟩,⟨Z1820,(R (R Z5590 u45 45) u96 96),Z1820,Z1820⟩,⟨Z2856,Z6717,Z2856,Z2856⟩,⟨(R Z4074 u78 78),Z7138,(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4458 u96 96),(R Z7355 u28 28),(R u1 Z40 1)⟩,⟨Z932,(R (R Z5202 u86 86) u90 90),Z932,Z932⟩,⟨Z2047,(R (R Z5717 u45 45) u107 107),Z2047,Z2047⟩,⟨Z3380,(R Z6819 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),(R Z4679 u53 53),Z7577,(R u71 Z324 71)⟩,⟨Z1202,(R (R Z5314 u90 90) u96 96),Z1202,Z1202⟩,⟨(R Z2293 u107 107),(R Z5826 u45 45),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3613,Z6916,Z3613,Z3613⟩⟩,⟨⟨Z522,(R (R Z4837 u63 63) u96 96),(R Z7747 u28 28),Z522⟩,⟨(R u1 Z1663 1),(R Z5409 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R u61 (R Z6131 u28 28) 61),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3860,Z7048,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4948 u53 53) u78 78) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1857,(R (R (R Z5621 u53 53) u96 96) u107 107),Z1857,Z1857⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6735,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4203 u86 86) u96 96),Z7167,(R (R Z4203 u86 86) u96 96),(R (R Z4203 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z4502,Z7415,Z88⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5241 u86 86) u96 96),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2073,Z5735,Z2073,Z2073⟩,⟨Z3430,(R Z6843 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z341 7),(R Z4728 u63 63),Z7611,(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5346 u90 90) u96 96),Z1358,Z1358⟩,⟨Z2430,Z5844,Z2430,Z2430⟩,⟨Z3656,Z6943,Z3656,Z3656⟩⟩,⟨⟨(R Z567 u28 28),(R Z4858 u63 63),Z7778,(R Z567 u28 28)⟩,⟨Z1731,Z5447,Z1731,Z1731⟩,⟨(R u116 Z2695 116),(R u61 Z6335 61),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3947,Z7078,Z3947,Z3947⟩⟩,⟨⟨Z764,(R (R Z4994 u45 45) u78 78),Z764,Z764⟩,⟨Z1914,(R Z5640 u96 96),Z1914,Z1914⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4246 u86 86),Z7202,(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4598 u107 107),(R Z7448 u28 28),(R u84 Z187 84)⟩,⟨(R u93 Z1067 93),(R (R Z5264 u53 53) u86 86),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u106 Z2177 106),(R (R Z5791 u45 45) u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3471,Z6865,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R Z4773 u86 86),Z7660,(R u1 Z392 1)⟩,⟨(R u84 Z1429 84),(R (R Z5365 u45 45) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5864 u53 53),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3719,Z6979,Z3719,Z3719⟩⟩,⟨⟨Z590,(R Z4888 u63 63),Z7845,Z590⟩,⟨Z1770,(R Z5490 u53 53),Z1770,Z1770⟩,⟨Z2761,(R u61 (R Z6539 u28 28) 61),Z2761,Z2761⟩,⟨Z4022,Z7103,Z4022,Z4022⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5027 u78 78) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨Z3254,Z6780,Z3254,Z3254⟩,⟨(R Z4288 u90 90),Z7244,(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4302 u90 90),(R Z7253 u28 28),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z5032 u45 45) u53 53) u78 78),Z811,Z811⟩,⟨Z1977,(R Z5677 u107 107),Z1977,Z1977⟩,⟨(R (R Z3259 u125 125) u128 128),Z6785,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4621 u45 45),Z7463,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5278 u86 86) u107 107),Z1088,Z1088⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5796 u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3495,Z6875,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4780 u53 53) u86 86),(R Z7690 u28 28),(R u65 Z422 65)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R Z5371 u90 90),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨Z2485,(R Z5869 u53 53),Z2485,Z2485⟩,⟨Z3760,Z6988,Z3760,Z3760⟩⟩,⟨⟨Z597,(R Z4893 u63 63),Z597,Z597⟩,⟨Z1787,Z5497,Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),(R u61 (R Z6567 u28 28) 61),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4038,Z7121,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4422 u96 96),Z7284,(R u65 Z28 65)⟩,⟨Z873,(R (R Z5050 u63 63) u78 78),Z873,Z873⟩,⟨(R u71 Z2019 71),Z5695,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,Z6807,Z3337,Z3337⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4650,(R Z7526 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1165 71),(R Z5296 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2260,(R (R Z5815 u63 63) u107 107),Z2260,Z2260⟩,⟨Z3563,Z6903,Z3563,Z3563⟩⟩,⟨⟨Z493,(R Z4809 u53 53),Z7724,Z493⟩,⟨(R u93 Z1592 93),(R Z5398 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2550 121),(R u61 Z6039 61),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3823,Z7028,Z3823,Z3823⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4934 u78 78) u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1829,(R (R Z5597 u63 63) u96 96),Z1829,Z1829⟩,⟨Z2866,Z6722,Z2866,Z2866⟩,⟨(R Z4099 u78 78),Z7149,(R Z4099 u78 78),(R Z4099 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,Z7380,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R Z5210 u86 86),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2053,(R (R Z5724 u63 63) u107 107),Z2053,Z2053⟩,⟨Z3388,Z6831,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z330 71),(R Z4689 u63 63),(R Z7590 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5321 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5832 u45 45) u53 53),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3618,Z6928,Z3618,Z3618⟩⟩,⟨⟨Z546,Z4843,(R Z7753 u28 28),Z546⟩,⟨(R u65 Z1694 65),(R Z5415 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R u61 (R Z6195 u28 28) 61),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3866,(R Z7058 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z739 71),(R Z4960 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1864 116),(R (R Z5626 u45 45) u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2911 116),Z6742,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R Z4219 u86 86) u107 107),Z7185,(R (R Z4219 u86 86) u107 107),(R (R Z4219 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4510 u63 63),(R Z7424 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5250 u45 45) u86 86),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2079,(R Z5742 u63 63),Z2079,Z2079⟩,⟨Z3441,Z6849,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z362 71),(R Z4739 u78 78),Z7622,(R u71 Z362 71)⟩,⟨Z1374,(R (R (R Z5351 u63 63) u90 90) u96 96),Z1374,Z1374⟩,⟨Z2443,(R (R Z5849 u53 53) u63 63),Z2443,Z2443⟩,⟨Z3668,Z6963,Z3668,Z3668⟩⟩,⟨⟨Z575,(R (R Z4875 u63 63) u107 107),Z7808,Z575⟩,⟨(R u106 Z1749 106),(R Z5476 u107 107),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z6383 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z3983 u86 86),Z7084,(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩,⟨⟨Z772,(R (R Z5001 u63 63) u78 78),Z772,Z772⟩,⟨Z1923,(R (R Z5648 u53 53) u96 96),Z1923,Z1923⟩,⟨(R u121 Z3059 121),Z6760,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4254 u90 90),Z7211,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4310 u63 63) u90 90),Z7258,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z5036 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),(R Z5681 u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4628 u45 45),Z7470,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5283 u86 86) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,(R (R Z5801 u63 63) u107 107),Z2207,Z2207⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4786 u90 90) u96 96),(R Z7694 u28 28),(R u65 Z430 65)⟩,⟨(R u93 Z1485 93),(R (R Z5384 u90 90) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2501 u110 110) u128 128),(R u61 Z5959 61),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3764,(R Z6994 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4900 u53 53) u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1813 u107 107),(R Z5502 u63 63),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u53 53),(R u61 Z6639 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z4044,Z7127,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4438 u45 45) u96 96),(R Z7297 u28 28),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R Z5055 u63 63) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2030,(R Z5701 u63 63),Z2030,Z2030⟩,⟨Z3353,Z6811,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),Z4666,Z7541,(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5304 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2280 106),(R (R Z5819 u45 45) u53 53),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3569,(R Z6907 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z503,(R (R Z4829 u96 96) u107 107),(R Z7734 u28 28),Z503⟩,⟨Z1598,(R (R Z5402 u63 63) u90 90),Z1598,Z1598⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R u61 (R Z6063 u28 28) 61),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3828,Z7039,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4939 u78 78) u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R Z5605 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2873,Z6726,Z2873,Z2873⟩,⟨(R Z4111 u78 78),Z7154,(R Z4111 u78 78),(R Z4111 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4483 u45 45),(R Z7401 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R (R Z5218 u53 53) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2061,(R (R Z5728 u45 45) u53 53),Z2061,Z2061⟩,⟨Z3415,Z6835,Z3415,Z3415⟩⟩,⟨⟨Z334,(R Z4706 u63 63),Z7601,Z334⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5325 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2401,(R (R Z5836 u45 45) u63 63),Z2401,Z2401⟩,⟨Z3632,Z6935,Z3632,Z3632⟩⟩,⟨⟨Z551,(R Z4848 u63 63),(R Z7762 u28 28),Z551⟩,⟨(R u65 Z1701 65),(R Z5432 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),(R u61 (R Z6255 u28 28) 61),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3895,Z7069,Z3895,Z3895⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4983 u45 45) u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,(R (R Z5630 u45 45) u96 96),Z1898,Z1898⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4227 u86 86),(R Z7192 u28 28),(R Z4227 u86 86),(R Z4227 u86 86)⟩⟩⟩,⟨⟨⟨Z141,Z4526,Z7439,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5254 u53 53) u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5748 u53 53),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3454,Z6855,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4747 u53 53) u78 78),Z7629,(R u71 Z367 71)⟩,⟨Z1388,(R Z5356 u90 90),Z1388,Z1388⟩,⟨Z2451,Z5854,Z2451,Z2451⟩,⟨Z3675,Z6967,Z3675,Z3675⟩⟩,⟨⟨Z581,(R Z4881 u45 45),Z7819,Z581⟩,⟨(R u106 Z1756 106),(R Z5483 u45 45),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 Z6435 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z3998 u96 96),Z7095,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩,⟨⟨Z778,(R Z5009 u78 78),Z778,Z778⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5652 u63 63) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6766,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z4270 u90 90),Z7223,(R Z4270 u90 90),(R Z4270 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u107 107),Z7267,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5041 u63 63) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),(R Z5685 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩,⟨⟨Z267,(R Z4638 u45 45),Z7494,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5287 u45 45) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z5805 u107 107),Z2242,Z2242⟩,⟨Z3528,(R Z6891 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z446,(R (R Z4791 u45 45) u90 90),Z7708,Z446⟩,⟨Z1553,(R (R (R Z5389 u63 63) u90 90) u107 107),Z1553,Z1553⟩,⟨(R (R Z2506 u110 110) u128 128),(R u61 Z5987 61),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3780,Z7004,Z3780,Z3780⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1817 u107 107),(R Z5507 u63 63),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2853,Z6714,Z2853,Z2853⟩,⟨(R (R Z4059 u78 78) u90 90),(R Z7132 u28 28),(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4447 u96 96),Z7328,(R u1 Z37 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5197 u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨Z3373,Z6815,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R Z4672 u63 63),Z7557,(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5309 u53 53) u63 63) u86 86),Z1182,Z1182⟩,⟨(R u106 Z2284 106),(R Z5823 u45 45),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3579,Z6912,Z3579,Z3579⟩⟩,⟨⟨Z515,(R (R Z4834 u53 53) u96 96),(R Z7743 u28 28),Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5406 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R u61 Z6087 61),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3854,Z7045,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4944 u45 45) u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1846,(R (R Z5618 u96 96) u107 107),Z1846,Z1846⟩,⟨Z2877,Z6731,Z2877,Z2877⟩,⟨(R (R Z4190 u86 86) u90 90),Z7163,(R (R Z4190 u86 86) u90 90),(R (R Z4190 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4494,Z7407,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5238 u86 86) u96 96) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2070,Z5732,Z2070,Z2070⟩,⟨Z3425,(R Z6840 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4719 u53 53) u63 63),Z7607,(R u7 Z338 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z5343 u90 90) u96 96) u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2425 u45 45) u63 63),Z5840,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3649,Z6940,Z3649,Z3649⟩⟩,⟨⟨Z559,(R Z4855 u53 53),Z7769,Z559⟩,⟨Z1712,(R (R Z5439 u53 53) u96 96),Z1712,Z1712⟩,⟨Z2665,(R u61 (R Z6311 u28 28) 61),Z2665,Z2665⟩,⟨Z3915,Z7075,Z3915,Z3915⟩⟩,⟨⟨Z754,(R (R Z4989 u78 78) u96 96),Z754,Z754⟩,⟨Z1903,(R Z5636 u96 96),Z1903,Z1903⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4239 u53 53) u86 86),Z7197,(R (R Z4239 u53 53) u86 86),(R (R Z4239 u53 53) u86 86)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4547,(R Z7445 u28 28),(R u84 Z181 84)⟩,⟨(R u93 Z1060 93),(R (R Z5260 u45 45) u86 86),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2128 121),(R Z5752 u63 63),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3465,Z6860,Z3465,Z3465⟩⟩,⟨⟨Z386,(R (R Z4768 u86 86) u90 90),(R Z7645 u28 28),Z386⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨Z2459,Z5860,Z2459,Z2459⟩,⟨Z3696,Z6975,Z3696,Z3696⟩⟩,⟨⟨Z585,(R Z4885 u53 53),Z7829,Z585⟩,⟨Z1765,(R (R Z5487 u45 45) u63 63),Z1765,Z1765⟩,⟨(R u116 Z2713 116),(R u61 Z6507 61),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z4014 u107 107),Z7100,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨Z791,(R (R Z5022 u78 78) u107 107),Z791,Z791⟩,⟨Z1951,Z5657,Z1951,Z1951⟩,⟨(R u116 Z3106 116),Z6774,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4283 u45 45) u90 90),Z7240,(R (R Z4283 u45 45) u90 90),(R (R Z4283 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u53 53),Z7274,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5045 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z5690,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3327,Z6799,Z3327,Z3327⟩⟩,⟨⟨Z286,(R Z4644 u45 45),Z7515,Z286⟩,⟨(R u7 Z1148 7),(R (R (R Z5291 u45 45) u63 63) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R (R Z5810 u63 63) u107 107),Z2250,Z2250⟩,⟨Z3534,Z6896,Z3534,Z3534⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4795 u53 53) u90 90),Z7715,(R Z462 u42 42)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5394 u45 45) u90 90),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u121 Z2542 121),(R u61 Z6011 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,Z7018,Z3789,Z3789⟩⟩,⟨⟨Z657,(R (R (R Z4929 u45 45) u78 78) u86 86),Z657,Z657⟩,⟨Z1822,(R Z5591 u96 96),Z1822,Z1822⟩,⟨Z2859,Z6718,Z2859,Z2859⟩,⟨(R Z4078 u78 78),Z7140,(R Z4078 u78 78),(R Z4078 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4462 u96 96),(R Z7356 u28 28),(R u1 Z41 1)⟩,⟨Z935,(R (R (R Z5204 u53 53) u86 86) u90 90),Z935,Z935⟩,⟨Z2048,(R Z5718 u107 107),Z2048,Z2048⟩,⟨Z3382,Z6822,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),Z4682,Z7580,(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5315 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2332,(R (R Z5827 u45 45) u63 63),Z2332,Z2332⟩,⟨Z3614,Z6920,Z3614,Z3614⟩⟩,⟨⟨(R Z541 u107 107),Z4838,(R Z7748 u28 28),(R Z541 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5411 u63 63) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R u61 Z6143 61),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3861,Z7049,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4949 u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1858 116),(R (R Z5622 u96 96) u107 107),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6737,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4205 u86 86),Z7173,(R Z4205 u86 86),(R Z4205 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4505,Z7416,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5243 u53 53) u86 86) u96 96),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2074,Z5736,Z2074,Z2074⟩,⟨Z3433,(R Z6844 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z342 7),(R Z4730 u63 63),Z7613,(R u7 Z342 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5347 u90 90) u96 96),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2431,Z5845,Z2431,Z2431⟩,⟨Z3658,Z6954,Z3658,Z3658⟩⟩,⟨⟨(R Z569 u28 28),(R Z4869 u107 107),Z7787,(R Z569 u28 28)⟩,⟨(R Z1734 u42 42),(R Z5450 u53 53),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R u61 Z6351 61),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3963,Z7079,Z3963,Z3963⟩⟩,⟨⟨Z765,(R Z4995 u78 78),Z765,Z765⟩,⟨Z1919,(R Z5641 u96 96),Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4247 u86 86),Z7203,(R Z4247 u86 86),(R Z4247 u86 86)⟩⟩⟩,⟨⟨⟨Z189,(R Z4602 u107 107),(R Z7449 u28 28),Z189⟩,⟨(R Z1072 u86 86),(R Z5265 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R Z5792 u45 45) u53 53) u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3472,Z6866,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u86 86) u107 107),Z7663,(R u1 Z398 1)⟩,⟨Z1430,(R Z5366 u90 90),Z1430,Z1430⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5865 u53 53) u63 63),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3750,(R Z6982 u28 28),Z3750,Z3750⟩⟩,⟨⟨Z591,Z4889,Z591,Z591⟩,⟨Z1771,(R Z5493 u63 63),Z1771,Z1771⟩,⟨Z2764,(R u61 (R Z6543 u28 28) 61),Z2764,Z2764⟩,⟨Z4023,Z7106,Z4023,Z4023⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5028 u63 63) u78 78) u107 107),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5662 u63 63),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3255,Z6781,Z3255,Z3255⟩,⟨(R Z4290 u90 90),(R Z7248 u28 28),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4303 u90 90),(R Z7254 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z5033 u45 45) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z5678 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6786,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u45 45),Z7464,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5279 u86 86) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R (R Z5798 u53 53) u107 107),Z2194,Z2194⟩,⟨Z3498,Z6877,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R Z4781 u86 86),(R Z7691 u28 28),(R u65 Z424 65)⟩,⟨(R u94 (R u93 Z1478 93) 94),(R (R Z5372 u63 63) u90 90),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨Z2487,(R (R Z5870 u53 53) u63 63),Z2487,Z2487⟩,⟨Z3761,Z6989,Z3761,Z3761⟩⟩,⟨⟨Z598,Z4895,Z598,Z598⟩,⟨Z1788,(R Z5498 u63 63),Z1788,Z1788⟩,⟨(R Z2771 u125 125),(R u61 Z6603 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4039,Z7122,Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4426 u96 96),Z7287,(R u65 Z29 65)⟩,⟨Z882,(R (R Z5052 u53 53) u78 78),Z882,Z882⟩,⟨(R u71 Z2021 71),Z5696,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3339,(R Z6808 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),Z4654,(R Z7527 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z5299 u53 53) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,(R (R Z5816 u63 63) u107 107),Z2261,Z2261⟩,⟨Z3564,Z6904,Z3564,Z3564⟩⟩,⟨⟨Z496,(R Z4812 u63 63),Z7727,Z496⟩,⟨(R u93 Z1594 93),(R (R Z5399 u53 53) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2551 121),(R u61 Z6043 61),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3824,Z7030,Z3824,Z3824⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4935 u78 78) u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,(R (R Z5599 u96 96) u107 107),Z1831,Z1831⟩,⟨Z2868,Z6723,Z2868,Z2868⟩,⟨(R Z4102 u78 78),Z7151,(R Z4102 u78 78),(R Z4102 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4478 u107 107),Z7398,(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R (R Z5214 u45 45) u86 86),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2054,(R Z5725 u45 45),Z2054,Z2054⟩,⟨Z3390,Z6832,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z331 71),(R Z4691 u63 63),(R Z7592 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5322 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5833 u45 45) u53 53),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3619,Z6932,Z3619,Z3619⟩⟩,⟨⟨Z547,(R Z4845 u53 53),(R Z7755 u28 28),Z547⟩,⟨(R u65 Z1695 65),(R (R Z5416 u63 63) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R u61 Z6203 61),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨Z3868,Z7061,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4962 u53 53) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1866,(R (R Z5627 u45 45) u96 96),Z1866,Z1866⟩,⟨Z2914,Z6743,Z2914,Z2914⟩,⟨(R (R Z4221 u45 45) u86 86),Z7188,(R (R Z4221 u45 45) u86 86),(R (R Z4221 u45 45) u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4511 u63 63),(R Z7434 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5251 u86 86),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2080,Z5744,Z2080,Z2080⟩,⟨Z3443,Z6851,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4743 u45 45) u78 78),Z7623,(R u71 Z363 71)⟩,⟨Z1377,(R Z5352 u90 90),Z1377,Z1377⟩,⟨(R Z2448 u107 107),Z5850,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3670,Z6964,Z3670,Z3670⟩⟩,⟨⟨Z576,(R Z4877 u45 45),Z7809,Z576⟩,⟨Z1750,(R (R Z5477 u53 53) u107 107),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2702 84) 116),(R u61 Z6387 61),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨(R Z3986 u90 90),Z7087,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨Z774,(R (R Z5004 u45 45) u78 78),Z774,Z774⟩,⟨Z1924,(R (R (R Z5649 u53 53) u63 63) u96 96),Z1924,Z1924⟩,⟨(R Z3069 u107 107),Z6761,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4262 u90 90) u96 96),(R Z7217 u28 28),(R (R Z4262 u90 90) u96 96),(R (R Z4262 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4311 u63 63) u90 90),Z7261,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5037 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5682 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4630 u45 45),Z7471,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5284 u63 63) u86 86) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z5802 u107 107),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3517,Z6886,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R Z4787 u90 90),Z7698,(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),(R (R Z5385 u90 90) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2502 u110 110),(R u61 Z5963 61),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3775,(R Z6996 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4901,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1814,(R Z5503 u53 53),Z1814,Z1814⟩,⟨(R Z2850 u63 63),(R u61 Z6651 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4046 u63 63),(R Z7129 u28 28),(R Z4046 u63 63),(R Z4046 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4440 u45 45) u96 96),Z7298,(R u65 Z33 65)⟩,⟨(R Z888 u20 20),(R (R Z5056 u63 63) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2035,(R Z5702 u53 53),Z2035,Z2035⟩,⟨Z3355,Z6812,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),Z4667,Z7547,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5305 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2281 106),(R Z5820 u45 45),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3570,Z6909,Z3570,Z3570⟩⟩,⟨⟨Z509,(R (R Z4830 u45 45) u96 96),(R Z7735 u28 28),Z509⟩,⟨(R Z1604 u96 96),(R Z5403 u90 90),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6067 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3829,Z7040,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4940 u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1841 u52 52),(R Z5606 u96 96),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2874,Z6727,Z2874,Z2874⟩,⟨(R Z4114 u78 78),Z7155,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4484 u45 45),Z7402,(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R Z5220 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2067,(R Z5729 u45 45),Z2067,Z2067⟩,⟨Z3417,Z6836,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z335 7),(R Z4711 u53 53),Z7602,(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5326 u63 63) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2406,(R (R Z5837 u45 45) u63 63),Z2406,Z2406⟩,⟨Z3642,(R Z6936 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z553,(R Z4851 u45 45),(R Z7763 u28 28),Z553⟩,⟨(R u65 Z1703 65),(R (R Z5435 u45 45) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R u61 Z6267 61),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z3899 u78 78),Z7071,(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4985 u78 78) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R (R (R Z5631 u45 45) u63 63) u96 96),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4230 u86 86),Z7193,(R Z4230 u86 86),(R Z4230 u86 86)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4534,Z7440,(R Z162 u20 20)⟩,⟨Z1023,(R Z5255 u86 86),Z1023,Z1023⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5749 u53 53) u63 63),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3455,Z6856,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z368 71),(R Z4748 u78 78),(R Z7633 u28 28),(R u71 Z368 71)⟩,⟨Z1389,(R Z5357 u90 90),Z1389,Z1389⟩,⟨(R Z2452 u107 107),(R Z5857 u53 53),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3677,Z6971,Z3677,Z3677⟩⟩,⟨⟨Z582,(R (R Z4882 u45 45) u63 63),Z7823,Z582⟩,⟨Z1757,(R (R Z5484 u45 45) u53 53),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 (R Z6455 u28 28) 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z3999 u96 96),Z7096,(R Z3999 u96 96),(R Z3999 u96 96)⟩⟩,⟨⟨Z779,(R Z5010 u78 78),Z779,Z779⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5654 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6768,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R (R Z4278 u90 90) u107 107),Z7227,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,Z7268,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z5042 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R (R Z5686 u45 45) u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,(R Z6796 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z268,(R Z4640 u45 45),Z7497,Z268⟩,⟨(R u7 Z1141 7),(R (R (R Z5288 u45 45) u53 53) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,(R (R Z5806 u63 63) u107 107),Z2247,Z2247⟩,⟨Z3530,Z6893,Z3530,Z3530⟩⟩,⟨⟨Z451,(R Z4792 u90 90),Z7709,Z451⟩,⟨Z1558,(R (R Z5390 u45 45) u90 90),Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R u61 (R Z5991 u28 28) 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3782,Z7009,Z3782,Z3782⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4924 u78 78) u86 86) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1818,(R Z5587 u96 96),Z1818,Z1818⟩,⟨Z2854,Z6715,Z2854,Z2854⟩,⟨(R Z4062 u78 78),(R Z7133 u28 28),(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4448 u96 96),Z7346,(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z5200 u45 45) u86 86) u90 90),Z917,Z917⟩,⟨Z2044,(R Z5706 u63 63),Z2044,Z2044⟩,⟨Z3375,Z6817,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z321 71),Z4674,Z7558,(R u71 Z321 71)⟩,⟨Z1191,(R Z5310 u86 86),Z1191,Z1191⟩,⟨Z2286,(R (R Z5824 u45 45) u53 53),Z2286,Z2286⟩,⟨Z3609,Z6913,Z3609,Z3609⟩⟩,⟨⟨Z518,(R Z4835 u96 96),(R Z7744 u28 28),Z518⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5407 u63 63) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),(R u61 Z6099 61),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3858,Z7046,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4945 u78 78) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1847 116),(R (R Z5619 u96 96) u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2878,Z6733,Z2878,Z2878⟩,⟨(R (R Z4191 u86 86) u90 90),Z7164,(R (R Z4191 u86 86) u90 90),(R (R Z4191 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4498 u53 53),Z7412,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5239 u45 45) u86 86) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2071,Z5733,Z2071,Z2071⟩,⟨Z3427,(R Z6841 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z339 7),Z4722,Z7608,(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5344 u45 45) u90 90) u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u63 63),Z5841,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3651,Z6941,Z3651,Z3651⟩⟩,⟨⟨Z561,Z4856,Z7772,Z561⟩,⟨Z1718,(R (R Z5442 u63 63) u96 96),Z1718,Z1718⟩,⟨(R u116 Z2693 116),(R u61 Z6323 61),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3927,Z7076,Z3927,Z3927⟩⟩,⟨⟨Z758,(R (R (R Z4990 u63 63) u78 78) u96 96),Z758,Z758⟩,⟨Z1905,(R (R Z5637 u63 63) u96 96),Z1905,Z1905⟩,⟨(R u121 Z2963 121),Z6752,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4243 u86 86),Z7198,(R Z4243 u86 86),(R Z4243 u86 86)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4590 u45 45) u107 107),(R Z7446 u28 28),(R u84 Z184 84)⟩,⟨Z1062,(R Z5261 u86 86),Z1062,Z1062⟩,⟨(R u106 Z2164 106),(R (R Z5789 u45 45) u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3469,Z6862,Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z4771 u86 86) u96 96),(R Z7647 u28 28),Z387⟩,⟨Z1393,(R (R Z5362 u63 63) u90 90),Z1393,Z1393⟩,⟨Z2461,(R Z5861 u63 63),Z2461,Z2461⟩,⟨Z3716,Z6976,Z3716,Z3716⟩⟩,⟨⟨Z587,Z4886,Z7837,Z587⟩,⟨Z1767,Z5488,Z1767,Z1767⟩,⟨Z2757,(R u61 Z6515 61),Z2757,Z2757⟩,⟨(R Z4018 u45 45),Z7101,(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩,⟨⟨Z802,(R (R Z5023 u78 78) u107 107),Z802,Z802⟩,⟨Z1954,(R Z5659 u53 53),Z1954,Z1954⟩,⟨(R u116 Z3117 116),Z6775,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4284 u45 45) u90 90),Z7241,(R (R Z4284 u45 45) u90 90),(R (R Z4284 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,Z7275,(R u65 Z25 65)⟩,⟨Z859,(R (R Z5046 u63 63) u78 78),Z859,Z859⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,Z6801,Z3328,Z3328⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4646 u45 45) u63 63),Z7517,(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1149 7),(R Z5292 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,(R (R Z5812 u53 53) u107 107),Z2251,Z2251⟩,⟨Z3545,Z6898,Z3545,Z3545⟩⟩,⟨⟨(R u106 Z470 106),(R Z4796 u90 90),Z7718,(R u106 Z470 106)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5395 u45 45) u90 90),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u121 Z2544 121),(R u61 Z6015 61),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3818,Z7019,Z3818,Z3818⟩⟩,⟨⟨Z663,(R (R Z4930 u78 78) u86 86),Z663,Z663⟩,⟨Z1823,(R Z5592 u96 96),Z1823,Z1823⟩,⟨Z2860,Z6719,Z2860,Z2860⟩,⟨(R (R Z4086 u78 78) u107 107),Z7141,(R (R Z4086 u78 78) u107 107),(R (R Z4086 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4463 u96 96),Z7373,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R (R Z5205 u86 86) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2049,(R Z5719 u107 107),Z2049,Z2049⟩,⟨Z3384,Z6828,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),Z4683,Z7581,(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R (R Z5318 u90 90) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2334,(R Z5829 u45 45),Z2334,Z2334⟩,⟨Z3615,(R Z6922 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z543 u107 107),(R Z4840 u107 107),(R Z7749 u28 28),(R Z543 u107 107)⟩,⟨(R (R Z1680 u41 41) u49 49),(R (R Z5412 u53 53) u90 90),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2613,(R u61 Z6151 61),Z2613,Z2613⟩,⟨Z3862,Z7050,Z3862,Z3862⟩⟩,⟨⟨Z728,(R (R Z4950 u78 78) u90 90),Z728,Z728⟩,⟨(R u116 Z1861 116),(R (R Z5623 u96 96) u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6738 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4206 u86 86),Z7179,(R Z4206 u86 86),(R Z4206 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,Z7418,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5244 u86 86) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2076,(R Z5739 u53 53),Z2076,Z2076⟩,⟨Z3434,(R Z6845 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z343 7),(R Z4731 u63 63),Z7614,(R u7 Z343 7)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z5348 u53 53) u90 90) u96 96),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2435,(R Z5846 u63 63),Z2435,Z2435⟩,⟨Z3661,Z6955,Z3661,Z3661⟩⟩,⟨⟨(R Z571 u28 28),(R Z4870 u107 107),Z7798,(R Z571 u28 28)⟩,⟨(R u106 Z1740 106),Z5458,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2697 116),(R u61 (R Z6363 u28 28) 61),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z3971 u63 63),Z7081,(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩,⟨⟨Z768,(R Z4996 u78 78),Z768,Z768⟩,⟨Z1920,(R (R Z5642 u63 63) u96 96),Z1920,Z1920⟩,⟨(R u121 Z3048 121),Z6757,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4248 u86 86),Z7204,(R Z4248 u86 86),(R Z4248 u86 86)⟩⟩⟩,⟨⟨⟨Z194,(R Z4610 u107 107),(R Z7450 u28 28),Z194⟩,⟨Z1077,(R Z5266 u86 86),Z1077,Z1077⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z5793 u45 45) u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3488,Z6869,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4776 u45 45) u86 86),Z7668,(R u65 Z415 65)⟩,⟨(R u84 Z1440 84),(R Z5367 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5866,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3756,Z6983,Z3756,Z3756⟩⟩,⟨⟨Z593,(R Z4890 u53 53),Z593,Z593⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R (R Z2766 u118 118) u125 125),(R u61 (R Z6551 u28 28) 61),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4026,Z7107,Z4026,Z4026⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5029 u45 45) u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5672 u45 45) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3256,Z6782,Z3256,Z3256⟩,⟨(R Z4291 u90 90),(R Z7249 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4304 u90 90),(R Z7256 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5034 u45 45) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R (R Z5679 u63 63) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6787,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4625 u45 45),Z7465,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5280 u86 86) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,(R Z5799 u107 107),Z2196,Z2196⟩,⟨Z3501,Z6878,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u86 86),(R Z7692 u28 28),(R u65 Z427 65)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨Z2489,(R (R Z5871 u53 53) u63 63),Z2489,Z2489⟩,⟨Z3762,(R Z6992 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z599,(R Z4897 u63 63),Z599,Z599⟩,⟨Z1790,(R Z5499 u53 53),Z1790,Z1790⟩,⟨Z2825,(R u61 Z6611 61),Z2825,Z2825⟩,⟨Z4042,Z7123,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4434 u96 96) u107 107),Z7289,(R u65 Z30 65)⟩,⟨Z884,(R (R (R Z5053 u53 53) u63 63) u78 78),Z884,Z884⟩,⟨(R u71 Z2022 71),(R Z5697 u63 63),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z6809,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),Z4662,Z7532,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5301 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,(R Z5817 u45 45),Z2262,Z2262⟩,⟨Z3566,Z6905,Z3566,Z3566⟩⟩,⟨⟨Z497,(R Z4826 u96 96),Z7729,Z497⟩,⟨(R u93 Z1595 93),(R Z5400 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2556,(R u61 Z6047 61),Z2556,Z2556⟩,⟨Z3825,Z7031,Z3825,Z3825⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4936 u63 63) u78 78) u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1833,(R Z5602 u96 96),Z1833,Z1833⟩,⟨Z2869,Z6724,Z2869,Z2869⟩,⟨(R (R Z4106 u53 53) u78 78),Z7152,(R (R Z4106 u53 53) u78 78),(R (R Z4106 u53 53) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4481 u45 45),Z7399,(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R Z5215 u86 86),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2058,(R Z5726 u45 45),Z2058,Z2058⟩,⟨Z3412,Z6833,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z332 71),Z4698,(R Z7593 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R Z5323 u53 53) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5834 u45 45) u53 53) u63 63),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩,⟨⟨Z548,Z4846,(R Z7759 u28 28),Z548⟩,⟨(R u65 Z1698 65),(R (R Z5417 u63 63) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),(R u61 Z6215 61),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3875,Z7065,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4979 u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R (R (R Z5628 u45 45) u53 53) u96 96),Z1871,Z1871⟩,⟨(R u116 Z2923 116),Z6744,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4223 u45 45) u86 86),Z7189,(R (R Z4223 u45 45) u86 86),(R (R Z4223 u45 45) u86 86)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4512 u63 63),Z7436,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5252 u86 86),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2081,Z5745,Z2081,Z2081⟩,⟨Z3446,Z6852,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z364 71),(R Z4745 u78 78),Z7624,(R u71 Z364 71)⟩,⟨Z1378,(R (R Z5354 u90 90) u107 107),Z1378,Z1378⟩,⟨(R Z2449 u107 107),(R Z5851 u63 63),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3672,Z6965,Z3672,Z3672⟩⟩,⟨⟨Z577,(R (R Z4879 u45 45) u53 53),Z7812,Z577⟩,⟨(R u106 Z1752 106),(R Z5481 u45 45),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 (R Z6411 u28 28) 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R Z3988 u90 90),Z7088,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨Z776,(R Z5006 u78 78),Z776,Z776⟩,⟨Z1928,(R Z5650 u96 96),Z1928,Z1928⟩,⟨Z3071,Z6763,Z3071,Z3071⟩,⟨(R (R Z4263 u90 90) u96 96),Z7219,(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4318 u96 96),Z7262,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z5038 u53 53) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R (R Z5683 u45 45) u53 53),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z6792,Z3319,Z3319⟩⟩,⟨⟨Z247,(R (R Z4635 u45 45) u53 53),Z7474,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5285 u45 45) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z5803 u53 53) u107 107),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩,⟨⟨Z436,(R Z4788 u90 90),Z7705,Z436⟩,⟨(R u93 Z1490 93),(R (R (R Z5386 u53 53) u90 90) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2503 u110 110) u128 128),(R u61 Z5971 61),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3776,(R Z6997 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u93 Z637 93),(R Z4902 u63 63),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1815 u107 107),(R Z5504 u53 53),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R u61 Z6675 61),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨(R (R Z4055 u78 78) u86 86),(R Z7130 u28 28),(R (R Z4055 u78 78) u86 86),(R (R Z4055 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4442 u96 96),Z7300,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R (R Z5193 u86 86) u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2038,(R Z5703 u53 53),Z2038,Z2038⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),(R Z4670 u63 63),Z7548,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5306 u63 63) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2282 106),(R Z5821 u45 45),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3572,Z6910,Z3572,Z3572⟩⟩,⟨⟨Z512,(R Z4831 u96 96),(R Z7737 u28 28),Z512⟩,⟨Z1614,(R (R Z5404 u53 53) u90 90),Z1614,Z1614⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z6075 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3830,Z7042,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4941 u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1843 u52 52),(R (R Z5607 u63 63) u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2875,Z6728,Z2875,Z2875⟩,⟨(R Z4115 u78 78),Z7157,(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4486,Z7403,(R u65 Z68 65)⟩,⟨Z969,(R (R Z5235 u86 86) u96 96),Z969,Z969⟩,⟨Z2068,(R Z5730 u45 45),Z2068,Z2068⟩,⟨Z3422,Z6838,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z336 7),(R Z4715 u53 53),Z7604,(R u7 Z336 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5340 u90 90) u96 96),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2408,Z5838,Z2408,Z2408⟩,⟨Z3645,Z6938,Z3645,Z3645⟩⟩,⟨⟨Z555,Z4852,(R Z7765 u28 28),Z555⟩,⟨(R u65 Z1704 65),(R Z5437 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R u61 Z6295 61),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z3907 u86 86),(R Z7072 u28 28),(R Z3907 u86 86),(R Z3907 u86 86)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4986 u78 78) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1900,(R Z5632 u96 96),Z1900,Z1900⟩,⟨(R u121 Z2957 121),Z6749,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4231 u86 86),Z7194,(R Z4231 u86 86),(R Z4231 u86 86)⟩⟩⟩,⟨⟨⟨Z163,Z4542,Z7441,Z163⟩,⟨(R Z1044 u29 29),(R Z5256 u86 86),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5750,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3456,Z6858,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z369 71),(R Z4749 u78 78),Z7636,(R u71 Z369 71)⟩,⟨Z1390,(R (R Z5359 u53 53) u90 90),Z1390,Z1390⟩,⟨(R Z2453 u107 107),(R Z5858 u53 53),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3689,(R Z6972 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z583,Z4883,Z7824,Z583⟩,⟨(R u106 Z1758 106),(R Z5485 u45 45),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R u61 Z6471 61),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4002,(R Z7097 u28 28),Z4002,Z4002⟩⟩,⟨⟨Z780,(R (R Z5011 u63 63) u78 78),Z780,Z780⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5655 u45 45),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6769 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4281 u45 45) u90 90),Z7230,(R (R Z4281 u45 45) u90 90),(R (R Z4281 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,Z7271,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z5043 u53 53) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z5687,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3325,Z6797,Z3325,Z3325⟩⟩,⟨⟨Z269,(R Z4642 u45 45),(R Z7502 u28 28),Z269⟩,⟨(R u7 Z1143 7),(R (R Z5289 u45 45) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R (R Z5807 u53 53) u107 107),Z2248,Z2248⟩,⟨Z3531,Z6894,Z3531,Z3531⟩⟩,⟨⟨Z452,(R Z4793 u90 90),Z7713,Z452⟩,⟨Z1559,(R (R Z5391 u45 45) u90 90),Z1559,Z1559⟩,⟨(R u121 Z2538 121),(R u61 Z6003 61),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3783,Z7016,Z3783,Z3783⟩⟩,⟨⟨Z653,(R (R Z4925 u78 78) u86 86),Z653,Z653⟩,⟨Z1819,(R (R Z5589 u96 96) u107 107),Z1819,Z1819⟩,⟨Z2855,Z6716,Z2855,Z2855⟩,⟨(R (R Z4071 u78 78) u96 96),(R Z7136 u28 28),(R (R Z4071 u78 78) u96 96),(R (R Z4071 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4455 u53 53) u96 96),Z7349,(R u1 Z39 1)⟩,⟨Z928,(R (R Z5201 u86 86) u90 90),Z928,Z928⟩,⟨Z2045,(R Z5707 u63 63),Z2045,Z2045⟩,⟨Z3378,Z6818,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z322 71),Z4676,Z7561,(R u71 Z322 71)⟩,⟨Z1197,(R (R Z5312 u63 63) u86 86),Z1197,Z1197⟩,⟨Z2287,(R Z5825 u45 45),Z2287,Z2287⟩,⟨Z3611,Z6914,Z3611,Z3611⟩⟩,⟨⟨Z520,(R Z4836 u96 96),(R Z7745 u28 28),Z520⟩,⟨Z1659,(R (R Z5408 u53 53) u90 90),Z1659,Z1659⟩,⟨Z2596,(R u61 Z6115 61),Z2596,Z2596⟩,⟨Z3859,Z7047,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4946 u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1849,(R (R Z5620 u96 96) u107 107),Z1849,Z1849⟩,⟨Z2888,Z6734,Z2888,Z2888⟩,⟨(R (R Z4202 u86 86) u96 96),Z7166,(R (R Z4202 u86 86) u96 96),(R (R Z4202 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨Z87,(R Z4499 u53 53),(R Z7413 u28 28),Z87⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5240 u86 86) u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2072,(R Z5734 u53 53),Z2072,Z2072⟩,⟨Z3428,(R Z6842 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z340 7),Z4723,Z7609,(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5345 u90 90) u96 96),Z1341,Z1341⟩,⟨Z2429,(R Z5842 u63 63),Z2429,Z2429⟩,⟨Z3653,Z6942,Z3653,Z3653⟩⟩,⟨⟨Z564,Z4857,Z7777,Z564⟩,⟨Z1724,(R Z5446 u45 45),Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R u61 Z6331 61),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z3939 u107 107),Z7077,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z761,(R (R Z4993 u78 78) u107 107),Z761,Z761⟩,⟨Z1911,(R (R Z5639 u53 53) u96 96),Z1911,Z1911⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6753,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4244 u86 86),Z7199,(R Z4244 u86 86),(R Z4244 u86 86)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4594 u107 107),(R Z7447 u28 28),(R u84 Z186 84)⟩,⟨(R u93 Z1064 93),(R Z5262 u86 86),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u106 Z2166 106),(R (R Z5790 u45 45) u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3470,Z6864,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R Z4772 u86 86),(R Z7649 u28 28),(R u1 Z389 1)⟩,⟨(R u84 Z1428 84),(R (R Z5364 u90 90) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2463,(R Z5862 u63 63),Z2463,Z2463⟩,⟨Z3718,Z6977,Z3718,Z3718⟩⟩,⟨⟨Z588,Z4887,Z7843,Z588⟩,⟨Z1768,Z5489,Z1768,Z1768⟩,⟨Z2758,(R u61 (R Z6535 u28 28) 61),Z2758,Z2758⟩,⟨(R Z4019 u45 45),Z7102,(R Z4019 u45 45),(R Z4019 u45 45)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5025 u53 53) u78 78) u107 107),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨(R (R Z3120 u122 122) u128 128),Z6779,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨(R Z4286 u90 90),Z7243,(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4362,Z7279,(R u65 Z26 65)⟩,⟨Z864,(R (R Z5047 u53 53) u78 78),Z864,Z864⟩,⟨(R u71 Z2016 71),(R Z5692 u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z6802,Z3333,Z3333⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4648 u45 45) u63 63),Z7518,(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R (R Z5294 u53 53) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,(R (R (R Z5813 u53 53) u63 63) u107 107),Z2252,Z2252⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩,⟨⟨(R u106 Z481 106),(R Z4797 u90 90),Z7719,(R u106 Z481 106)⟩,⟨(R u93 Z1590 93),(R (R (R Z5396 u45 45) u63 63) u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2547 121),(R u61 Z6031 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3820,Z7023,Z3820,Z3820⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4931 u78 78) u86 86),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1825,(R (R Z5594 u53 53) u96 96),Z1825,Z1825⟩,⟨Z2862,Z6720,Z2862,Z2862⟩,⟨(R Z4094 u78 78),Z7145,(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4466 u63 63) u96 96),Z7378,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z5206 u86 86) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2050,(R Z5722 u107 107),Z2050,Z2050⟩,⟨Z3385,(R Z6829 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),Z4686,Z7584,(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R (R Z5319 u45 45) u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2336,(R Z5830 u45 45),Z2336,Z2336⟩,⟨Z3616,Z6925,Z3616,Z3616⟩⟩,⟨⟨(R Z544 u107 107),(R Z4841 u45 45),(R Z7750 u28 28),(R Z544 u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z5413 u53 53) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R u61 Z6175 61),Z2632,Z2632⟩,⟨Z3863,Z7052,Z3863,Z3863⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4951 u63 63) u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1862,(R (R (R Z5624 u63 63) u96 96) u107 107),Z1862,Z1862⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6740,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4207 u86 86),Z7181,(R Z4207 u86 86),(R Z4207 u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4507,Z7419,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5245 u86 86) u96 96),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2077,Z5740,Z2077,Z2077⟩,⟨Z3437,(R Z6847 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4734 u78 78) u86 86),Z7615,(R u7 Z344 7)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5349 u90 90) u96 96),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2437,(R Z5847 u53 53),Z2437,Z2437⟩,⟨Z3663,Z6960,Z3663,Z3663⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4872 u53 53) u107 107),Z7799,(R Z572 u28 28)⟩,⟨(R u106 Z1743 106),(R Z5460 u53 53),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6375 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z3974 u78 78),Z7082,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩,⟨⟨Z770,(R (R Z4998 u53 53) u78 78),Z770,Z770⟩,⟨Z1921,(R Z5645 u96 96),Z1921,Z1921⟩,⟨(R u121 Z3055 121),Z6758,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4250 u63 63) u86 86),Z7208,(R (R Z4250 u63 63) u86 86),(R (R Z4250 u63 63) u86 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4614 u107 107),(R Z7452 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5267 u63 63) u86 86),Z1079,Z1079⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5794 u45 45) u107 107),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3489,Z6870,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),(R Z4777 u86 86),Z7669,(R u65 Z418 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5369 u53 53) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2479 u64 64),(R Z5867 u63 63),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3757,Z6984,Z3757,Z3757⟩⟩,⟨⟨Z594,Z4891,Z594,Z594⟩,⟨Z1779,(R Z5495 u53 53),Z1779,Z1779⟩,⟨(R (R Z2767 u118 118) u125 125),(R u61 (R Z6555 u28 28) 61),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4027,(R Z7118 u28 28),Z4027,Z4027⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5030 u45 45) u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5673 u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3257,(R Z6783 u28 28),Z3257,Z3257⟩,⟨(R (R Z4298 u53 53) u90 90),(R Z7250 u28 28),(R (R Z4298 u53 53) u90 90),(R (R Z4298 u53 53) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30465 ok30465)
