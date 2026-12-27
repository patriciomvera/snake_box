import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s28185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 15235113123) (lf 8265006121918684200988) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 6272586621870053474326) (lf 13356277955) (lf 13356277955)) (lf 15369789635)) (node (node (lf 221195) (lf 1105931) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 7822284278442500816950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1663051) (lf 876645)) (node (node (lf 1204243) (lf 837769595309211702) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1035944469642133588) (lf 1466419) (lf 1466419)) (lf 14027448525) (lf 25233924214)) (node (node (lf 1279039888305635340) (lf 100067638165556) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 7674512144379207122956) (lf 105015911211163) (lf 105015911211163)) (lf 122610379350171) (lf 3227927))) (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 14295802051) (lf 936849888300892192) (lf 14295802051) (lf 14295802051)) (lf 1099005867796758692)) (node (node (lf 112711552835717) (lf 12886007872) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 1116992771199991862) (lf 97318390292621) (lf 97318390292621)) (lf 44535388921925) (lf 16040911055)) (node (node (lf 46732801187861) (lf 105562176880704) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 1026943867457142880) (lf 169328347856916) (lf 169328347856916)) (lf 14295916691) (lf 17248805055)) (node (node (lf 8117414157133615939732) (lf 12214681654) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 6494019602851450667020) (lf 12684992669) (lf 12684992669)) (lf 15101305037) (lf 3277089))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 963864885774172204) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 7453277332776530870314) (lf 1630279) (lf 1630279)) (lf 131407143526599)) (node (node (lf 1187979) (lf 1138800) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 954868681635692608) (lf 4228243499) (lf 4228243499)) (lf 936861435992506508) (lf 2007251)) (node (node (lf 954862087519248516) (lf 125353654567012) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841255) (lf 5460866824533992112136) (lf 105015642841255) (lf 105015642841255)) (lf 47834326425623) (lf 3187075)) (node (node (lf 53330676293663) (lf 125358553464916) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575607) (lf 8559964871516177481748) (lf 12953575607) (lf 12953575607)) (lf 123710025195727) (lf 3211569))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 15637880997) (lf 9150422829054728552500) (lf 15637880997) (lf 15637880997)) (lf 1712327) (lf 66528037642341)) (node (node (lf 3288473609) (lf 819749699241558060) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 963882477960216652) (lf 35737416622125) (lf 35737416622125)) (lf 14027448519) (lf 8121147447)) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 891813890416492552) (lf 16711622839) (lf 16711622839)) (lf 1761493) (lf 3195149)) (node (node (lf 123158188531856) (lf 15301689444) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115557171361) (lf 6494019607249497178132) (lf 106115557171361) (lf 106115557171361)) (lf 123710025212065) (lf 3473723)))) (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 954848890023739420) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 999900282413105174) (lf 13624729795) (lf 13624729795)) (lf 1876069)) (node (node (lf 1269899) (lf 116557292929035) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 9150503894947532996662) (lf 102815948431523) (lf 102815948431523)) (lf 99740291179273090748661770) (lf 925773)) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8486529212276024311894) (lf 3959873587) (lf 3959873587)) (lf 14027432081) (lf 17249018041)) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844155546) (lf 5682272791614206427148) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610245001371) (lf 3162395))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 7527091331768779194412) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 828755801064947750) (lf 125908377182403) (lf 125908377182403)) (lf 57731273252903)) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (lf 42336231399437) (lf 62129856913457)) (node (node (lf 99516339626131) (lf 112159515082828) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1117018059967381604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14698569875) (lf 16040845503)) (node (node (lf 2214846491) (lf 12483117114) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244511) (lf 8560054939110678544396) (lf 35738356244511) (lf 35738356244511)) (lf 14832738461) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 1026915280557473836) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504384708614) (lf 891817192172601406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 135805726941351)) (node (node (lf 1433739) (lf 774704907143184412) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 8486511185782886891584) (lf 7449600047) (lf 7449600047)) (lf 1695823) (lf 2023603)) (node (node (lf 10256777031044682629126) (lf 126453166194790) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322647) (lf 8559955857719852957704) (lf 135802505322647) (lf 135802505322647)) (lf 12618104422856248672278) (lf 3318163)) (node (node (lf 10625612834976808796176) (lf 125358687682646) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292335) (lf 7305604288900155785236) (lf 12819292335) (lf 12819292335)) (lf 14967070935) (lf 3326257))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 918833287546896436) (lf 15637815433) (lf 15637815433)) (lf 1630345) (lf 15638257893)) (node (node (lf 5436219409) (lf 1008900883859898412) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1026932872743518284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14966972619) (lf 2040055)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (node (lf 1116998273120780468) (lf 5534689831825006821388) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1843413) (lf 3326221)) (node (node (lf 6644080675) (lf 15435956326) (lf 6644080675) (lf 6644080675)) (node (lf 141300197630113) (lf 828759098391920660) (lf 141300197630113) (lf 141300197630113)) (lf 123710025113761) (lf 3309887)))) (node (node (node (node (lf 548875) (lf 3260747) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 8412724189696705167388) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 6272631660065350516762) (lf 15235375299) (lf 15235375299)) (lf 6778560549)) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 963870382929657910) (lf 837765199746654346) (lf 837765199746654346)) (lf 120410282221763) (lf 630829)) (node (node (lf 10403111059) (lf 100064887177270) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 117655261233238) (lf 12148170899) (lf 12148170899)) (lf 1728595) (lf 2105565)) (node (node (lf 103914386186381) (lf 12080513076) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 6493947545257412608012) (lf 12685107381) (lf 12685107381)) (lf 999920078253801626) (lf 3293467))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8412580083304722071596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369674949) (lf 891813892429758502) (lf 15369674949) (lf 15369674949)) (lf 131407277777123)) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 9150611983537613340730) (lf 846771849111306380) (lf 846771849111306380)) (lf 5436448781) (lf 7583965233)) (node (node (lf 117108525670533) (lf 116557293158484) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 1117019159479058534) (lf 34638307581975) (lf 34638307581975)) (lf 1531270608053633044) (lf 140753462083774)) (node (node (lf 2080595991) (lf 12885770304) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 999900281742016524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 53332690034767) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1116987273641852972) (lf 11879637129) (lf 11879637129)) (node (lf 15503909063) (lf 999907981276201030) (lf 15503909063) (lf 15503909063)) (lf 9076870068535266394278)) (node (node (lf 1695919) (lf 918820094950866972) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1026926275673751616) (lf 16040468655) (lf 16040468655)) (lf 7449747535) (lf 1108019663920054450)) (node (node (lf 118209782145171) (lf 136348770959466) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 6125039683181291503624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577650887) (lf 3547567)) (node (node (lf 106113677893777) (lf 14630600794) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 7453205263087864905748) (lf 175926223028272) (lf 175926223028272)) (lf 1843297) (lf 3506485))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044931881714614408) (lf 9150566944242804670516) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1908933) (lf 16712016101)) (node (node (lf 14026940557) (lf 819754097288069172) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 1117004865827848268) (lf 11879702701) (lf 11879702701)) (lf 16040845519) (lf 2023639)) (node (node (lf 981886983818403978) (lf 98967589650476) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1414164371814629418) (lf 6124985642184786214924) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 136354475983060) (lf 3260687)) (node (node (lf 11208532131) (lf 774704904928591900) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595480224) (lf 936849887495585812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15101206689) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 85769424027676) (lf 11611185285) (lf 11611185285)) (node (lf 11953868503918561476612) (lf 7010528444612839030810) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1099005867797004484)) (node (node (lf 95118293082253) (lf 12214919222) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1026920778115612726) (lf 26941055131661) (lf 26941055131661)) (lf 981897982156300426) (lf 62129856897071)) (node (node (lf 14161240211) (lf 102262098051079) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 1026940569324912730) (lf 12550824099) (lf 12550824099)) (lf 5839151123) (lf 140753864720572)) (node (node (lf 103914386137229) (lf 116560447045686) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 7305631306099873546252) (lf 12953559213) (lf 12953559213)) (lf 14832853205) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 918828889500385324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 1044936279760633894) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777095)) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 918839884616663104) (lf 3288719399) (lf 3288719399)) (lf 121509793849485) (lf 974899)) (node (node (lf 954848892909928580) (lf 119853881704459) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 134702523793446) (lf 105015777091751) (lf 105015777091751)) (lf 14295802005) (lf 2105537)) (node (node (lf 6375596055) (lf 125358016593996) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405495) (lf 5903633724897170210836) (lf 106115691405495) (lf 106115691405495)) (lf 12913153249393756454942) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 8486322028001467220020) (lf 15637733513) (lf 15637733513)) (node (lf 14027382981) (lf 1044949475108126800) (lf 14027382981) (lf 14027382981)) (lf 1908841)) (node (node (lf 2214731789) (lf 85770967531548) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8265096220299510841420) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 2007221)) (node (node (lf 117659959222406) (lf 100066027552796) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115288719541) (lf 8191075019440519381000) (lf 106115288719541) (lf 106115288719541)) (lf 135804653068487) (lf 3260681)) (node (node (lf 105563922071696) (lf 15033253984) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115691389105) (lf 6493992585651732906004) (lf 106115691389105) (lf 106115691389105)) (lf 1585320401457250336) (lf 3522871))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 1026919678603984948) (lf 1400875) (lf 1400875)) (lf 1712265) (lf 61030076604459)) (node (node (lf 11879587985) (lf 981883683873701940) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 1008922871877861460) (lf 11879686289) (lf 11879686289)) (lf 62128917192781) (lf 16577650871)) (node (node (lf 18143888236557) (lf 117659287601196) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 7010429357724455305228) (lf 105016045559979) (lf 105016045559979)) (lf 1558297154224275482) (lf 3195157)) (node (node (lf 11476983971) (lf 9150395794262824747036) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8560181044298291658772) (lf 4765294659) (lf 4765294659)) (lf 7181475939) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 918820093407363100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 828753600967917590) (lf 13624713411) (lf 13624713411)) (lf 15369789603)) (node (node (lf 352267) (lf 85770966892555) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 58829979623499) (lf 876621)) (node (node (lf 1543675923) (lf 918834388602028086) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 116555749605460) (lf 3691421747) (lf 3691421747)) (lf 123709085573325) (lf 25233924200)) (node (node (lf 1279038238836817932) (lf 102266661453876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 8191020978444014092300) (lf 102816351084699) (lf 102816351084699)) (lf 121510733373595) (lf 3277079))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 810742498040643628) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 1044936279357980704) (lf 15369543875) (lf 15369543875)) (lf 1892455)) (node (node (lf 112711552966797) (lf 12886040640) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460059301) (lf 9150503897146556252218) (lf 103915460059301) (lf 103915460059301)) (lf 5436448843) (lf 16040911023)) (node (node (lf 10182836931262867980292) (lf 954875280248963148) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 1026943867859796064) (lf 169328347742228) (lf 169328347742228)) (lf 14698602707) (lf 16577847519)) (node (node (lf 8117414157133615939724) (lf 12214730806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084401006900703232156) (lf 7010528436916257636364) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101304989) (lf 3326241))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 981879283881033772) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 8781442906086034505770) (lf 56630687948871) (lf 56630687948871)) (lf 131407143526567)) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 8265123235300205346880) (lf 7449468971) (lf 7449468971)) (lf 990906280989769868) (lf 2007219)) (node (node (lf 47832446984211) (lf 125353386180708) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841239) (lf 6272523563778688778248) (lf 105015642841239) (lf 105015642841239)) (lf 65427317907527) (lf 3195139)) (node (node (lf 53328528777233) (lf 14227947604) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575599) (lf 6051225691885624573972) (lf 12953575599) (lf 12953575599)) (lf 15101321435) (lf 3244337))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 15637717129) (lf 8412580087702768582708) (lf 15637717129) (lf 15637717129)) (lf 15638077639) (lf 1621357445551800420)) (node (node (lf 5435957257) (lf 864785695783780396) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 9150548943038434689100) (lf 62126769446959) (lf 62126769446959)) (lf 14966989007) (lf 7986798679)) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 999900281473581064) (lf 12953526453) (lf 12953526453)) (lf 16711868629) (lf 3244301)) (node (node (lf 1335331) (lf 15301738596) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 828755799856988180) (lf 106115557105825) (lf 106115557105825)) (lf 15101321425) (lf 3506491)))) (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 11611185315) (lf 954848890426392604) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 1044936278686892054) (lf 14161600707) (lf 14161600707)) (lf 7047258211)) (node (node (lf 1400971) (lf 119855827861515) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 954863183674900534) (lf 102816082649251) (lf 102816082649251)) (lf 99740291233317385788735498) (lf 925741)) (node (node (lf 10403094675) (lf 100064618692662) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1026938369899003990) (lf 12282405043) (lf 12282405043)) (lf 123709085556881) (lf 16712016057)) (node (node (lf 103914654638235) (lf 125356405981236) (lf 103914654638235) (lf 103914654638235)) (node (lf 846779546229620890) (lf 6272568601973985820684) (lf 846779546229620890) (lf 846779546229620890)) (lf 120410684874907) (lf 3195163))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 819749697295401004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 828759099599880230) (lf 14295867589) (lf 14295867589)) (lf 56631493189671)) (node (node (lf 7527046286980775231620) (lf 14362402902) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846773498580123812) (lf 1008908578226700346) (lf 846773498580123812) (lf 846773498580123812)) (lf 5167996941) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 963886877550231636) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1117018059967430756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1744981) (lf 140753999085790)) (node (node (lf 2214846487) (lf 12483166266) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 8781415867995595816972) (lf 35738356211759) (lf 35738356211759)) (lf 8265136760400524181660) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 1035922479409578028) (lf 11208532105) (lf 11208532105)) (node (lf 12027736550504854511622) (lf 1071961177267748926) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407143297191)) (node (node (lf 1695883) (lf 810733703893778460) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1008911877164236864) (lf 11879702699) (lf 11879702699)) (lf 5436465227) (lf 1859795)) (node (node (lf 10256777044238822162438) (lf 126451354222603) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 5903633718300100444168) (lf 135801968320663) (lf 135801968320663)) (lf 14430134471) (lf 3326211)) (node (node (lf 10625756950164884652048) (lf 14362165334) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327662) (lf 8781343814799604269076) (lf 864796144299327662) (lf 864796144299327662)) (lf 14967070927) (lf 3375413))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 15637880969) (lf 9150503893848021368884) (lf 15637880969) (lf 15637880969)) (lf 15637995657) (lf 16712016103)) (node (node (lf 9731940489) (lf 94567328989228) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 1035940071595622476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16040714443) (lf 16712130791)) (node (node (lf 120409073868947) (lf 10469851164) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 5682263784414951669772) (lf 1531963) (lf 1531963)) (lf 16711950549) (lf 3162383)) (node (node (lf 2886000675) (lf 917610) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 7010555462912068419604) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15101305041) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026906484061798428) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 6272640667264605274138) (lf 1613893) (lf 1613893)) (lf 13134550210374361710628)) (node (node (lf 81000833945388945089052676) (lf 11543863340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 963870383332311094) (lf 837765199679471754) (lf 837765199679471754)) (lf 120410416439491) (lf 1957999)) (node (node (lf 12013723795) (lf 1008908580441292858) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 1117010363386036310) (lf 12550856883) (lf 12550856883)) (lf 5839167571) (lf 2105533)) (node (node (lf 88521223348365) (lf 136351522422836) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 7010456379322219577356) (lf 12685107373) (lf 12685107373)) (lf 990912328639266970) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 864785693971841068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295801989) (lf 909828290939273254) (lf 14295801989) (lf 14295801989)) (lf 128108608643271)) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 102262098444346) (lf 846773498580074636) (lf 846773498580074636)) (lf 114912724082885) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 1035945571099918422) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 136347495825514) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 186922681532436) (lf 135255903944894)) (node (node (lf 4228112411) (lf 12885819456) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 1044936278015803404) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 7084369478396991160372) (lf 15637815463) (lf 15637815463)) (node (lf 127008023044291) (lf 1044943977549987910) (lf 127008023044291) (lf 127008023044291)) (lf 8781695141208057757862)) (node (node (lf 927837190414745734) (lf 954848891969896476) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11745452199) (lf 105560633327680) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 2040053)) (node (node (lf 100065692762246) (lf 136348770959472) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 828750301493461000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14430036119) (lf 3178761)) (node (node (lf 123705863938193) (lf 14630649946) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028256) (lf 8560009907512451268628) (lf 175926223028256) (lf 175926223028256)) (lf 53332689952801) (lf 3522869))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936279761125512) (lf 1008905280094470196) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1613961) (lf 1908965)) (node (node (lf 10805715081) (lf 837768495797583924) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1117004865827897420) (lf 106114751783085) (lf 106114751783085)) (lf 1712209) (lf 2023607)) (node (node (lf 981886983751221386) (lf 100067101294636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814629402) (lf 6272559594774731063308) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1794139) (lf 3293455)) (node (node (lf 11476967587) (lf 774704905331245084) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933327044768) (lf 999900282278887444) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9445746397716005126304) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 1116978477548781596) (lf 15369347237) (lf 15369347237)) (node (lf 11953940561512599404548) (lf 828753601639006240) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1099005867797004452)) (node (node (lf 112710479126669) (lf 12214951990) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1035927977370370102) (lf 24741897609229) (lf 24741897609229)) (lf 981896882577490058) (lf 13503521126143666995246)) (node (node (lf 7748434236364146507923) (lf 918839882200645639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 119854284488794) (lf 12550824083) (lf 12550824083)) (lf 14430150867) (lf 17249001695)) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 6272640659568023879692) (lf 12953559197) (lf 12953559197)) (lf 14832853197) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 954857686116761644) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 1071957877524906022) (lf 125907840311429) (lf 125907840311429)) (lf 131407277777063)) (node (node (lf 647199) (lf 1106026) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8043735284817523802176) (lf 4228259887) (lf 4228259887)) (lf 114912724033677) (lf 679987)) (node (node (lf 954862087519248530) (lf 1026943869671735392) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 1103509463195516966) (lf 105015777091735) (lf 105015777091735)) (lf 9003002017000365523092) (lf 17249018049)) (node (node (lf 6375858207) (lf 13691076684) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 6272568606372032331796) (lf 106115691405487) (lf 106115691405487)) (lf 12913153249393488019486) (lf 3260715))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 819754095744565300) (lf 12416589989) (lf 12416589989)) (node (lf 1630405) (lf 1044957171689521246) (lf 1630405) (lf 1630405)) (lf 62129454243941)) (node (node (lf 3288473613) (lf 85770967580700) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 954875278302806092) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 2023543)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8560009900915381501960) (lf 12416639157) (lf 12416639157)) (lf 122609976533143) (lf 3293449)) (node (node (lf 123156108116112) (lf 15033303136) (lf 123156108116112) (lf 123156108116112)) (node (lf 106115691389089) (lf 6272640663966070390804) (lf 106115691389089) (lf 106115691389089)) (lf 1585320401457250336) (lf 3359035))) (node (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 9150611980239078457396) (lf 58827831877675) (lf 58827831877675)) (lf 15638077577) (lf 58830516477995)) (node (node (lf 14027071633) (lf 1008905281906409524) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1008922872280514644) (lf 106114751766673) (lf 106114751766673)) (lf 12396644407632502292496) (lf 2039929)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559963) (lf 7231790286609372577804) (lf 105016045559963) (lf 105016045559963)) (lf 1558297154224209946) (lf 3277077)) (node (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 8560199058696801173524) (lf 5033730115) (lf 5033730115)) (lf 7181492323) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 6494019608349008805910) (lf 14161584323) (lf 14161584323)) (lf 15504007363)) (node (node (lf 614411) (lf 98965106622475) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 918834386655871030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 58829979639883) (lf 876589)) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1117009263874408532) (lf 3959857203) (lf 3959857203)) (lf 15101206735) (lf 16712130745)) (node (node (lf 1279039888305586188) (lf 105565196386356) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855787295844221098) (lf 8559955859918876213260) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610245066955) (lf 3293463))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 810742498443296812) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 828753601907441700) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616135)) (node (node (lf 6346382602072256233604) (lf 13691314252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 954865383100809274) (lf 95119232770189) (lf 95119232770189)) (lf 44535388921869) (lf 131407076245678)) (node (node (lf 10182981046450943836164) (lf 1035940073810214988) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99517816152213) (lf 123152819372128) (lf 99517816152213) (lf 99517816152213)) (lf 14430134419) (lf 16577847487)) (node (node (lf 8117414155484147122316) (lf 105565599039546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7305676342096147333132) (lf 1564735) (lf 1564735)) (lf 14832804045) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 981879284283686956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 1044936280029069354) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 127008828350631)) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9150566950839874437184) (lf 4228243495) (lf 4228243495)) (lf 990904631520952460) (lf 2023651)) (node (node (lf 47832447049751) (lf 125353654616164) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 8190984947447971807240) (lf 105015642742935) (lf 105015642742935)) (lf 52232641372183) (lf 3227907)) (node (node (lf 53330676293661) (lf 14227996756) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325111) (lf 6272586620770541846548) (lf 12819325111) (lf 12819325111)) (lf 15101321431) (lf 3260721))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 9150449850652492824628) (lf 12416589961) (lf 12416589961)) (lf 14027382921) (lf 1621361844068098150)) (node (node (lf 3288604689) (lf 954857688331354156) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 981896876469731404) (lf 62126769446957) (lf 62126769446957)) (lf 16040730831) (lf 7986798647)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 8191246156226359771144) (lf 16711622837) (lf 16711622837)) (lf 1843415) (lf 3260685)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 7010528441314304147476) (lf 106115288670369) (lf 106115288670369)) (lf 17248821471) (lf 3162431)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 963856089681149980) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 6272613645666841002010) (lf 15235342531) (lf 15235342531)) (lf 7047258149)) (node (node (lf 1663115) (lf 10470088732) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 8412679167994082541622) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 113813212455107) (lf 827469)) (node (node (lf 12013707411) (lf 100064887128118) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 1026938370301657174) (lf 12550840499) (lf 12550840499)) (lf 15101206673) (lf 9445854497302812360888)) (node (node (lf 86322065875085) (lf 126455917625396) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 6125012663782550487052) (lf 855786745484361882) (lf 855786745484361882)) (lf 999920078253867210) (lf 3244315))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 819749697698054188) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 855785095410728998) (lf 15369609413) (lf 15369609413)) (lf 61029808136231)) (node (node (lf 253969) (lf 14362435670) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 1008908578629353530) (lf 792728653582860428) (lf 792728653582860428)) (lf 5436448837) (lf 7584161873)) (node (node (lf 117110136283283) (lf 981901276059746388) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 126451354255462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 186922681647172) (lf 140753999085758)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 7010555458514021908492) (lf 35738356211743) (lf 35738356211743)) (lf 1826911) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 1035922479812231212) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 999906881764573252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 135805189808295)) (node (node (lf 1433735) (lf 810733704162213916) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 8486529200181396406336) (lf 11879702695) (lf 11879702695)) (lf 5436465223) (lf 1859763)) (node (node (lf 10256777044239291965446) (lf 9060614250) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 7305586267904576503816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967038151) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 14362214486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 6272613642368306118676) (lf 1581121) (lf 1581121)) (lf 14967038159) (lf 3391797))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 9150539922645040398388) (lf 828759099600830600) (lf 828759099600830600)) (lf 1712325) (lf 16712016103)) (node (node (lf 10805715085) (lf 94567060602924) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1035940071998275660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14966972615) (lf 16712130743)) (node (node (lf 837755303000948874) (lf 10469900316) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576115755) (lf 5903624713299868942348) (lf 34638576115755) (lf 34638576115755)) (lf 2040021) (lf 3211535)) (node (node (lf 3422871587) (lf 16643981418) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 882806691967041556) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15101304993) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 1026906484464451612) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 828753601236353050) (lf 55531042086981) (lf 55531042086981)) (lf 128108474425509)) (node (node (lf 81000834017446539126980612) (lf 12080701492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (lf 8043708269824413548682) (lf 62129856929895)) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8412724223781565628506) (lf 12282388643) (lf 12282388643)) (lf 6107603027) (lf 2007229)) (node (node (lf 103914654638221) (lf 105565330604086) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 7305604284502109274124) (lf 12685107357) (lf 12685107357)) (lf 999919527894007962) (lf 3391773))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8412634126500250615852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369543813) (lf 936849888703545382) (lf 15369543813) (lf 15369543813)) (lf 128108608643239)) (node (node (lf 385035) (lf 15033524320) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1116994970223198266) (lf 1433647) (lf 1433647)) (lf 114912724082829) (lf 974947)) (node (node (lf 117110136283269) (lf 117656804786262) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1103463281961631756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14295916693) (lf 2105593)) (node (node (lf 6375596059) (lf 116561923440716) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 8191264172823892541452) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 53332690001951) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 8264961099116549947444) (lf 12416508041) (lf 12416508041)) (node (lf 127008023109831) (lf 1071965575314260038) (lf 127008023109831) (lf 127008023109831)) (lf 9076843046387410583718)) (node (node (lf 1187857) (lf 963856091224653852) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1116998268758081600) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 2007269)) (node (node (lf 117657878806662) (lf 94568469331996) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653869361651826838) (lf 7010483398720960593928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122609976631495) (lf 3211529)) (node (node (lf 123708011454621) (lf 136354072559706) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926222913568) (lf 8781370836397368541204) (lf 175926222913568) (lf 175926222913568)) (lf 193520556818512) (lf 3359031))) (node (node (node (lf 145136138895364) (lf 3506553) (lf 145136138895364) (lf 145136138895364)) (node (lf 1044936280432230536) (lf 9150593965840568942644) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 15637979273) (lf 2040041)) (node (node (lf 11879456905) (lf 918833289090400308) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 981901274516242516) (lf 12953460911) (lf 12953460911)) (lf 53331750412365) (lf 16577781975)) (node (node (lf 1286173) (lf 105564659515436) (lf 1286173) (lf 1286173)) (node (lf 1414164371814563866) (lf 6493920523659648335884) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 52232909840411) (lf 3326223)) (node (node (lf 12013838499) (lf 6715425576528734748700) (lf 12013838499) (lf 12013838499)) (node (lf 9445602263833815416992) (lf 1044936278552674324) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859683) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 1116978477548830748) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565910645915652) (lf 7674593220167616217120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9003056068993060733092)) (node (node (lf 112711552868493) (lf 12483354682) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 100063075188790) (lf 26941055082509) (lf 26941055082509)) (lf 981897982089117834) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 1008911876090232839) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 1117012562409242714) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14698586323) (lf 17248936159)) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 828753600296828940) (lf 12685058221) (lf 12685058221)) (lf 14832853149) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 954857686519414828) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 7010555475006696325162) (lf 125908377182341) (lf 125908377182341)) (lf 135805324288199)) (node (node (lf 647215) (lf 1138794) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 8265096213702441074752) (lf 7449485359) (lf 7449485359)) (lf 121509793800333) (lf 1666396739890462770)) (node (node (lf 954862087049461892) (lf 123154362876000) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1103509463463952426) (lf 101717107859607) (lf 101717107859607)) (lf 1761367) (lf 17248821441)) (node (node (lf 1318945) (lf 13691125836) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 828744804740546580) (lf 12953575611) (lf 12953575611)) (lf 12913148743045081579550) (lf 3309867))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 837768493851426868) (lf 11879620745) (lf 11879620745)) (node (lf 15637995717) (lf 1071984267011932264) (lf 15637995717) (lf 15637995717)) (lf 66527500755045)) (node (node (lf 5435957261) (lf 85771236016156) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 954875278705459276) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 8121147495)) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 828753600028393480) (lf 12953526455) (lf 12953526455)) (lf 9076798001593970114710) (lf 3326217)) (node (node (lf 123158188531868) (lf 136354475212896) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115691323553) (lf 828753600833699860) (lf 106115691323553) (lf 106115691323553)) (lf 193520556703776) (lf 3391803))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 32438747488291) (lf 98963563561012) (lf 32438747488291) (lf 32438747488291)) (lf 1908873) (lf 13355938164155175485482)) (node (node (lf 14027202705) (lf 98965375500340) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1026937270387376212) (lf 12953460881) (lf 12953460881)) (lf 12396716465226540220432) (lf 206716307161192)) (node (node (lf 18143888187405) (lf 11543593004) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 7305577262904345001996) (lf 105015911276715) (lf 105015911276715)) (lf 1558295504352788506) (lf 3162391)) (node (node (lf 15235080355) (lf 837755300114546716) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8560226080294565445652) (lf 5033746499) (lf 5033746499)) (lf 6913024035) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8265096193911231774748) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 855785094336987158) (lf 15235326147) (lf 15235326147)) (lf 15504007331)) (node (node (lf 1155211) (lf 102263641554955) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 918834387058524214) (lf 102816082665643) (lf 102816082665643)) (lf 99739700883462732043010058) (lf 925797)) (node (node (lf 1812127763) (lf 963870384875814966) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 981902374027870294) (lf 3557187619) (lf 3557187619)) (lf 15101206733) (lf 17249018089)) (node (node (lf 88521223397525) (lf 119858847760436) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 8781316788803793485836) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610245066907) (lf 3326231))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 6494019617145101828134) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616103)) (node (node (lf 7526974222789667537028) (lf 14228185172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 963872582355566650) (lf 97318390243469) (lf 97318390243469)) (lf 5167996997) (lf 62129856913489)) (node (node (lf 10182981059645553156114) (lf 112159515033676) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9002857885867424759972) (lf 125351842627684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14698569923) (lf 16577716415)) (node (node (lf 8117414157133615890572) (lf 123157785346106) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356244535) (lf 7453250294686092181516) (lf 35738356244535) (lf 35738356244535)) (lf 14832803997) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 1026915280154820652) (lf 11879637157) (lf 11879637157)) (node (lf 12027736546106338197510) (lf 1044936280431722544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135805726941383)) (node (node (lf 1695889) (lf 774704906874748956) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8412724209487914467392) (lf 7449468967) (lf 7449468967)) (lf 990906280989720716) (lf 2023635)) (node (node (lf 10256632915856606773254) (lf 126450951569419) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 828743704423596040) (lf 135802505322663) (lf 135802505322663)) (lf 12618104422856248672326) (lf 3252619)) (node (node (lf 53330676293649) (lf 136353669906516) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325103) (lf 6493947549655459119124) (lf 12819325103) (lf 12819325103)) (lf 15101321423) (lf 3309873))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 15637881009) (lf 918833287144243252) (lf 15637881009) (lf 15637881009)) (lf 1908935) (lf 15638257893)) (node (node (lf 5436088337) (lf 981879286095626284) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1026932872340865100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13893198023) (lf 7986667575)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 8781650052977196253192) (lf 16711688377) (lf 16711688377)) (lf 2040023) (lf 3293453)) (node (node (lf 2885984291) (lf 15435907174) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 8560054943508725055508) (lf 141300197695649) (lf 141300197695649)) (lf 15101321377) (lf 3244351)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 8265123215508996046876) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 7305631313796454940698) (lf 14161633475) (lf 14161633475)) (lf 57731139018789)) (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 8486466144289054965814) (lf 783720904639398026) (lf 783720904639398026)) (lf 120410416455883) (lf 827437)) (node (node (lf 14161191059) (lf 100064618741814) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 1035945569556414550) (lf 12148170915) (lf 12148170915)) (lf 1008921229322190992) (lf 2105589)) (node (node (lf 103914386186389) (lf 12080463924) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 6272586616372495335436) (lf 12953559227) (lf 12953559227)) (lf 999920078253867162) (lf 3277083))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 837764095804915756) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758931077) (lf 882806693175001126) (lf 13758931077) (lf 13758931077)) (lf 108203214782563847118798886)) (node (node (lf 385041) (lf 14630838362) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 1026922976736215098) (lf 846773498580123788) (lf 846773498580123788)) (lf 44535388872717) (lf 7584161841)) (node (node (lf 99516339626117) (lf 1035944471588290644) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1117019159479009382) (lf 1499191) (lf 1499191)) (lf 186922681647124) (lf 140753998954686)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (node (lf 34638576148527) (lf 936849886958714892) (lf 34638576148527) (lf 34638576148527)) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 94565517049900) (lf 12416589991) (lf 12416589991)) (node (lf 15503777987) (lf 1044942878038360132) (lf 15503777987) (lf 15503777987)) (lf 9076870068535266394310)) (node (node (lf 1695879) (lf 819740903148535836) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1026926275271098432) (lf 12819243183) (lf 12819243183)) (lf 6376005711) (lf 1728691)) (node (node (lf 84023517546408279781031942) (lf 9329049706) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8191029983444245594120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967038103) (lf 3514795)) (node (node (lf 10625756967207516225552) (lf 126458467762266) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 7305631310497920057364) (lf 35738356162593) (lf 35738356162593)) (lf 1008928926708973774) (lf 3424565))) (node (node (node (lf 1188959098322862084) (lf 3408249) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1044936280432230564) (lf 8412679166894570913844) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14027366537) (lf 1908967)) (node (node (lf 11879456909) (lf 94567329038380) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 112157703094348) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 16040714439) (lf 2023655)) (node (node (lf 981870491076804746) (lf 136349911810076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576050203) (lf 6051198665889813790732) (lf 34638576050203) (lf 34638576050203)) (lf 2040033) (lf 3244303)) (node (node (lf 6644097059) (lf 16643981424) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595545760) (lf 891813891221798932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 17248821457) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 1035913683316555804) (lf 12148121765) (lf 12148121765)) (node (lf 46734412128261) (lf 6494019610548032061466) (lf 46734412128261) (lf 46734412128261)) (lf 128108474179749)) (node (node (lf 81000834017453136398098442) (lf 12080734260) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 1026920777712959542) (lf 26941055131685) (lf 26941055131685)) (lf 927853687049044106) (lf 62129856929871)) (node (node (lf 12013756563) (lf 102263910383674) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1008926170815397978) (lf 12282388627) (lf 12282388627)) (lf 6107619411) (lf 1810621)) (node (node (lf 121506840682637) (lf 112162400469046) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559221) (lf 6272613637970259607564) (lf 12953559221) (lf 12953559221)) (lf 15101305051) (lf 3440925))) (node (node (node (lf 872488965) (lf 3244383) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 918828889097732140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 999900283486847014) (lf 125908377247941) (lf 125908377247941)) (lf 135805726957799)) (node (node (lf 385031) (lf 15301927012) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 8412634137495366893632) (lf 3288719403) (lf 3288719403)) (lf 112713566560397) (lf 974931)) (node (node (lf 810733704834072708) (lf 117657073221718) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 1103509462390210586) (lf 101717107957927) (lf 101717107957927)) (lf 14832803989) (lf 2105569)) (node (node (lf 4228112407) (lf 117661435084876) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 5682272796012252938260) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 105784551419033653416149022) (lf 3162411))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 8412535051706494795828) (lf 15637880999) (lf 15637880999)) (node (lf 8486466157489704943750) (lf 999910180299456586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076870068535266164902)) (node (node (lf 1140957193) (lf 1035913685262712860) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1116998268758130752) (lf 16040452267) (lf 16040452267)) (lf 7449731147) (lf 2007253)) (node (node (lf 963870385950048390) (lf 98966515908636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 7305631303900850290696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 118211661586583) (lf 3227913)) (node (node (lf 123708011454609) (lf 125359358771296) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 6272631656766815633428) (lf 106115691421857) (lf 106115691421857)) (lf 193520556818464) (lf 3424567))) (node (node (node (lf 145136608681990) (lf 3539321) (lf 145136608681990) (lf 145136608681990)) (node (lf 1044936280432214152) (lf 1026919678201331764) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1908945) (lf 7181262891)) (node (node (lf 14026940553) (lf 963869285364187188) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 8412724220483030745172) (lf 12953460909) (lf 12953460909)) (lf 62128917192783) (lf 16577781943)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 828743704692031500) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1558297154224275530) (lf 3178773)) (node (node (lf 15235063971) (lf 810733702350274588) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1071957876316946452) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 7527082324569524437036) (lf 15369412773) (lf 15369412773)) (node (lf 11953940565911115702276) (lf 891813892027105312) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1099004218327990436)) (node (node (lf 112710479093893) (lf 12483387450) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1116992771199942710) (lf 97318390292645) (lf 97318390292645)) (lf 1679437) (lf 13503521126143398363182)) (node (node (lf 46732801122323) (lf 1008911878976176192) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 1117012562409291866) (lf 169328347856932) (lf 169328347856932)) (lf 14295916739) (lf 17248936127)) (node (node (lf 8117288054694580748428) (lf 125356540198966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 8191102043237306908684) (lf 12685058205) (lf 12685058205)) (lf 15101305045) (lf 3244321))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 963864885371519020) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 7305703380186586021930) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608413863)) (node (node (lf 81605370723245044590002182) (lf 1106032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 954868681233039424) (lf 3154468903) (lf 3154468903)) (lf 990906280989769924) (lf 2023669)) (node (node (lf 7822230220957683957892) (lf 123154362925152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 1103509464806129726) (lf 135802102669479) (lf 135802102669479)) (lf 52232641470535) (lf 3162371)) (node (node (lf 53328528793629) (lf 136353133035596) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691372719) (lf 7010438369321756573716) (lf 106115691372719) (lf 106115691372719)) (lf 123710025195735) (lf 3178801))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 12416491657) (lf 837768494254080052) (lf 12416491657) (lf 12416491657)) (lf 13356277897) (lf 66528037642343)) (node (node (lf 2214731785) (lf 810742500255236140) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8412679180088710447180) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 8121147479)) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 6494019600652427411464) (lf 136902151184567) (lf 136902151184567)) (lf 15101255893) (lf 3178765)) (node (node (lf 1008911880453062800) (lf 126459138850916) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197744801) (lf 8560036929110215540756) (lf 141300197744801) (lf 141300197744801)) (lf 15101321437) (lf 3440955))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 1116991671688364084) (lf 58827831894059) (lf 58827831894059)) (lf 1044949476048404616) (lf 925803)) (node (node (lf 7674638256168252833928) (lf 98965107114036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1026937270790029396) (lf 864788446912544912) (lf 864788446912544912)) (lf 12396716473473078771728) (lf 206716307161192)) (node (node (lf 1279039888305635348) (lf 11543642156) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 7453151215494289850380) (lf 105015911276699) (lf 105015911276699)) (lf 122610379350219) (lf 3211543)) (node (node (lf 12013887651) (lf 7822284264148849655836) (lf 12013887651) (lf 12013887651)) (node (lf 6644392003) (lf 8560289130689348747284) (lf 6644392003) (lf 6644392003)) (lf 15504023779) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p28185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0a037cd6500dd2976040810502ee057a3abc75710d61f0c173868b05d9067e6ac8a5c82a7019c0a9419d833e1c5c0ce43e787ce1c623e0c2bb01ca0f3c17347b98f821ee2647c5e9191d36de2f381da99f3179c0ee445780d6115a3f4c7810fcd1ece41d87e88f231e443d947af8e221c5c1f643f3858a06cc1b78cf9076e1ebc43587e687d70fcc38983ea90271fac409478990f21e2268cccf904f634626dac103028d36ce35984fe8467018411947718be2076a05fc771017d36c607e8daf89c2034a6d6c0fd1b57138c0694d0f9a1e02526d4c2f501a51dee42c877a9b4f1aac27e4d2580d634926d2c3cf0391368e0418d3e9b431ffc3a9474980ba02143a48d2e9b3f1e2c4004d8387fa360a691cd23017d367615f8cf89b3703f46bd4d999002203643d880c9af7022c16580d28933023424c4d258aa605523b5c05d00e702fc3b588790ea601cc0038cfc900702fc69281488edf02fc3b5876f10f221ac3a988031af6111224ec08d0939365e03482cd01a536561988d069b270cc469f4d918a12034a6c7c0370129363607084d30e8d34be265805d1a5d362e02e84469b13205427e4d8780ba35ea3bac775017d361602e81489b0719e42454d818ba61de26bfcd4110311d1e02e87469afb1dac05f4cfd99fa08ca6bdc00900e5218e43e88630d7935ce02e8d729af335043e1407799e601da6bbc0df1aeb017403b4d73807601ba6b8c0df0572341a6b7c05d1a3535b602e803d00e135ae1e782ec9a53174c27f4d0780ba34a441d87b30462004c0038d069a5301743ad87851a51348e69182369a1302fc68481ce9ad31e043c64d0d803202fc68687428f7b20ec3de4d138116344a68fc0670a9e05523fdc86b0ff520263f588088f2320ec3c84d0f9a3e02fa3b6c76d017d32161b780bf1a1e057a3bcc0bf09fe32143b541238072017406f817700e21de40914d679ab60f526b2cd430391358e02e80d7012201c46b0cd410ec5357e28b85af0af10a0604182808fbb21f43ee4d5d903a1fac3b44d5b90e21fba4c7c98f1ab3270c090896a9aaf32f42eb482f90fa20ba438c87310e11dce3b980be904321f44104ca7860a0c823dbc7b7194e0b9a6aacce5063d354e182831e9aa31f4c3fa887718d5353e3e987f510ee1c023bcc77910f61d526a6c4e501a51eae07587aa9a97019c19d81529a9321e43db4d4783d618b411c4d4590d61eba6a1c79f1a8321ac3ab4d3f80be02fc692814e8fb721fc3ed46ff99ca1bfa69ec7b90f820ba2673cce70dfd1d8643d876099eb33d41744d3b90f61ee2691cd230f5d34c60308d309a7306a40bc80bf0126347e3b588790ebd1eae043804b01491d36025804d03491d2640480bf0e9a1dd23a0c7ab0f661d043a48753100e347a69bc76f017d1d1e05f876b0ede1d043a387531006347e68f80729a6b21ac4014d338f6620ec4034d3183d608ca697c3fd088d34b61fe8545089934ae07d85f103c134a60378005028d1f0643d87c09a4f023426f80d29a43348405f478190d61e02692c7811a4721ac3b74d218ee2326c0a347c78e921f1a68fc009088d1df643c877c9a3b017c01d80df1a3701bc679c0bf19e61d4a3c7c8590f1d346665482e69a07340c3d54d178362051a68ac8790f551e2e43d878a9a2707cc14947ff90f21ffa688c0bf1a1f1e2c686c87b0ed9342e3ce81ca9a1333cc3ce4171811205c23c1c78310b21ec2683c14700de34163be8d0390f21d4a680c87b0ef133ee0458cfa992b023464a4cff8e921eca67ec7b3017e1d243b94cfb85aa0a420b9c08902e533e60f5823082e704440b94cf785ce33d605f87bf19e721e43b547d9811205ca3a8c7510fb133c60fd81fd0da11d3e29788250e021d3c43a4cef8136131a676c413098d33ae0ae817e99d32094182874f0fa20c82673c32119cb21bc3e6c87d0f99338e437870099c3144c2974cdf823a0c8266ec6bb0641336e0fb803299b307142eb4cd78a2a15e23eac87f0fa933560e283d2905b0c0c190482390e6208a3c9c82d10fe1e4a669c119022e1b4240fc81f19a321fc41648658d7a20c44398864905321fc4144ccf870e0e2418c828e999b1e5c3e7c8730f9d332e10082d7051d33261cd8718998f0b541464cc585a60a3a661c5a5086e12fa660c6fd197f175465ec87110e6210230cc6d50c3132ee39a870c9973144c2964cb7870e0e2c65ac08b03e60b5414742a383e60a8c1464cb3877a0e1a658c55b0aaa046a657c325021a04da641c409190532b604684e708121272655c2e919531eac653c8790f7d32961c9838a8fcb21e43f24ca38e7232861cc8718993f031c0ed4c9d900a326e42c87828c7b18cc31e86d099330e441868326992f032c067803283ef07d40fb86d0992b13a424e4c9389e2034a648c5a10985323e27185ce991b03cc0ed483590f220d2645c109027132262d084c6990f13ec3ff8c8590f22052641c08d09ce1252640c6d9043e18822f0c1d903b61cf42f0871898ff023420184b309be125263ec229042a00ca63dc6c118f316a41d0871898ef16a438c484990fa212263ac6c118e7168438c4c718c96318a282c5050a1a034a637c6df0e0131b608c816e98d71b843804c698a3e14840194c6798ce1a1410f8a7c98cf086c10f8a2498cb0c241d3837098c707e4169824498c316bc62fc5170aed) (q (ReplayFast.packedGroup 6 0x121a756c05502793aae32582449d531e3c3b280929d4f06c4083815e9d4b35fc27e4ea381160b540694ea1822e1f623a1c7430ea93a7e3f683d29007017c4014e9d80b200ca74dc3cb05ba171474cc7370e553a5e37b86d09d2b0bec1cc809d055d1ee615b82e70f720a02749c2b703ce0a5c1414e9189b618942234e8f8aa63a3608881569d170e0416a83ca9d130e046634e878f9e1fba742c5a90146069a741c1bd0bad3a0639d87189cff167c38c4e7d8a46163a0a0c10b02d904ee0a0801f027539ee21686189cf303c42874e7781460aca73ac30d071539ce28e853a9ce308941954e6f886e14ea736c6f90ab939ae21b861e9cd316b42c74e6783aa0fba732c59d1cc705a42c74e618c0600ca72fc42d098d396672c83209cbb04c429d4e5b8c0618040194e598d721c0272bc51d0b193956363858c9ca71b5438c4d5b9ab60f4a728c1d301a5393e0de85f29c9b04cc195494b85ba1a924a3c94b0cfe251a725c30506ed39260f9828e9c8f0bdc1f64e458e4e0e1a721c08100fe39060e281809063357c41888710e0138fe27586a49c7b14542be47338de21cca71dc061100e34d467f8d37001e08ca71cc08509ae2112430c08701da034a425c59b0b2518be317884b10c138de02980a69c6b126424e8403191138ce3b088009c630ff470e4e2f89da1554636858703a6173a716c0fb1b5538ae02f854510d632740a74e29807a389e07080709c4b0aec1e787730f660ec2711c4a90086343a710c5a3034d387e01e8e1d888e386e6d080709c33012c0534e178222054a70ac11102d931b62c38c6c9c271a9c312869c9c230f3c0d6806e8b7f148c2cb85bf0b19383e085818702d9383606e8043095e0252705c16d02e204642c64d3d852e079c69e4e098ea601c2701ce0310f9381e017810d021e115c702c6410c8e1b42701c68909f5380616782fe881b1bcc395440b881a102c3684dff90121112642c083058232126fec39f064d37ee2d084be87d3340c11943e387d20f8c38c4df9827a169c0d14df78a2a15da6fac1e51ae6340c1184df38d8a1c32185c30b064d37c627684569bdf05e40e44ded899e21126f5c6f10e6e17143974de9806e12bc0388de79ac2024a6f2c2d105fd378e1ec83ca9bc3019c0694ddf81ae00dc0384ddd858634da6edc57302c5376639c872c9baf169438c42a781de0a9c17f4dd586de06cc0af4dd3859e36b26e8c3f9088935960338d649b9f08cc00b84469b9b0d241a186d099270b746494d439a86072a1b8c30506e1372e25780929b930cbc1e542a985521c62655c2b90c4e1aa465582329b8f15140a74d0b908a342a6c4c8451b1135a60a48d6902c136366c683ca9b8b153c0ac4dc38802115a6e0c36b079536fe29e862308ad36f61b5815e9b6b07dc1154db19a0636726c7cd4100e1185e30b82749a6718a46998d309b1b0b743954d8b87f2111a6c2c6f10e55360e16e8d7d89de034a69ec2b71a7a0a0a6b8c195014935ae3be8d169ac70dac1e683ca8f6f35046ba440781060a5c0f387b6880b101c20286d09a8f06d44224d3980e2341468b43558e6e1bc42e2872a869b0d3436483549a6734cc2234d1980c234623dbc2b70f6d343e03f8d0e99fb018467e4d2380c2348a696c0d91a7134a60428d8c8e93134c3a4474180c61d0268ec1ab1a390fce03083f290ff038c27d487d899e34a243dc2bb1ad521e60428d8290e7018c6a3486b89aa34b2091c105024521a603f8d6290cf06ac6da485f80d636c242ec1ab1b09216e0d58d7090b313346c5485580fe363a03ac05d00e901c602e807082bf02040af423180c208c204ac07f01290a0e041828282c302040b041638102058a224c0630891111e0318446812301fc0484489810a1222222c06308891136031844c8897018c225423580c208d211cc061047108de0308236829f017c0a7414980be05220a5c05f0295053602f814c828f017c0a34487810a121a049c07f0125025e03f8096850b020c142448b810a122a415c87310551f5e43987d68f2b21f43ca474590d61d12426c86b10991ea643587a8908b21e46be473f90f21cfa405c87910a91fd643c880a8fe71fd43f947d38fea1f4a3cdc7f50f35210e4228842906721144194825908a20923ccc8450f31214e42f88529097217c425474b90fe1d2a3f5c7eb10b921463f58850907b1fac41e481d8fd620723fec7eb0ff920ee41d885a909f20ec427483990b220e23d0c8590f411d0e43d87428ff321ec3fc47a790f61e9a35ec8690d79218643386bc8e97218435e40198e9600623a2c74500311d0e3a180188e7f1cfc00c406f81be01740374dbb86de06cc16083b09b3b01846ce4d17820e017c68b4a5d83522972665c08b199533160458cc4998f022c6634cbb8da632ea657c055195d0a8e04582a2892b023424a40ab810e02aa054c0870151186e36a861a86571b641954c7180d231c224bc08d092d126e046849a848b01a4122429381160a4a146c08b05190a3e045828e8523022c148415980ce0562053c087014d029604380a482af019c0ab415580ce0552310c6d50c41187636a861c8c3f1b5430f453b8dae14ea194c6d906510cb636c832c864f1b64193470d8da61c32636c08918d905be044816e82db02240b64c998db23262631c06918c536e639b87189acb0b746a647b78f6e) (ReplayFast.packedGroup 6 0x2c0c2538aee929b12046f5835505ba25344a780d30b8a1cdc35b855f1606129c577850b0be6218464844a7894e14b2488cdeb06aa0b74350894d129e034c2e287370b4639442f9850b148223b65778691149d19f61b587931bd60d5416e85c50e6e1b74370867d1536244448786a10d062a1c2d083cb01a61f860eb850b0be519f633e85a111d91ad63418aec8cfb1e4c6f583c10d0a0d542e287370dba19f406384e50d4213ac2f98a4d0d06076457680a3192119f63c98deb07821a142df835505ba171439b867d0fc21a0c49485070d691f8639b87931bd617141aa82dd0b7e19f41e086850fc223b2520c0d31ca203c45014a338d062b72501c3a103463884490c10b0fb123b634189bc90a71a0c50147e18d6a142c45f80d28d6b1b6c2f98c9110c203b4033806b11da076463d855c8cfb023424e8499004a034c28585f310c238d22dfc36b0f2637ac1aa82dd0d260e942e287370dc21ae435b86b50b2e3b8c73e85bf0abe056c24084eb06e61f7c3f087dd1046214c3f68aa70d0a19f4341827915c20f0452085f3037a0f4c4908ac114662ae4069852d013a33b2570c3cb121e28b45438e9501a52a9e3c985c50dc22a9c5698bbb15392a9e3c98deb0b2e17141d287370db60f3474d8a411c9e0f4a520c7930db62f1429185c51cfa0d542df84eb1bd6157c16e85f114821574035840901a6142c24b4a418f260d542758deb05ba1b6c0888e150686378428580f1126a1b4436c87151c4204f449bc021092d24d62758411092d1e4e39b86dd0dbe1b8436d8a93126a24dc5878793160e170c397872b07921a840698b110b2e1b7c3428a410d021a0c5868ae10a16027472f47938dba1b7c58786e115261ae435b8c01074a0f241e28ba70b5a171c49b893501a61e4c5534ba7926e24d439b86db0e561a845d34a0d9ca22f0a3c9cb110d062b8450683730f261f8a600c6df0db61b745878937126a1cdc397872d0b8e1a8c5d3c0d316221a0c570850b162215cc3428a41013a38d46484a0d8a1615cc0ae8a0d013638d45d34beb82b60dca4c5c98b12ce270609089c097cb2234453812111291e4e4198578830315e43c9818097c30e3c38c4bdb8dde1caa5ebc73d19412f1e35b86b91dd92f0e2d185f297771bcc1e08ee8975b0d9c5cd4b8d8bfe2e325d5c311025a0caa5d4c3a101460aba5d3c5a10a16026c2614ba5884610d40194ba3985230cc33c8c3a97431bac5cdc73b0e192e465c888ee9727021c045822505612e46043808b05ee085c15643e987d201c25c7cc4517660a646234b8d8cce18625c5c397064d1af635e88250a5924ee347893a96bf16a426149278d22249a5a1c5971789231643787cd194d01f603e8c0d112522f6090889f9a9e0c8203ec07d113d0f9e1cd808701123bc213dcd51064101f61b388c51dc2021c045808906c60f9c1cd8df907ca0f6c13d8ee5171e0d8c1cd8df907ca0f6c13d80c9011a021c03e808b005222f45af8b43171a0a745c5833117352e366028331184d2d0e12b824504aa2d0a5afc087011630f414e8ba29687188c0d983af16be2e9c5c58ba117522d0c02f8d2901c22e943258bab0d5224325afc623053a01046028b5f1882017c06b8e31187e192c6218e391c11243626b88dd8d3e20ec3b948bd86c61a1445e427b810e09ec486836f175a2372486c27b1722237648688bd91fa35446a943e786c63b840608027003a04dc45e83e507b60f840ed88dd17762e4c5c68eef0dae167c1f34b93804e007409b808702ba0dbc5c98b7905322faa5ddc3db07ca226c013801d026e021c0458089171e05745f08b9316e60a745dd4b9397263bba5ddcbbb17ca2f5c198824917b52e3e5c78c01182e3064198829d1826092460848bd911e0d8c013801d026e2e5c13d88bc9727254c4584b8d810e02245b5829905362f1c12d8bc297132e245c6833117252f86043808b174205ec5f04bad85360a5c5d64bcd90de1f346a94b91810e022414d829717212f1604680890b8616425cbc08b178a2e5c0bc817b17992e5e5e2808701162dcc0bb8b969de3168c0ea81a2924f1a144934bbf8a2a14ba4a9c08d011216644a94bbb97762edc1ed8bbe9ddf223c44b812111512ede5db8b6902f22ee25ddcbbb06de2eda776c52f06423bae3e988269bf3021c013801d011237e40ce49538a3a164a4a8c9510cfe254a774c7390e5d18c631886d09dcf0e747734c0d8732021c0458944978b021c0458089171e30340be8bc49c63134c71848dd8d162372477c8ef129e1a2c47548ef8cfe1a14477494585ee0aba4a0c9410d0e1a044a74941928219fc4a24ee7842e0ac23a8c6e1066a1c043a888769dcb1a144864ee3811a022429185929ac300dc0388d6110a93b8601381529dbf1bc43974edd9a0a051a76dc05301513b660ff82010da11c3e389870f06321b44100838a9daf020c15b87729dab0e840534d9989a60ff42268d9909153b4e03081e50e7d3b4626b83fd0c5a1132767c10710053b3624b849d0b3639f2765c08509aa2112764c2c5037634da763c0ef054202a2762c38102d93b0e07c80d29d830b2c14f81f305193afe16783dd0795398e2918e628e3f1c7c38c4ebd894a12845bd4ebb9ab631aa70dce1b08893ae6277872a9d6f03ec0768b809d6b133470d844a9d6719e469e4eb1806e12940494eaf8aea))) (q (q (ReplayFast.packedGroup 6 0x3d2e17b82b29e931a1c5574f47819a00ca3a7c1210e9d3d16216861e9e8719a430d4f3b8d023cea3a7c6df0e9d2c2e5858687162107be0f78c6a9e8319cc23f4aad8cfe2ab24b2c12112c93cfe10d861e9e7b086c3104f3b8cfe2caa79cc21b0c353cde10d82b29e6b1a1c5814f33838a05fa798cf2314312b4e339862095a32b445694f2f83f20b4c1494f2d8e621cbc37787409e5719fc3438ace95a31a045684f29818a0a4c016816c9e4f1ba43974f258d02262a791c67f0d022852790ccdd0a5d3c7e5998687165129de78e8a770cfe29e278ec6870d0229f2600c0e31801280e2d18a02990b06cc6424ecd89d63b32613c0e3184d2bb603f8aec9d9301847644eb581c63ad2715c1b91c55384e26d8e129c0f13bc703474981c61d22782c6cd1e093be60438ef89b1f01046c74aa7836a2a9a6e5c0dd1b953c6e1678ec29bd303746f4487d81ce21f243dc0e510f521e6269887890e70b0c439486b80c621aa78ac59d1e293c2e2cc8f0a9de7132c7794e1f807e387a5d6c5a917593c660888d249d570b6c7554e638b3a398a433c05f10cd215606b885499670e3c6594f078e723c1a151c2d505452e4e1ce8b929e2f18b43844f1582d21642789c0810106392a788c4f105ae034a787c6c907093c360ea8bc29e1705a477a4f0986260d3a783c3c1160d37663788dd89e0b0e1c1c68393199535c60768d709e071b3432a452d863e1aec2964f01861a0e441c347c1852e1f023a0c4eb05ae1a92384c7090e8124460f589109dff172473e4aef8e6e1cba574cae915de1a243438ae695df2ba4593868d15dd2ba633f86830d022ba277eca3b0d162c0a77dc38b053e32da434c03710d12b8608c8ae09df301940758c929def079416282309c3303ac70c4ef58a3a163a779c3fb0942121a662c1f919893bc6024860f0835103620683ca9ddb04446a54ee983e209123bcc2bb01d21acc3bc4ee58102041c0d88d0c9dc7076c5eb81d8980b18b460247a98ec61ea41044ee18b4a14ea76bc189014d22ee45f867f11753b4e28a852c9d9f178c2b985ce9d3716240b742a386f20a8a742c1ab01ca200a737c2810f7a3b5a727c32f1d1538e61ea85dd10861fc22f7c1b90a8a0522172c2e507a917ae2f585ee9c3f05f406c80929c3b1864704c6cb0a7517be2f787189b2b0cc442d4d8f853a02526c3c32f1a4535a603580670d961b142ae4d5b838a17726abc1eb19f934c615f8d309a9f0a7467a46ff8dc21bfc4164c458de6311249fcd4f194d24f649f867f127907be43787cd105907b60f781ed0e95354637e874b10d934b64028d35193634dc0068148997717fc30d4c41810234b261fc80d0f59303e1628d948caf1f3419146538cae1b143294b99802211325cacb95181e05ec5cc4b9582fa05dc5ca4c3d8efa051a28dc51b0b4a39ba5d6c0a3098d2e6e1ed81e096b7079460c4b579aae1c0a5aac3fd090d23160d88ece91672314381411f8cea047a384c017000e387208fc11f0e0b1ba465d411f8e0a1c2439d811f09e6033c061806b00d20194011801b1166078445085670ada11fc45588a70826144c296882710421fcc3e9883f0bae0714446836506c2225409e889906060c7c102827105be0f441d283a70e5e22742e78841872a21025a8c03d00e2106c3fc875496971d4c3ff84448e7719d439d83670dd21c321afc6ed06be2e6a117cd730ea608bc422482b87f2387a385c7f90831070611c8783029d047e06186e90e6a310c3858365175a0d840f0811f1166228444c8895038a22340e085630b4e20ac2ea48b787423a12415c303019e01a4032883f108e1f343f98321063e0474102827105be0f441d283a70e5e22742e783951055070644a830300d20194011801b027a229c2ea883f108e1f343f9831f040a09c416f83d1074e22741ca81c1115e21062ce882b82d206820e0c205104214542968611082622da08fc11f01861ba4621870b175a07841b0806516b201940358b5716b601a45a8862900ce2d2c44c88b90662195c3948b54823f310c1b086e90e162eb41b2806900ca047c45988a11132070444a47d78f9a0c820e0c5db060620fc42387cd0fe60c7c1ea820505be09c208fcc4306ca15b4374870b175a0d844538567023e22e461e8c40823f037c02d88b31102228444c8895115635d40e083030dca144c3a985d5107e21043e688210fae20ac190831f0a5a151c01c811f07f2110c7698c3f108933b61de8ca1871e0fc263dc8951aa62272623c59d0e3122de31088b6988b01a403383c506260d5a621c6e90cea32ea620c8bf0d0e22da61fc3ab066530f603580690bfe1952613c759100a361c2224c19857233f23a0c7410465305e149828f0626304e1c9838698230794602c2c70465300627d8bc59b1e20625d3c0c703c12c3e25b8b0d88061252583c6f30e592bb615e80db1a6d2b862c387d895730e5463b4aa78aea058a1dbc1bb05920eda54dc1b1020e053a543c0ed03120292520c4110da125362c48c8292230afc11c483380ae14e421f47e383f20a3a2abc1150aae055a3efc1b7029d1e4e0d8810702ee35a233ecd5b0e05129e25389ab0f261b846f583c5134516fe54e859f8d062a1a253c6dd0cfa2cb43c98deb06aa19f42df836b074a1ae435b86a11636244450c815d06e61f7c3f18823106615f44a6859f0b42) (ReplayFast.packedGroup 6 0x33926e5c0431b9540662018032a02f040c0a4501585aa0a4a809c40f09293fee0aa835286530e7c19448c58a8a231263ec59d0a52059c63e8fdb0b2531f62ce8ffb0b1e125c0b38c96865331f48038328a0231bdc18a86d0865304a4194500f807201c2806c3532017045436850098c361b343008603065604a40195007861e0c440195005873e10a48024315862a0c5c01950058266400e5d5832b061e00ca800cba50a4b1be429283170da12d7e0518b5e9fff0c5c1a74ffd8b5213127fdc59d0b192ec62d78bb094073944069809914053fe6294858e9fef1a0c4da4ff58a4e125a246cc911c6a123464a4fd7804e3f5a7f9c4a118013f5e00e813d196d20c62e18e648e370f1c38d83848a17142c28180d28c0f181c7eb4425884a14ea10ec6df1966056c418420d841a08740194ff18dee0904302844f0ca93f3e6ae84fa949f1a3c3438681149d39be15b8e6e9f7703a435582bd19e9338e3708ce28cdb02fc41c85b686cf0d9c336409f813e2926593867f0d0a1a045244c4386ca310a6c8c4eb14821272280c5011b2135f60358d7c962305a47e7440b8816115a51fcb110d1628fa04fc8ed1f761cd404f4fef8dbe20c27f6c0d105ae3fae39c8dd90b9e1cc27f4c11502ad3f9e27484989fcb087c30e4fe3825e08a41954fe188e609ca7efcba50c313f767b088ec999f0ef46674fdb89d2125a731c6f51cc53f5e11d86549e8f07cc7a34f918af23a5e2d6872e9cc7114432a4a858de23daa514ca290d221a0c5154a29950a1a145144cbf997e1c0250fca1f1f2128e60d081a501da02a2387c6d50bfe3a5a04fc09f11d90a2e1108620813f1c3c04f85c91cc5027e2168fd71f7616a4387809f1eee021c1458fbf072a1b34301838514721c846b44efd9dfa19fc3428a3c9cf719cc73d409f8b52008404f843b1eed3f6618186e106652bee18c838495f32bec33f8af88e1f1c3c2b84fd78c023efa7eac67f13dd3f4e0aa834c9e9f180c107861e85173d3c066828b14713f4627484eb15cd3f3e1ca8fc69f9b0e1c1c4808b06313f2e044808b07113f2627885ce9f8b03040f08df894730e5418c803302ca0e2a387ca390e1d3c2e06385ce86330c6418d8032996f022404381a48407180c101470f8b4e32dc28e89531e1605a429d8593025604c438788ec999f0e241c3808b0d92333a65bccb711d93e267c48f6a996f3f142d3853b072a32da7e3c1a1034a03b40f04fc58d963efa7bbcf7709893d1e165828e999f1ce41de8ccf07121c6e16b872c8e1f05a41ca8fbb09221c6c390870f1e8e333a7e1c0d10b9d3f061c28ccb0da13dae39c83bd0e5d32de7b58cc3098a11dc0c68cb69ed73dac7dfc6730c313ef621b8a458806125a35bc6b70af928e621b88ed91da1a0c342867f1471290e5218b1b0d0a2912521c67f1485315e342867f14592ec662b8c4d09522ec25d0c1d107e1144628886bb174132de30c8cb70c413eee36a8ab899bf10c45c64ba199be14ea336c66d17413ee618983c5070d3ece18983c507093e9e37d8a191f1e2cca51bc68b1431126e201849a91db23b4344868b146d2b9e39a8ae69e5b0e3c79687391f4d290e3458a42964f2c9c343868b148d2c9e593868f149d3dae2d284370a763dac366860308220e2c24e810b09be3ecc0b74ce599ca0c8a7dbc6590c313ed612886529f67169404684390066100c263818d0a750e2e1c5838705aa0a3a7d8c303113d3ebe3d584c69f5b180c107861a95bf1a0c56f4f4f9e9e0a3a7d5c31307193e6e16f8f9a99df16a46774f7d9efa1bf27a7c6031e9d338e181886319c53e561208f949f5303b40524fa7877a3c3a7d2c84f100d3e8e77f837b0e5d28c63408a308dcb0c0c372874a9cc3188430d843b1cc132de3668cb69f43144c297c52f10593d7637b8f5c9f3f1a047cf4d559aaa31aa7cfc68f13e128c63428a309f3b023c0c24f9b837a0f527ccc1c513110d861b0870c95cf1ba4395431f86060c7a520c40f1481287e3428683143d28d651a8ae69f2f0e3c18983b9070d3e5637b8f0895cf2b9c347868d146d2b9e523869115cd3e4e363858e946b1a0c340868514693e46511869114cd3e3e0908bd49f1b0b7c1554f5d848219525eacbc71eb92ade3418681156d2f2e5e58bd502f22e1a7c5c52902d6163a7c4c6c919653e1e26f84969f0b0f14379872e99bb33742984f838812139c24b4f8184360aaa787cf0f0e5d35561818d549eff1bc43684f7d90de20bc6304f7b838a275a7a5c3991e953d5e7ab87009ef304ac0194ce599ca1c0a7bbc49d09be131a7bac1c512d532f62eb8cbd0df939760b780c7005e127221cc5a50872397279dc35d06993c7e79d8f1e9ee70e9c75d4f718e6a3c9a7b7c5a5085604dc29d4b198d022c6258fc67f163d3db62168bac9ed700947b54d679ace1c027b5c0cf09393da6208849c9ecf1cdc5ed4f658e721caa6a8c5fb0dba35427b1c4eb05ae3d8a100c20103e6186a7b1c2930062127279fc4131e7d3d862168b8c9ebf04440b74f5d8e023c8643787cd10423c82297ceeb0a5d207e630881f19c13d6e6aa87029e5b0ef47964f5982b63cca79bc2f71e6d3d5e32b886e92bb04844ae4e879d0e0f527aac0e91b111d3e289874e9ea71afc38c4f5185f60aca796c7391e593a063698e809e9f07cc30f4f4d82423382335c66b0ca1)) (q (ReplayFast.packedGroup 6 0x166444a8899188a176c44e47778dbe24fa28cc93d1132311444e85190b5e22bc44a877b0eee15c42cc85da8eef311444e88951776228439a8f710ada0e941e987ed0f9a329c5f2859d0eed1dee44c8c45113a2eec450893d0b5e22bc0e2888d0b3a176c39a87778da61c641d088910d1622fa2edc8c30ae21b7c2d985b58856250a2d9c6fb127e15c408e8e728a3324f4061806700ca047c461889511321b7c6378bbb188a21bc436887503c2228444e87cd1052210c0e3893f1aa6336428c80450ae214ac09287770ef61df43ac807116b2219c5a745818eb201c227ac023003615b409e421d8d921b1c0b48e65072a39120dfc1bf0dd2230a0dfc1bf1142087449e8581115e16bc27a45818b6624f42c085990b3a166c36d870110ea210c44681c51f1e177449184f91261160627a81bf043a1b1c2d685b5127a07142ed832f0df603341b4888d1cca0f2c44e83a70b01176e37988988b6b08742d986db127a1c0443b87f307aa21d442185dd0d621b6c49e870110ee1fcc1ea887510861774074805b07a60aec0dd84cf0d8e16b443787950fba16d42c680cf004a362424f84968b6b390c44145b3843a16b449e86db0d8e016c44286f311e231ac437887510ee1e543ee88430fe61bc447b85b50b5e16cc47c85db074a0eac1d388f31cca232c0e285dd1ace03a43b68761110e056c7208f33007e222424f8d8905ca0252444c8f509f223fa443c6c90d8e163c38b83868bb7176c732859d11e6163c1848bea8bb73354465458180d6019c60385451891071e43b87f310ea210c0e385db01d20f5228cc1030a32152210ec21d09eb1bc4455421d8de613d436d893d0df606fc3808875108621b43ea836900d61bbc44a88a11172226410e8cd906061c8c393888d113e04742c0889d074e4134625862d189116062ce8b1089eb14f40df86fb019e173c37786f306d2225410ec06b00d2019c6048c51186e150445c890f113107b637d8570837f24bc44a90590de21afc49e80cf0e7206fc2e7872703da13d436d86f30e0221d4421886f0f9a1afc061801b0b02166c65180a5110e175c10e890b0d0a238210ec21d1059221e46c8685118d160638088751086030c00d80a70baa175c4818303113e087446884f911b513d62c0905483db1ce435f9060837f416449e88950de21ce449786bf0d8e06fc0f684f50b3a415a27ac1ed0d8e008c0b6858f0b321b6c379870110de208427a89071e9a233c45e890489eb0c0c5f2889e866b05746af421d80d2019c0bb817d171107b636d86ef0de61c0443a884310da21bc1e6821d074a1c942ea85d701ce22bc0f6882f0fba1b6c48389010a2e3184182837110c619ec48541ed90521f5441787dd0f9a016c1818333066a13d449989150a2e31846af8ca71aa60dc42a381ed07fa134c02282bf1dc913d627a81ab105e1f346ba87530eb21df43d081c9105a05dc6af901689eb01ac0328b650c5a2d9a10ec0cd0e721cc437780cf0d4906fe39c892f20b21bc436d86bf0d9224f40118f8902b606fc0b784f517c2169c496821d125513d6380886f105e335c45741bf9f121ce4379892f112a24f482c86f10db61afc3638573111239942cc859b0b061c0443788750f9a1f74410884311ae17540df8887120e222c46a41bf8bae234c0df84f4910f006c06180a719c232e409088d1095e12845da44f58baa175c073801b0186029c0348065110e234c4828923105a05f427a8d55173e08bc5a2492f912a24f482c86f11edd235e37986ef12121b1c4448e650b32235c497888b824220b2444c7390d7e2f82443c88b11123c4c2cc8be1110d220e4418f131cca221a830c59d19913dbe37986db0d8e1c0443787cd20c6418444c801b004604dc4168be50b323dbc29d8943914a10c44a150638e720e6c82e90619156417e2d788aea0bb1afc623505b860a0dca487c62b19c5240e48784f912053d3639c86f30d7e1b1c1828901071e399446787190b323d344825059a0b21ba437885709d03167474050598ada230a82bc58f20ab008c5f08719073605b24a1c68d0d12250a829c1210a651d2e182874aa0a311c429d504f8b321c623a1c74300e1413618483a70665412e704861ea0930b5c76c8c169e6f0e6479b4c27899a309a7fec0a31ff93fc63378ff09fc70e7c7f14f0d8e7a3c326c7c0db1b1d3c9e39a8f269ff316747fc4e2582120552117c061045d2436042890c9a43017c6904d19835a389213fc27f1a3134b602f8d2c9c3706ac80b485d984e326c42e8015000a386a743ce87194d0bce17d82f301a52bce39b859715e53c9e374872b05ba3c9a823c6ef0d461cb2822c6191f5a2e92821c121194d410607d8d4c999b3334653471b8e5a0b5c38d8389022e05ba81fc1d7207140f6247858c9cff1cdc73f503b85a23b0a81cc3c301a52bce2e185f295e32bcc599868915e12bce33f868315e53d4604c8f50a06f021c04684c4a06b02240468592a0670d441248356a06313542ba8b54a05f1b1c364811aa05b10dc30c502b81d602a2814c60108521862813c78b0ea9409632486d09c430e6c0ea8e20a00b10f480250238c06084c30d420184020a4a756c1a70346042c756502180ae04f27e6c03302ca3f32194c2290651407e14b83d0a03b10a428f853aa033023480c4129873e059409481a49ff3059c7fc501b823a) (ReplayFast.packedGroup 6 0x25222c9c39f0b4e32da1c8c21f0c550d9e27c85dc86cb0234045808907120e3438b86cf0b250d86043808b1dcd0a6e2d28437206d0676102862a8197168c6dc402b811a021c261401d92a20d84065802b003a159c22b401d86ce007432c83650e0900762b6829b0fa603040f0808701120074013813d033a3bbc04688a30cd616ac182888f12260e4448b466b810e022400e8027027a067477785ab06421f443e687990fda223c45a808d038a2e5c7998bd107a619dc1b789168b57021c044819d011a23ec46688fd072307145cb867717a10a6e1b0808d010e0a6c230845b0982249a14dc29b0ae60e441b086d30fa603040468087004e0074044866b08c215b422d81e1027a13040ce85ab11262f3c1c9871e8cd70d8422880cb0fa60a6c2b985cf15cd0a6e37587d3010e022c04486590536209c44b8ca50d9a1c14335824f04920ab244bc391018202340438027003a022446f88e711c623a404f88eb12a6077c09f88c911ca07140908b9717a219e45e5482786c20234043846108b61304476808d011602245e78ca50e521b3c2ca88b085370d843e980c103c2021c04483910ada0074013813d033a0a5406480c105fe0a54013801d005215b422d813f1dde2e341158c0718920a6c14c8bd88fa715bc4a8456b8d921b34327436186c2021c0458ee711dd0d864a88659128a03240438027003a02243e988271bf206743898395027a0d841e5856b1ee1209e4a280c10ade07823e9c945018207643e9856d1ddd1f4e00e8027026e021c0448659111e231c44b85670ada15bc0aa88ad115222d45db854519c2209c41087d3107e226c1af8cd91145226e416889a98932e5c447456b8196254c2b585630b9d2e56045808906263292463cb95118d3116239862098131b247814c07810e022c5b98b6f052e2dd25ffcb6f0c1e2dea5f5c5970b252f960bc81ca928b021c04588ef073225125e4c08b01122f225e7c08b01120e4c1c4407d811602241ae807d17930e3c1c44391811602241c88e7490d721ac6cf8aa6977319d41b04bb58b4a10dc7048e6a909700bc293816d10952ec624785c10b192e7e15880ef014d2e6e2e48d8497130a843d5499993022664090895896cf040c0dc814896cb16242e7414b8206052a11ac1e504692d8e03a8b599b4205125a7c68713152d3634389c4968b368403a4b11899a321c0a24943897638da49fc1b7202d24ce0718d6c92631294600492f8cbe278a496c153005a0912495c2ab1491248e37b8356922b0e9c63283d104f23e32487cfff1a3d242e2ca8e150ab9103e20785850939241e39c83990782391a055c04f01551bb6278903a86c31bb41b0490586d209ba481c523202524062b4843e91ff017447f4307860e0c8247fc05f00c62d32446c0e10d66223247cc5d3039923de02e80e1056e02fa450c8a11ae523d636b904e8d231b7c2d78cc0812305f401f80d901221a4470f48f38b2e168c0b748f18e2e0aba470c04b2055236e02a8caf026e05ac1c3410f8216043c2c7435b8b4e14ea185c35b0615236604582d72081235e162823691ab18a443348d389b63c5a468c6a509e21cba467c2d70525232e39c90390e5d231e5be8bcf02f22f223d4c041053a1ea46c747c58f421f12461c037012122fe0838148917b041c0b048b98736068a457ced9051922ae27485891619229e2b984e9161922965ff854517f122562598894914335e4173489d8576342244cc3fd09a6111a44ac4df1489224618483728f73079c14b87b8880f2dd45b7840716e5223615b82ec91131ff43b4488782220552442c04d0279220e07981e09103139c204845690cf38ec2238841802220a600b8cfc8d3b1a2c342869c8ef7100c7ed462b8bfe3d0a302c5970b86163a2eac10902ad16d626584fc864f0d9410f85b5064e1c4c6f9861a8b6b1b3430d45b387220caa229c60508a61952208c6cb0b1e164c2088fda8a9313a424a4359872e0d622a3c38f20820fc21acc3590615146602c901889eb18b43138c5287ff0a1c04f43d781d2369a1b8c0e905d213f440e87c883d300e4082817701be071e0b0902700e106fe07b80651b55051626983fd0889047e0888e9a819f0f7c1eb871880b706e46e340458b323bd200dc01b115500960618b9a8037146400d8735037e047c2d6872f127a16bc19788af09ea15b4012804507363a02022c8a7112a2f947d04025927a16bc45780cd018601ac03381e111420f2c420888d17ca07145e785451771006e28c86e7065e24f406780c3004a006c2b8889511860c0c637886f0f9a01141b488a1063e016c0a285990b4a169c2e788af114a12540538bb0828b24f444f811d18de21b4414886f105e1f34067806900ca144429d851d0b9e22bc2d78c6110c6071c626854716c630dc269862b1055016e102806900ca11c41394045918615c428c86e70a9201142cc85b50b65011628c8143028a1ce449e8c6f10ea210c43688290faa21bc41787dd0f9a225418188810dce06fc067805b0b9e417c457872f1ed6145c63083a5113a31ec2ea85d710c6151c26983ff1fb20dc43bb81e901ce0afc0228d0c8b671ce444a86d70b662f8444e45498e72230c637886d105221bc3e68519112a0c0c2b886e7037e033c3a883a50e5e16b42e785490b3216d428845db874a3a5a28cc0cf0a32173c2d6811f0ae2)))) (q (q (ReplayFast.packedGroup 6 0x1acc2018b810966125a1a3c0fd17020d1c26684d116fa192c5c3434781f22db407e8b8101aa00ec3118083166a0d1c5be8eb50a7a152c16082c316f22e1c32186490aae2da4681c5450cc71ca45c14557868a055c2aac1132015152e02e8d1d108a2da40d481ad16d62de41a28e8c868f03f45c0803b18a2188c10287530eb63454427834716e2192c31f8b87170a1a9c331845b17fd0d1e0f382bf046507f607a8b41007603f45c080d5166a02f426584cd099e13445bf8b7d17062e1c2ad88810aae192c1978b71046207ee6818070829b03d45a0803b01f22db407e8b8101aa03140d58de316e207ec26584cd0aaa2dfc5be824511020cbc29e80711a0a05320fdc0d501ea2d0407e8b8101f22db46f18b71035600ec04180c7018a2cd40fe8b7d03f6091419780711a3a1d4c160877d16f205341a083470a7a102a0fec0f916da03d45a081ab0106017407e8b8101aa21742a28d7317061d4c6a088451aa60b0c6e38b7883f7035407a8b4101fa2e0407c8b6d1bc62dc40fd81fd0062031c59a854b08ad155659a84cb099a133c5bf8b7d170615544404de3810606ac15f8d1d181e133c2688b791706371e3948b869b67054c5b44d63856e0a5c4508d63050131ee29e854518f523960dc81b511c936ae3ff8bb718e2318c5be8623089536862ad8b829b03133c6c04d9f88c22e026cdc3811e5d36166f18b769af32ddc1248b6e9ac324a45b74d5f80ca03d40694d5d86d605d40b64d57835a0aec4224d5381060b0469b484d8162133426584cf09a22df45bf8b83170e023444086ed109a2dd2699c2b9057e2dd46cd8b729a1b340c6ba4d09880a3a7219ecb77067a2da2678c06501e611cc5bd846908f22df45c083f9099a11f45c2801d189a13c406982b505ae0b6c5b98d3316e133ae0d581a916d22dac660c54f110d24b60f282b901d213c42758b8316fe02142668063125a201c69a8cff1a6e08c40dc81b5065e23964728b68925b0ff423e88a9888e18a45c247bf80c62dd4074803b00e21d4c3ff8d150f7e2dc415c81e512e208c45c3832f09e213ac5c18b7f1d9605140dc81b50a7a2da47468b6a8f7f2dd4074803b00e21d4c3ff84c90f7e188c4898b8709e213ac5c18b7f010a051429e854516d224b4443834516d62de40d988a88f7f34bc5bf84eb0f7e2e1a65bc0f31d6e2d04657c03b18a1329601d8e3098f7055c5b441bf89b206fc5c14c5181c601c25e7cbcf088d31362398b7b07f22e1c34e86a716ea09745e84c4b96ea09945bb4c4981d236ca47ec69d170a237c47e8b40980f0a5c1744bd9867a2dda3dfc7bf10b12f463128bff1d222f3e7d2866297970ff443c880f1a6a3a425e2c4e9081d2ede19c8b76972f020c6ab4ab996e63a2c5b5494992e225224bbc017180925c607482c711a5254644a8b7a837f134c2668b7f170202340df49278b1232b234dc0ad0c4e34c43da87eb0d3619e45bf89271959253e3548627003a0ae403081e3001e005c00381eb16e60b541478293052a0e041748b6b0f8634d46a08e9100e22df45a0894f170613740da838a929f01ac16a84ed037e3a8c5c080f309a23eec0d48b6c8d371aa431382b90d350a4635486270716020c040800f16e62dac655838105aa0a54148438b8572018467e8b5b19ea078c0f58b6f052a2dcc1518e89198e0df41c5488f8c4e0fa44474927882213cc4a78eb716da06a40d78926929f139c03586271d462dcc0f58d311956345414b875316de3e0c2598b7b1c5225265a0892984be2dda208cb810d3a2df4656892908222de2494c1bb0366249e5c1858916d510465c0869d16fa102403586270176007415c8b35124e2dac0d881b516d22e0c2ad85850afe22040aa8159003e0cbc80882370f6a104440e849f07ad249e2c48b8303722da47768b76889f2e0431182b907d2007403682df166a1dac26684d1099e2df45c38b8300d621345b680ff19262de46ca844f16d10fa6001800f07d12136276806b0c722e1400e86a3109a034a492c08509961daa426c639170a03cc5a0864b16e2188c59a872916f2113c5b4845b06622dec46b8d031c51113e2278451003a1904311806b0aae0cbc46b8d150ea601c401a8155022a40422abc1570aae044c702471d966a1ca45bc81b3036e2dac5b48589023e04443ec871d15711efe1fc8b7b0d3a11c45c2469d8d560af407487bf05d21894266884d10ae1a72426c6ab057a03a43df82e90c4a213434786628f7f189415e86ab099a1efc405869e92272dd415e80e911a62dc4489891784922dda489cb7511fa2e1415e84cd01d22dbc01d80710ea61d74405881d1c261a0c1eb48fd857a03a44698b7111f7095c5bb48eb82a604440ac8b6b036a239e2a78b8291cb385c5b548e3980a2df246fc26b16ed233600e86a70d522e045ba82cf10bd232631683f909b61132318c6370c6115461d08099034d152e2a8854b0da115562aa855919e1231e77482768393037c0e448b592ee25540908970916316a425f48ad9e4625aa454c2bb1add228e0718bc50b69226e1fc8e90912f035c6b04893809e04fa2dac4a10b69223e163876a904f357427e47d3900634b438fc01508891bae2f180fb07c20782335c11702d916ae0e28cea8b2704cc2c9401d928223bc00e8659043618ac310842d0b561a0c494865f124916ae00e894f0cbe) (q (ReplayFast.packedGroup 6 0x2dac0d983a5022604040118027005a2e1c3dd80d51d3a034c5c084e109c6137c5be8b8316fe15d40e1881110f220a65e58b7283873a745c084e31706137c5bf857501621e3c41c81610b7205d42e881c3193e2db23ddcb8702222dac0d9864d16e2018404080b5194a3c4c69b8d350f7614f42a98b7d0c5a20a422647bb82222dac04080b5036619345b880611e261dd44098d8717061eec316862716fa2e14440846316fe11745c085751de62dea6c3cf13005e37c45be81590c9a2dc4316811116d6020405a81b31b0d3c4e089811109ba136c26b8b8316fa2dfc6588880994b188c5c387bb82222dac0d983a50c9a2dc40308113016a00b45e58b7303d60dbc3dd82850cf22dfc5cb8c13805e008c01384c909a2125c2808b808f77020405a81010f7634ec3c7876d02c6136c26b857316fa32b45bf4bcb8526304c147464d97b21932454c4db04a22d0448982530e8e18945c2464d822a044c0168b35048a22a45be86458c8a193436848a9966a0454089802d048a0de45c3862302222dac05a8ca519e22d0445484db020200b474e80e117022dd426f84e304a62dfc5c18b8507fa15d42238bcb10022dcc3c58eed954e36be1b58292915333c44548b40994b2cd408a8113005a09141bc8b870046009c0698ca51682094407b8b80994b009c01180d301aa0454089802d048a04445b580b5115109365c2824d16dd305e761891291532cd41bc8b8709b6188c04088eb0e8d1d165c080f70c8735d45a0434b96fa091412386231e262dbc6528b40868b0e045b540b78046009c07b8dae816b02d405b8b87057a384a174c34b029d02de05a82b5020200b405b84ef09e213ac5be8b8316fe0ba4122832f068a2da42a2805b069732740a24345805a02d415a82e9048a2cd4088811506960d145bc90491edd0ba635080b7816a0ad40118027005a034c05b829316e61a941748d78816f009c15a8023016a00bc00f8b35063202dc35283798c86409205bc02f004e008c00f831906d602d415a8101005a0454294811916d212745b58b7f016e188c3258b7d06f221ac3314379982633141c640b7848a0f1460b8faa816b02bc15a8101005e007c011802716e20b1c16282b9057e2e1c5bc8b7516e634cc5c080b51e36357c5b68b41016e0dac18c838106f22dac77d8b6f0e521a9401d8b830e4a174c3a28529093a2dfc6b99027154d1d1631180bd015e2cd43688e0516fa38c46008b7f093e24d205bcb71056a0afc5b9802d052502d65b882bf16e60ad40168293058e2e1c2758b7f09de2df41fe84f11706008c15f8b7305722dd41628b79017a02dc05a8101005e007c013836b06320e041bc8b6b154e1e3469a8efb16de07943a2803b168209a44544d33858e2e1c2728d329a97133c2d68eed06762dac0ac853d0aa62df46a58b7f0aea05144028e09907216f26a5cd4b005e0cec0ac8eed1c122dd47668b87058e093c5b84e09857a3b345c34df3837623ac19d8b789b0306bc6c047eb8c4e0b1c11987b50fd637ca31dc2c70a8a18b431d47e789a2136c26b8b8116fa2dfc046885e85932db40d5832f01aa03045ba806d01fe2ddc19c8b7905920f3c1da87e71a8209247044f6f85822dca7aac1b700be3a743a9800d108a0b1415d8e1316e13d36311864b10b22df27a1c03b1e47091c5b74f1785a23532789c2691f693c0e041829719e934b669684449deb33fc4884eef8d5a21f274ec0e301ce3a72774c46916813b9e46f8b409dcb11dc5c2488f858e223a765ced90525376e149849d06d6376a75ac0e501c23a765b688d916810bb615e82ec9d0303846ba4e75899e35ba723c46116f939162a2844a9c8333c45a04e139bf22dd2450c8fb17091f8e5a08b79079e0aec06f891716de228414a82970fc62dca704cd7316dd37e61278b7685db1aa41764c19807a2ffe22d8b7a8d3701ac00e80d31d460b641678b7316e22dd404181eb17fe038434d8c189be70b1c264869e9bc7038c6b742c389de115a0a6c2c3170e0adc5ba82e90299360e05e80af056a01a400e83fd1b06188c63182451dd22dcc0168b6f056e00ec5ba80710ea61ffc222853d02ae2da42a2814d19262e0a6c1c0af1c6200ec6bc42c985760b245ba8b8701fa13946cb4d0581f237825e8c4cb07f61222235c46b170909665bd83f917a10946128825916ea1a745c248d991b233c612a8b7691b323642348b7c989b03a435985b491b32dc446f8b850c5211cc5bd83f919e22e0c26c8447100e33fc6988b73189a2ddc12f826516de23645ba4c4d91be2e1423c8469170231345be4ceb84ce2dda654cfa50cc9236616b808b01e6019446c8b81125a034a5ffc01d0c52189c5be8d83170d23761698b7301060b345ba82db170e017c15a80e909a21aac46e42398fd61a7a0e0c54d1705004e0db805f0662070469b8d3f1a8a004c11c41c1801a003c0e04a9b8d5603a415a82d905aa2dc45b9894916de34c46548c068f4f020c0f58c188c930ad416682cf16e22de40f583310c7708e43c18a9a8aaf1aac7aa454b96d20d1e1a28b7885d3020c3258b7d00c618ec5c280d5018e031406082e9168203dc0798d5f17022db45ba84cd0d660adc14b8cf5035e33ac5c142e983ce08143258b7d0c762e1431180d5018e00ec0388e310ea61d543ad8b7f068e1e9c3e38b75056e0a5c10482e917fe) (ReplayFast.packedGroup 6 0x2d40808023004e034c6af80d501f22d045b681ab028e348419dcc9b00061602161c0270046034c0308b69005e2cd40dc81ab03622e0c5b68b6b1c5e045c322854d08ad0a166fc8b70849b2e1c32586a484971e046a2814f1b7e24420e1c78d1a8a07ac070c3310461018605a8101005e04445b5808101c20cec0e18b8705a20b7416b82db16ea2de45b98b711d6a0dbc030824b049a2df45e58b8305862dfc55384d51a21093607081c3170e0b6c5b8824d05ae2dcc0f580b5018a0b445ba82330c522e1416e8b791b3a2ddc197811116d60dbc75a815904c22dbc3dc83cd079e37ac0f08b6c849b03840e18b8705b62dc4030811116d60b745bc82d716e60dbc1688b751d6a0cec0688081016a040401787ad1a8a1e2c7c68d36849703840e18b8705b62dc416b8b7303d60b445ba8eb505ba2de4068811116d6045408980b5166a188c7028b7d1f4a1e4411941c381c2070c5ba82cb059a2dcc5b8824b0f5a09343118d30849b092c3d680e103862dd41668b7105962dcc0f588e301c2070c5ba8111059e044c34980d1005e115c6588732849704445b580e103862dd41678b7905962dcc1b782cd16e207ac19d80d1016a04040178d3b0f160a140b186791edd070e1258b7d03862dc407080d1005e08fc2a984568497070c5b8824b168201740888b6b01c20b645bc82d316e60dbc75a833b018a020405a810109b61dcc64287c702ea09341e683cf03b22db2126ceb50f720bb4126424b82222dac07081c316e20b645bc82d316e60dbc5bc88d916da0f3c75a87b904962dba0e1ceb5067604445b5808103862e0c26e838b168211945be84110c4e11aa208ceb50821119675a862d08232d6c6b0438b867601840888b6b010202d469b8d350ee633fc1c58b7d0c5a30146918017065e113429e815887170cec0888b6b010202d46b7888f007a2e1422e8b7a838702d40e184d109b63c4c5c08b7d0c46156c22c846516f62d0471487531a2a08dc19781588387018475a833b01c204445b58081022a044c05a802f0ee61f1c67f81c316f20e2c5a088d916da21ec35486ab170a11ec5c0438b867604445b58081016a0384068802f07162df4316848a8717156c22b86230ed5070e75a80d1018a0b541488b73170a07ac46f8c051682070c5be433b81c20344062811116d6045408980b5005e008c01380ad017606d40d481b317062db45bc8c9311b20b645c38b4116e2070c4698b7c83872cd434d855b170a18f422b40e182222dac08a8113005e008c0138b350c9a2dc407080d306762e1c3198b7f0b2a2df43c78b6d01f634145ba81c3036a2e0c2ad8457082218f45c241c3804e008c07080d30f1e2db475b833b170e34145ba86ab09a203540e18b790c9a2dc40888b6b010220a41c5478f8c662dfc19d8b87182604445b581a9105218cc5bf80270046038406980d50c9a2dc40308081016a0404017802d017e1e3c5cb8ddb16e520a62ca8b7d0c662dfc3118553110116563198b7f06762e1c013802301c2034c06a864d16e204445b58115016a00bc31684db10522db40d48595194918ce19d8b87004e008c07080d301aa19345b8806102222dac04080b5020200b426b863316fa18b44148b6d035202fc2ca8b970f1e2e0c7768b7290530354408c8d911a62d02319c33b170e135c013802301c2034c06a81c316f219345b8806102222dac08a8113016a00bc59a881108ae188c37786d10c662e14466890d0d3e06a442b8b6d1a8a3414119894f16e9204619d8b8709ae009c01180e101a603543268b7100c204445b58081022602d429e8cb1170606d42ba8e09017d1656040848b9a460cbc6e2433b804e008c07080d301aa070c5bc864d16e201840888b6b0102045405a8101005e00b43948b83036a32945bf84d5017e1e3c553836b05262dcc5cb82698c461a92070c64d16e2038419d8b73099201840888b6b010202d41348b7d09da139c2778b8316fe2e1c0da85750cf21dd4409882884d319345b880e106762dcc264806102222dac04080b504d22e1c27884eb17062dfc0da857507fa1dd44098677091509a60f584c902222dac05a8c050c5a1ed45cb8809036a361c5c183fd09d22dfa070c1c316f2193408881151d3a1eec5c084e309be16541348b4101c2037c5ba8b6d07ba34aa134cb6b1d3a2e0426f8b7f09c62e0c2ba84e1170e23645b680e516ea2044134865290232dc474e8b8109c22df431689ce8677070c5bc881116ee0cec4754811899219345b8806102222dac04080b5017e1dcc69b878f19fe34d44088b8717fe139c5be862d12ee361e264844697ff04445b58081016a13243268b7100c202fc3c78811170e34dc69a8101005a2dfc149836b154e2e0c2768b7d0c5a0ff422348298992122c1fe83fb17fe2df2408c101005a13c42758b831dda2dfa0e1c11116d6044c080802d074a070c408878f105213c42758d87170520a6408878f03861eec0888b6b074a19345b88115022600b459a8df10c4638145be88291f4b06cc05a8101005e0dbc5cb8f8d82c6134c7b7c5731d9b12745bf4df18d4a070a6c3cb7f154e0dbc4144ca5893a125c2cd858e85873b341614bcb8ab60b0a408c113038604445b581b3010202d43268b7100c21eec05f84c90f620e9401686a50c4634c441447bb8046009c06a8e9d01a613945c041c38222))) (q (q (ReplayFast.packedGroup 6 0x2e0c40481be82bf001c5c3806116d206c404080b716fa017c05a8b751d6a058c3ba880902be13ac2788b7f170606fe1fe85450889057e05b8b7d00c22da40038b8716ea057c05f8b7106622de43948b830a8a3ad40d880b50102017c0b18775107a00bc2de85730aea3b320b1c06116d202fc5b8815f06622de40038b87016e15ac5be415f96ea058c05f8b71016e2df40308b690046009c0af84c9099a06fc0698eb71682216c5b6415f96ea057c5bc8eb5000e2e1c0308b690362020405b8b7d016a04046818d3e82bf058c75a80bf16e200b40e1824b02be36bc5b941c3816e2df40308b690046009c26484cd01a62e0407b8eb7168236545b641639d6a001c5c380bf16e201845b481b1016e2df405a8101005e034416e82d716f22dcc198836f03863e341254007817e2dc40308b69036202dc5be80b50c5a136c003816316ea3ad4126833104d62de20b1c00701a202dc5be80bf16e218b40308b690362040416582cf16e62de40f5864906de0cc431d853d10e609345c187ad1d3a1e2c5c08ecf02c5001e05b8b7d017e2dc4316806116d204040118027047e001c06a8e9d1d6a08e40698b8116ea0cc427184df16f22ddc5c18b7f07b237044354007816e2df426d80bf16e201845b481b10102017c05a877319fe0b245ba8465180a2d040038d1a859301845b480bf16e22ddc05b8b7d09b606c405a808100be1dcc67f862d04b630445b7424d816e2df426d806116d206c405a8081017e2dc43168d22847f02dc5be84db017e2dc4316806116d206c404080b5065e348c11cc0b716fa01845b481010046009c06a8e9d01a62e0427184df170638ac5bf40bf816e2df40308b690202008c013802d047202fc06a8e9d1d6a2e045ba82cd1b2e3c5c6d6824509be2e1c5c1832f04a62dfc5c286251c5502fe11c823f00c22da40d88081016e2df405a80bf170e2ddc12b8255170a2d043128746817f02040308b69036202d402f815b047208fc05f8c9b0ee61ecc81780b716fa040401682db048a0cbc18b8d3f00b6046c29e8b830a5213c42e787290bce2de41a88b6d076a093c1e78b74847f02dc5be806116d2008c013802d0992136c26c84cd170e2e0c5c082db208236b412280d301ee0b245a0423982b6018405b823f11f608e211fc3b11702056c11f82d9049a01845b481b1010202dc5be805f016a008c01384e501a61d143a988450ad7136433143b182b608fc16c824d0c4601845b481b1010202dc5be805f016a13344548775170e2024148ce450cc5093605b80611d6a1eec5ba8253047108fe11f88a082bf02dc5be806116d202040d88101016a34fc2a28b8300be1dcc3d9876d0f1634641d8815f16da0f340ba8cf8849702dc5be806116d202040d88101016a34fc2a28b8300be1dcc3d9876d0f1637541b78dbb02ea34641e68cf916d908fe0ad80b716fa018401180270cb208e416d823f099213340698b811d6e03f407b8b6d0fc62dd211fc061016e056c32c823905b61eec311806116d206c404080b716fa02d45bb82550e8e2d0211cd02f0ad6193c365811a816f01845b4805f016a2cd41258623049a02dc5b8864b0c7e2e1c5c2823916d602040d8823f0ee620ec6fc8b750d521a7a11fc24b016e2dc411f8023004e035474e80d309c22e0211cc1170232191205bc0b71682092c3118239065e01845b4833105222de45bb80ad035606c45b68b6b07b63a2c5b98d0d1a610a46013806116d208e41988b79016a092c311824d016e2d04135832f16ee18cc5ba83d910be2e0474e8b9705222dca319c0b7168209341258623016a3ad41f4876a85233a2c5b580810ed509ae16782d516ea2dcc75a8b96816f08e40308b690c661654125824d00c22da446c8b6d035618f405b8b811d3a188c59a8b7704ca097c1358b7516de2e145ad829101022e1c5b586470c82334a31ec623059e08fc16a8b7516e22dcc75a87a68c672de4198859599e22dc2126c4c9047201845b484611702132c26884cf16fe2e1c5c1824d16e21606198847b8e522de222bc06116d2008c01384568497092c6cf44579ba603f45bc8d9706622dc2125c02f0496115c23d81c08ab71aac6e3448b807a3a7445184fd16fe127c4a6447b9d3a01845b481b9099e3ba4017824b08ae14f419dc06116d202d408081490676200a235c0b518c62dcc0418d6e849708e4197806116d200b406884c909da1384277824517062e045c38b7103723a742348b41111e119c5c2423980c22da402f80b50472132427684e709c213bc5c18b7f17022e1c0dc80851d3a1dd440e845b08ce2dec5c286a70b6908e611c8c9b0eb211a45a0846b16e2092c5ba845b081f38a45bd424d80c200b426884cf170e2e0c7558317124e103c08d424b84960b343f3824c88d711a45a0823919361d643c28cff016a0e2c2358b750162092a235c0b505870b0c038438b9c4e0b0e0038230847301845b4802f166a0e2c5bc846b017606e40d581b117062db45b588d9022e04645a082c316e2153422b82391c0a2e0475b8b8708c61a6c5c2423984962dd405a802f166a115c3118e05046e2e1c3da86ab04710b0e16c82c288d701845b48101028d0e2e0308b69020206dc0a3424b80c22da402f80b5020200bc1c582cd059e0b2c5b88b7916e606dc041824b1a6e3a746cf44118f0624421c5c06116d2) (ReplayFast.packedGroup 6 0x23645a0814f10121d746ba414f816e2df408c8b8700b62e0c46c8b4100c22da405a805f0046004c0af81630ede13c40038b6b005e05145bf85890e3a125208cc01300b62e0c05b8b7d02322dc4316815f004601845b480b5017e06ac4088b6c8027008c08c8b71016e2df40308b69016a059c0a781bf170e18b40098b79059e0b545ba8b73153634c45c087b510123b444648b7f18fe2dea0a7c0d1004604645b8805b170602dc5be806116d204040568e9d1d6a2e045ba845705a20b2c0a78b8716e61e143168ef4837f008c08c8b7100c22da405a810105ba0b5c5bc8b73036e0cc46d14167804604645b8805b1706001c5b5806116d202d4080858916fe02140b381bf170e0b745bc81b71b2506fe0b3800716d6016c5c1858916fe15cc011811916e202dc5be806116d202d431680131b322de433c82d516e5059e068802300b62e0c0308b69020202b474e8eb517022dd422b82d10596053c5c38b730efe20340e1402382322dc402d8b83016e2df429e80231d3a3ad40af8b8116ea03442f1845705a20b2c2e78b8716e618b44888c3f0385008e05b8b7d00c22da429e811916e2016c5c1800716d6008c01381bf035606dc5b68b7911b2179c3948b41170e059c7168b8112e22dd476183dd174d059e2f380c501a2173c1e1816703bd06fe11b806116d204645b8824d065e06fc5bc80b716fa017c05a8d371a82094c08c8b71000e2dac0308b6900be02d40168b9719fa2dcc0f283811d123a2c5b78ec1052a0f3467b8b7484a718a46ba82519dce2e12126c1bf16f2016c5c1824d1b8d06fe05b8b7d00c22da408c8b7100be02d419881bf049a2e1c0b18d371a8235141288629170a3bdc161824f16dd094605a81191a462dc2127c2631681093608c8b71016e2df405a862d1a4608de02d8b83000e2dac017808516fe13a411b41bf80b62e0c0038b6b005e03440df8085047f2dfc11bc589093906fe08c8b7100c22da402f80b51a6e35140df8b8705ae36745b941bf816e2df405a862d046d046602d8b8302320b4c5b982db170e020c05a82cd16ea3ad40308b6900be0b645bc81b70eea204c0e188450f3a034408081bf16da0f3c40181b70a7a173c2e881ce8387001c5b580b716fa15cc2c4887916fd06fe08c82d905b60344062805b1706001c5b58db70bce059c0f08dd90b9d046602d8b83000e2dac08c811700c22da405a8101005a2cd40af81c3037e2e1c1bc8163048a0cbc69f81b708f506fe0df823f168202dc5be8df91225070e0df805b1706057c0038b6b0232045c0308b69016a04040168b3503862d0446c8b6d035608fc5c3837902c609141978d20847f02dc1288b7c838702dc5be806116d214f40df805b1706057c0038b6b016a0404016823f038606ac0db8b6d16f2179c1258b7f0e520934063805b1706179c0038b6b0232045c0168b350e4e1b4412782451e0e0782127cb87016e2df40df805b1706057c0168635170a2edc34e834b16e9093605b8b7d0e522e1c0118027182d092e2748b64847f016c5c1800716d600bc042800316fe01c42748589092a1d742e7849f103a08e62e884fa8387017c69087751ade0cbc4048009048a188c42c41bf80b62e0c0af800716d601845b4805f016a008c0138b811c5a138c5b680d3035603dc5a0833b0a7a178c2e7858916fe021442287530e89057e011802701aa3a7406984e31701016e0af8b7100b63ad4709405b800e2dac2d6805b037e0cbc016815f16e20b641228b350232045c1bc81c316e6020c311806116d206e405b8b7d00be02d43ba88091c89070e745873917b506fe0af8b7100b60b640308b69037202dc5be8545000e2dac05a8101037e34fc0418d9b16e506fe05b8b7d1d6a1eec11c8b7503862e1a02dc15f16e202dc5be8023004e06fc02d80d51d3a3ad45c08b751e2e0b345c38239038718941298b8480b72de40e180b716fa04040308b69037e016c3c388090f02057c5b881b90a8a001c5b5811700be02d40168d3f1aa600445b9844d05a6188c12286f306a1070e0df80b716fa04040308b6900b61e1c404815f16e206e42a280b5049e2dd42228eb5002234fa0dfc15f16e201845b481b9016e2df42a280b5065e37e45ba8b771d6a09541248b4116de00ec038875d08d635bc40486231731057e0df8b6d03862dd405b8b7d02be2e1c316806116d202d45bb824b01be08fa125c1b90a8a02fa0dfc1c316ea02dc5be815f170e18b4126806116d2092c0df8239065e0cc46c28b78849b02dc5be806116d2040416582cf16e62de4198841100b5092e0af8b8703862dd40038b6b016e2df40308b6902020dac0b2824b059e2de419883b70fd2016a125c1c316ea03e405b8b7d02be2e1c316806116d206fc11c833116f22ddc1ec81d882bf070c5ba82d102be058e0038b6b005e00b4041808516e6058c5bf415f83862dd416887bb02bd08fe1328b4083873ad40dfc06116d206e405b8b7d0a8a001c5b580b5005e00b405f862d170e057c041808516e62dfc16b816389d60a4c0b5849c82bf01845b480b5037202dc5be85450202200a05fce3b10821132003c15f000e2e1c05f8b7100c22da40d88081016e2df405a81010046009c16887bb02c6034c07e8b81099a231469085811705058e0038b8700c22da40d88081016e2df402f80b5099213ac278877516fe)) (q (ReplayFast.packedGroup 6 0x2d0477286291a522dfc3a08b731a6234543a98e2908da2dea058c441003601a45b882b900ca2d0475a8971016e13345c387090c4602c45b9808b05ae034c0338b690232057c03b4119836e06fc5bc40b180d22dc40328b41003625c45c38441016e001c0588b7905ba04640df8b691bc202245b581b504a106fe0dc8662823301a45b88083099a01945a0801b05723ad403bc05d00ed02c60348b7103d6020c26680651682006c15c8eb500ba001c0588d370ede351429e8231066205545b440b1899a01945a0801b00d22dc415c8007036e2da405882310f6a34543a98e270012055429e8dfe816306dc5b4832f11d501a605882db170e006c0df8b810d5613441698b7301060b645bc82b5019201a475a80651682001c08c8b6f03e223f45be81fb1706077c31184510486055c5b481b711b907ee0328b4100ba001c0dd8e75108a00d440a82548233020c02e803b052e079c03887530eb635243e38e930502046417383a90d2e21120dfc0b105a62dcc16d8b8700363ad40328b4111f62e14354891716de34f408c86790f862dfc6a08895081d02c603480b11702349c5bf81fb037e2df20fdc0b1170201a427080d3003a118c5c241bf81622e0403481bf1706138c069801d1dc906fe0588b8100d23b9400d80651682007406984e5170e189415e8d29019b03345bb40b180d2006c16f8065168223ec5c2801d01a602c41268b7d0d3a2e1c11684f109d609145c18b7f065e08fc19e854505d2051400288090eba3142058c06516822e1400d8eb5000e06fc5be864b09da139c22a8b8717062dfc120823b02ae02c411b41bf8c4613240328b4100361acc75a869d170e13c42758b8316fe34bc4038d350f8e2064624887d0ba22db40f083cd111a0bbc5b982951989046615b8c06819b37cc058c1b916d1018601e88a280372dd408c8285003600743138629170e2df41688d7c803701945a080b100ce01a40358b6900c22dc45be801b019a24241988b7916ee096c5b781e5007601c43a987ff1a2a06fc1198b87017a0a42066c0b100ca2d040348b7100c20cbc0668b6f04b62dda00dc065168202c4035806916e2019c03086591812006c19786f706a6096c5b780cd846a00ec0fd401b96ee02c4123806b00d21964604865316fa019c5b480cd000e1ca41ec8b83079613647228c7b03721c9440282ff0caa20e412d83931ad216ec19585d10035091e0328b4100d22dc4033806116d22de40db8c0e81630a141238b8700ca2d0416382651af62dcc0588d311a2a1d4c1358b7d09b61c22135c065168230640384265858e00740328b4101a21324132870916fa217c27684e717022e0c5bf86a7124a1fac0da81bb03d62dac5bc8b7307023b040f28b6e84cb01940584247803a01945a0805b05a22e040698e9d099213bc27584f116fa2dfc5c18d2f010a201c69a8cff1c6200ec5b7824716e23b246988b7916e63b04151838106fa3bea12ac033080210245bd85b516fd094e15e8d3680cb312c49488df170a09945c3801d00ca094c5c080f704aa13840698b6f0b2a237c5c286a9056a3ad446c8b6d0c4e07941198cab1a8a0a5c3e18b7310f60b545bc426591be2e1400e806504a62e0407b825509c2034c75a82df11b22db400382db05ae0b745b88b7316f20f3c4948b6f080e1ee413f832f04b30cc46d9425584a62e0407b88df170a007446c8b6d00ca2df412a8259170e139406982db05ae0b745b88b7316f234c46a287c30f82358212ccb7d04a62e0446f8b850d5224a4237825884ab03dc46f8b85003a0194314862516e22e1c16d8d4c84a7165446f8b85000e09545b4825304ca34945be4265857213343148c49103234d46a28dce84ab0ae475a88df170a23645b681ab08d22df426688d484a723645b680070ba6094668f8b82849f13346c540b796fa2dc405b8b6f04a62e1c4b8869d04a102de15c80631d3a13240038949170e13ac2788b7f170602141fe80b710ce1dcc4228d370c5233fc3a98d35170a111463d832f0586093a05bc007035e06e45b68b6911b202dc5a08145100e202467f875d02ce0b0a129c2df01a224b43df8b40845b2e1c2758b7f09e22e0c1fe808503c6018c74e84c9000e08b40f881f916de2dcc15b829704a63c0c3b98d371cde1acc3de8d351d261114223867b18f6150c29f85450c5e2da41b6834684a708fc472424d96ea1acc75a84ef09ce2e1c5bf824d03e207e45b78eb316e509362738b7f09da2e0c2778b871d6a001c122823f046e390211fc1b90376152a11bc05d010a0af426485571ade3af401a8401192d077e22d854d16f62204233803d16fe2e146fc8b750d66228a0e1c0d500e106fe68a87ff180a005c7484167865e054a0b1c4f305723ad402e862307d2211422784d1170a18e45c3415f8e8202145bf414f9d8a2daa08ccceb170902de00380b58a7a0552058cb4100c3037c5b68eb516ea3a745c08b7707ca34aa02dc0fd1e2d004e5a0801308f602c405d80690047303c5b840138046004c1688dac8047023400e8b7f170a134c2318b7c80272db45a08b7500462dc43948b4100261f8a011cd9508f5004e16d82dd16e236545bc4007805e02dc5be800716d6004c26484d909a608fc5c140138026016c5c18119170e058c0af802300c22da405a8101029e2db40d58802829f004c02d8b8302be) (ReplayFast.packedGroup 6 0x2da400d80d5018a01945a08007166a020c04280810166000c0068b7316fe2dac03881f907023b143a98e890fb21df42c181470aa2033c6e44017801e00245b4801b01aa03140328b41000e005c5b781e500d21d4c3ac8d491a2a1e84118832f16ee00945ba8d6316e6019c1e683db16da06ac0e48d1d02ea02040a7406780ca2d0400b8b6f03ca006c06a80c5001e01a43a98d1504620cbc6a4802516ea358c5b9823300122da40338e8b045e06c45b54069802e2dbc0328b41007601a200bc01b01aa00945ba8017079a1d5c03b4017804a2dd4007800916d2006c0328b4100ce005c0dc81ab17062db475b80770ea61d7468a881d01622df44b88dc68163006c0048b6903562db475b81b9170606c45b5800f018e030c06080651682001c59a8e2f01622dec2ad848a81630164200803303c607dc11985590c46370a03bc01b01aa01943214017802e006a033c00916d2006c06a80651682020c04080b316e62dac7278d06804b003c0048b69003603540328b4101f22db40d58d0716ee0cbc1ec80230106020455c402380122da400d80f916da06ac00bc0d500ca01dc5a0400f80122da400d80d500ca2d045bc81b70046384c00d80d500ca2d0402e800916d22de40db800f1a6e35144228753002e2dc4198838a802f00940048b6916f206dc0328b4100ba006c06a800f108a1d4c00b8b7b00ce00d401d8b6f00d707c400d80c5018603040328b41000e09143118033203210045bf8d2916f9019e0048b6916f206dc0328b4100ba006c06a800f108a1d4c035401780ca2d0401e806a801f2de40048b690006003c00b8b6f00d61d4c68a80e1122e2dc200bc2df00122da45bc81b7003603540328b41040a019c5b68eb701622dc4198801704e211c45bd40b180362de4012806716da3adc0328b4101062dcc008800301aa318c3118b7704ae2e1435980710ea61ffc4058f4d0d3e2e1a033c065168202045b5800300122da40db801b01aa001c1e78e111ae605d43a9816d0fca0dac1d9402596f200940338b7080e7179c125406b80ca2d04034c1c30035019e033800d00060cbc0048b69036e006c06a806516823b740384067865e00245b481b7003603540328b4100ba211469b87530f3a1e04034806712662dea034c00916d206dc00d80d500ca2d0402e800717023adc07e8b6d16ea345c1e78d1916d635740e4406780122da40db80651682006c06a80c30182001c59a8b77066e0cfc0338b6f007635ba033c1f11a1100960048b6916f206dc00d80d500ca303c5a04017807a24cc6b78753001e34541184009804a019c5b8806900120b141e28b788013019c5b880171a2a00941978d9d16e6006c0048069037e1be403580f916da03540328b4100ba37d41188b6f001e096c4228f0903520d12035c01b001203f45c081bf099a133c6d08b7c80d3019c5b880171a2a00941978d9d16e620d400d800901f22db407e8b81037e14f406a806516823b045b781e51bea3bdc0fe80b9058e2de45c387291706174c2dd4025800e054a00bc009050a1d4c00d800901f22db407e8b81037e14f42a9854f16fa2e0c26681af004a0b145bb8d4b16f100260df815f16ea019c5b882b9037e14f400487530ffe345403480b70466005c2244069837e14f400487530ffe2dd40338b71057234540038b81099a111400b816704610026003815316ea019c5b881bf0a7a0cbc47382b900ca2d0400d84d9004a06bc5b68eb718a20e2c0048dff0f69009600d80d500ca2d0402e80bf016e00945c04067800e2f640a940258ede000c628401b804a2df408c801b09da03345c1401b804a2df40328b41003601a45b8811900ce2da40db8b7900e606c45b5808900d606e45c18c93170e1a6c5c280b117021aac7518b7305723ad40b1875b0f8e301c5bb826116dd06fe003815482c701945a0801b1d6a35d20afc55316f904660588b8100e600945be806b003601a45b882b900ca2d0475a800702be2dcc08c8b7b007a24cc6b78753010a003c68a8b7f0462139c1978ea304b22de208cc15f16e6022c039802516fa01ac00d806916e20ae40328b411d6a017408c8d37010a2dfc27380d305ae2e1c0b1862307d1058e0128b7d00d22dc422e89470c4e2e120afc073003601a45b882b900ca2d0475a805d010634dc08cc065168202c45c08d4112662dec012845b16f902d60d58b6c816300947234073804a2df40398b83099e367a039c02516fa116c2a68b7b1b3e01945a0803d017600945be801b00d22dc42658c5116fe1d4c0b1888080cf00945be80071a490096003806701760092033c0b1170201945a0801b1d6a01a45b882b9016e1c22012c025016a0094033811909a601cc5bf411981622e0400d806916e20ae475a80bf016f18a4772407381622e0469380b11702006c0348b71057201945a08eb511a62e1c77282d70c522dcc69887b51a2a20243a984490012389a012c0b11702006c0348b71057201945a08eb516d22ddc0398623016e2e1c772801d0e1234a426c8b7f1706004c2f4811902be2de40128c9282bf0cc446b87b11a2a326c3a987df000a389a08cc0b1170217a429e8c8f049615fc37581a51b6d02de0328b41003601a45b882b91d6a234a039c01b00d22dc415c806516823ad402e80b7170e18b426d894700e502de0588b81003601a45b882b900ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa541d3859518d63aec3a8886f10da21dc0818e1b0fba20bc3ea87f30efe1e14632889106660f4469d8d010f8e020c0bb8793057e07ac0728e85050612142bb867f0a2a301c6aa81268b2b14f41d3830918d63aec3a8886f10ee06bc0818e1b0fba1fcc3c08c6511220f443cf8083056e05dc3c980e51d0a16c40e545838cfe286a2c0c67f0d0629a22bfc67f04b115ae0178021027d156e1028cba8ab32ac43408ab482a31b3436581510235138633f8abe885f057409084e081430284217806a85cf039417387c5039d155e1e987ed0fde1f344388e588a9733a45df45438cee096229fc5ad1dbd13be4e3896f0242264a237c3a71121115e1c983a108ae11ba253cadb0cfe2b7218bc6cd062e3f7a227c6870cfe113a22bc6f90a461c5c38a87130b922e6c77f872f08ae0f242c684eb1c2a129c736446f87260e6438985c908dd1386666825089872a944fe812114bd129e32086a4893b2a643408a9c891711ac23dc9e30d0227aa237c6f103c511ae34384658cfe2782162c68713790b0616282c118510b0e16189d888c73e9c58144578a463bfc3358f7e88ab285453c8aff1f1e2caa229ce151cf9113e509825916523e3c57e444d82b639a2224c6c90d861b3c76544418b9a3ae221cc11302ad109658c8b1a861706a418541e9835207a2208c4911095103e1cd8ba0880f020c47b43d789a20f5a1a2c02d068910061cd8f5087d3164c7e243e589a62d521ecc4a117a1053e2d0814e876f13346e8403b873a00ea1dac5a508490ece2cb8bb087630d7448343a98dea114a19ec5a1067908b639b822c8717166472b4379830e059a193c671064d0dbe078894286db0f1c38d4353873e40221a5c3951f990d1e18b900c868b007c63e434187863fb219fc38f199d0cf639e87e08677231c13a433781da38da198c0ed1dad0c7602a8cda861703645f242ff836222fa177c29911850ba606d8d4e85a70b5c72442c98b42141c21684be85873dd44d842b9838a38e2151c43720521864365860306b610e47bc42978d9e1b1c7b5858719650a461ae81fb8e7207ea145c1f3119d038633980e0850b08f412086a484ff16846dc425994fa09fc12c42818ce63cf213fca7d0d1629dc511826b8436099e33981fc84cb090479d425b8daa31ca12cc68914cd095e1e48b0684ab0274246425387320bdc7c04251824205fa126c1130639091e16c824484871c1c38c41fb83f61cba11fc3bd03f63daa11dc30910c508de26684fc846b010c20c88890125009601286508467133442e42318356072a117c673190108b637785c70d421caa0fec42d0c4107ee39c83ef07da1bb439641f9818a07620f8c4c70b36127426041e58dde1cba0f1cd8d0e5d077e26a8eae839331442668b4a8347068c02781a08387015402881a4838318643008f76837f396c112861e82cf042c0b74163809e029a0afc4eb161d053e35f8bd6829b010c06c81791d5205820a3c38115c104664798db8817304bc05c40e1a08a3eb472d8ba5051503361d081a081870e7473840bf873a085c18540bd855a0acc38b83931ec6130a059c0b5016502e6111800c816f0f046f540b58cfe2742059c4a7162d02c60178021026d01de04684e901a501ae2838c8880d31cf41cd8e6680cf0e7c7264065955a2aaa01dc223026a0caa01ac0f10149009636686c5069d008e10d862a8037133c0dd8844802f0b74069401381ca094a007c39b07e100260738dec800f014c80c4005800a005c5b8800716f20aec7094007802e2dc46fc8007065e005c5b880651682004c00280bd003603545ba80ff057a0adc0078b8716e62df47728c631b06188c5bf882b12a1001e00b8b7100122da40328b410026001400d80d5000e00945ba82b705762dcc5bc81f91aea008c3a98d6b16d5009600b8b71000a00245b4801b004a2dcc0a68f22804b00945bc801716e200245b480651682004c00d80d5000e07e40118b6b1e8634e2012c01b01fa2e0400b8b7100122da40328b41000a02f405c80d51e8601c43a98f551879008e1c08ec51d121f642ce8550802f2ddc00282c516f20b1c5c3801b018634cc5c082b916ea01945a0801316da035400b8b6f1ae61d7440e8267170a1ca47778b82802f001415c825b16e9004e002801b01f22dd415d8b79056e2dcc15e8b8705722dc405e800916d2003c5be80130ea6340c6d54013803603e45ba800505722dc465b8d78801f001415d8b79056e2dcc15e8b8705722dc45db8c70800b006c0618005001e2df40098eb7109a133c0e0401380ca004c00d80ff000a003c7234013800a02ec0048b69003603540628065168203f43f38b81170e133c0098b8316e21ca46078b788027003c5be80651682133c2688b83170e192c0ef400f80122da400d8065099a136c26c8b811d6e2e1c0098b82801b0c342d9400580122da400280b5000a00245b481b91706003c00b8b71001a008c0128341006a2df400d8eb700ca2d044898dc6806b006c75b800916d206e45c181b116d601945a08b3503be38bc32240258036001403b87531a9200245b481b116d6003c00b8b71001a008c5ba80d5018a01945a08007006a2dcc0128d78806b3b140e88e8a804b079c6b14005801e005c5b8800d00462dd40048b69003603540328b4100ba346c01a8005007a00ec6908b7b16de0cbc035400d8012) (q (ReplayFast.packedGroup 6 0x1642324ce5502d519164528bc08c87382c2c842918de60a4216ac293119e0b54396429191760f04148464180a635c231fc0a3056118f668982ae8c770474006463586360c3409b46338a8a19b20b5c5c31d3104667b586bf071e3e240b581188aab0e040b8442f8a8a10ba199c55502a9072601e81c8858f0b1c199462f87f21062112c225056516ce2798cbe865716cc19540678266019c367835a8c5b326c61345dd8dae39fa2edc5130d791766099835a8b7b166473945bb899a11122d9c6cf0a750e9e1d3901f18c916c61d08e768b5702b403845958d0e106a2c1c1af039515f63688383115d08fe1c783bd1f9608fa224c2d5089115ee21b85a51c3915e625288548aef37ec70c45639e5e0aaa2acc08901a5155e7b283ca80231f4c0088d2c8a97161427490128a87134415e86ab0d3d0e161c9838489f313e42e7453f8e6e411a298c6d10a2b14a4293803289f31cdc39644c590a62862261c403085a125a255c4d10d5613fa237c4bd1c6d115e2758496885f0edc7198e0c86ef022c78843758102351a1b9c37f0cd50cce06b88d286132f3437e43078dae375a174c3bd071e0e1215fcc5d09ea30e2141c96d0242264213dcc9d05fd094601c80df00e1083604182b71a6d06166e8803d1689060e39c83bd001d0606367851f0a420834033417f8bea1af20aec4eb1619036e37985c315dd02ce1e490468017159c1d0800b0166287400585670742160c059c5650016159c4ee80b30016159c22b8b1f163902ce059815d0ace002c1c980db15461a0c55a40db8ace002c1c9826b0ab102ce06d817f024202cc0e2800b08ae159c1c982510f2e1f3c4118bbf20862aa20bfc5610016159c4e340b388ae0e6400580b30ace2b12059c00b073205fc56b8399001602cc0bfc17f0732158c270839902fe158c560417f87320e4c1d080db134a25742a541279dd62efa06dc5670aca115c1ce83a100160e4c1cc871701b629fc53089f914e205745328a75038a049c41f85d909e613e4535856114da14540c08687011e397c53d412794c227e4538815d105e335c2b08a6c81b70e741cc85650b5a1c4c005845714e229d4378872f074a0e844fc8a65038a3a7c1ce839314c20e844fc815d0fba20bc1b983750d76150c2be40d98d0e29ea059c67f15a9002e2b08283024e002c06c8ca70fa21e640598457074205fc2d580da82ff049c14183a117aa0cca06dc71317aa329c3e687ed0fa2210c50281c519aa3a1c1d286f10e5e16b42ec86b115e9036622b839907420a0c00581270e2615845ea8ca70f961f6c6688305157627fc06c815d0df20dda06ccca70fa220941828bbf04f62a02059c28300160c14093856508ae0e841cc829501b602cc5618a01123a15840ae8abd0a2a05fc5418ca7085e1f2c3e88cd10fb61e644128e3d0af20dcc0c1853109aa06ec1d780d91c4505fe1cc85650016247c49e8283024e0c2456486dd060a0e64673865f159502ce141800b060a049c22b817f030a057405941858506049c0058ca70fa2209406d856508ae0e845078561140e14542988413050105fe14181270016329c3e587db19a20c142b283a10e260dcc23783a5030a05fc4fd85610df21cbc50385ad19ad0616141812700160c1422b80b38166227a0bfc283024e002c65387cb0fb60c141b983a50fa21e6466880db0e26060c047817f095614fc2bd417f8506049c0058ca70f961f6c1828373074a33442b284570e2615840bf8ad90a2a1bc47c8417f8e2e10b40e084c50cb2120435b8ce681b70a0c0058305024e159422b83a107321c4c06d8ac714222c540ae8ca70f9633443ed837308de0e9454a86f90e5e16b42bc85150ac22bda06dc6810d0e1594592400b872615940328393073226941c983a112b60a0c09381c500160f546b387ed0d721f5a005c1c50aae0e9438980db00163d5c19186db057e1f42005c6af038a155c15d860d060e1c0435c83210fa21e64421817f030a390c66c85dd0366133c25882e900161ea2183c86f10ea1e543e68843030a0c1c2ee84b10f51036e0e2855705760e4c14a870319ca21bc43a8795108605fc0c28cd90bba06cc02080db099e1ac425889191a1d0afe3978843057d0a0e141856508ae0e741cc812707261c4c4c18987131226140ae81c51e661e6c3cc88470fe20f4c1d286f10e5e0afe2d68cd885070e741d089f7073a15fa0e4c3f90391049e1ce83a10aca0a0c2b08989024e1be41cc898512ae071415f83a1073a130c4c680231e3a262a261c39d0cbe2642093c39d0506049c2618a570d0e296a261c283024e0e741d089f5073215945298a55038a1bc415f802314b2197c52d4377a0b60ddc1d284c31d2e15ea261c677157d0a0e14185610242130c5a689c089870a0c0908561074209ac7fb8d58890b28cc5814333941619fc50443098cce0c22141c3a10ac2258414183050742121428a833312d21b74380886f1042218c76985f50bee104c7df8966890b115c1d0896286670e8401188ac86131c548118b8d0bfe4002104c73f0f4a082215fc70310ea210c389867d0bb6175a141c561073a0e4c1d084c3073a0e4c1d0867f033d07ae2fa861e824f0e4c1d0812712b60e641c98127134a0cbc2b28713134e31ac43a88430de233642d681e2824f07ac1cc81270cfe26c20f5c3991366049e18486e10a7a) (ReplayFast.packedGroup 6 0xbe40f78c668ea310cc305865903fa3d841b780790f86319c231c4630ea21a144f947519dfa1a1409081ef1459182e1b788ec886729241b7c60b08660a041b78f3688672ba430584330d5f1b5c2d28ca2873f19fc1cf442180f21082306c4e309ca155a305c60d0ad21d44135860d0ea2182c27982b98cc21abc33f8b21159e0ae4509460b89e601e42b087b90856169453b8ad100f21c0443788750f9a210c28887a50d02182c6718a9c8f4b2c8c6ad8a148ea31d44306c7a50c191f4e6f5894b06a91f2e36f86e115191ee636f86e115251e9613584328ea32ba421882808c1b2ba42368280889f11e413a443380f21bec53b844f08aa108630686811aaa2a72108c5a7026608442198421042e1a5a390c42b098d1bde4828c6305551b761c9802f003e1ae414380d28c77116c2ae439f95fa3e3c50943538dba18ea196c01d0cb2087c1a9412f873e37f4196812f0d391bb602a80328c9f0d4c30d86cd1fc518ee36f86e1151d180e21b87a4842b0854327453b8b860dcc577452d8bfe40b2237c73315d109fe36a827e87531f642e181e286a31c0443788210f9a17fc30c8cbb0826081429643178276001217cca9d0d0a28b2110c63b19c101e603c848b08620a0424580790cb208842bd88ec8443122c03c8569003a0be41078221062e1bdc23783c508621f4c1a886eb02560e8c36683a907921bcc36a85370e321c8408788ed0cb21d443d581c088df0074245807905f2083c11083170c9e15a41d484310de60d4436686eb2066042429d85bd0e220cac7e1872e86a3122c03c84311f6d0c5e2ff8ff10dd90be624580790862180a03cc7d70de6122c00e87e100f2086c110820f05f20f2418b88ed0e6e1bcc36a801d06a20b240708d91005e0ce664a872a862f170c0b585970a2a38fc2c642f98de60ea43f0873715de122c3eb832b047a01e4110820f0436178c17c825f11da1b5432c8351085a1ee217cc6f3121e0c5a03cc7e10916196419c835d00f20f241e287df04020a0400e87370792141432c82f880f3122c32c81fd0fc21cdc3eb86f30e5a0cac16b82d1018a08f413880790fbe0aac76a82ac867300743f087370cb21f5c24587cb079214141e283c10fbe0a0410082f988e60ce417c80d30b8e11bc2f681d90fc70e84729446f8be62f0c38b846f05611f7e24586590f9d1f2e39b86f315de1cb419585c7050a1f7a3a8c6d5085a1f2a1a8c01d0cb21b343a843178de6007432c831706a11d4621383148def1bcc00e873907820cac3a8835d018a076c37b47e1875207b23efc2d104dd1f6e2e380d28f97007432c87ca8faf122c3eac0231fb9129e17981d707320fc2242c4a70d1212123e0c58104b11ece3e087b2867309dc19c82708d6b1eec35a8b2c86af1bcc1ab823d06551f4e10f86028f4b169c32c857b0c4204ac3d247d1850223b23e7c1fd11d91f2e28087b88f8b168c39e8cc88f7f14542c647b988fe220420588b10982031c05243a989161ee410d87bf09160ea43e1c65f0f8319fc3458a4a8f7f122c3dc821b0f7b27ac342897e8f73122c1d4865903fa1ee432f87bb8cfe1a2457547b989161964315c1fd0a4b26f434189ea87531b5432c85ff04820ea4292862a8f6b088410780328c57007432c862b1f5a088401946038cb21882096c6010c0604b23d9cb2d0d0a29323d8c76f0be51e9632c90290daa007430c86cb0d8a1e923d6c8b50d0a263a213c4270c3119f631084270cf91d2e289874a8f53165c38c47a7803e02a20d1c1a3015222e2376c6d70c9e1bb209ac413197104b609a812c8f4b0c7429d44f1977613c478346f787822eec78383eb0dee1e6e27882d101a504b609680328f33075c37bc35d05fa0faa012c6f7059e0b4401247978cfe2bf22e0c5c10b1a0ecc78684931f0d1e4e44383568f031e0459147918d461a84069478f825600ca3c2c3b906ba3e523c1c6ad0d5e38e23c0c67f16411dfe17b8a48868f0d1c7fd4775821604e20c0c59303010d3639e81d5001d0cae468872c84470ccc1a64211873a14ec19585210a3e088c1088032881b1034398477398a62ecc62d8c59181610bc627476f818e07623b6c5cd01a51dae15b8c288eaf23bc35b475187360a423a3c7d911711d161e186928a7f0f2429f4733916e3e6c2d8463f874218fa38ece171f8d1c6e1de87391ed63f243964709852e3cb42c646bd85fa1af218dcc6d02de0c6c7e0470783ae034a08cc5c302311be66c884c086ef22ec1bb455991761562298c8bb0a61145645d8514847f22ec11f431d91760c720c0c8bb03010c5e45d831683f722ec0fd42a391760a8a0dfc8bb037d01de45d80768deb22ec50640079176001a28cc8bb0a31016e45d805a802f22ec00b46ed91764042375c8bb1cb51af645d8da88d7722ec46546b991762bea179c8bb05e51ade45d90388d6322ec81f46a991761bb2070c8bb01c1151e45d8546869722ec1a5435391760d4a34fc8bb20310ca645d83288d3b22ec803469b91764012285c8bb0a151a5e45d9002862b22ec18a46939176280a280c8bb0a010c6645d83188cfb22ec730467b91762e9233cc8bb1af519de45d8ec28ce322ec751466d91763c6a331c8bb10c1195645d8e508ca722ec71646519176324a069c8bb01a5141645d8504806722ec019464f917631a2326c3c51bd5192e2e186051fea))) (q (q (ReplayFast.packedGroup 6 0x122a096c561013f027c0968221152231bc4378821045e187409a8a8a845f118c110c23b045e0884122c1fd11d908ee09689cb013e04b4117839105720d4c37e8221138621bc4108135826a0a02110ca49025a2c2c04f812d045e0e4410b82b906a61bf4122886f1042144c4f389e10bee08ec11089a8848b3cd457e422f825a26840968259048a0ae437086fd10de1f3418f8205045e19cc3e74245825a268415c822f00460d4c37e886f0f9a04b412c86fb06d2027c41681ef1ab108be0968b27025a268415c812d0e0621dc3f9886f0f9a096404f830313623d6c4168205023a11bc6ac413383f2198a096c133025a08bc0fe8462845f19fc2cf41fd8ce6087c0fe4133825a266c0968133045e26043a78958845f1bec1b4809f057208bc36a867303de15c42d18159181623b47b081fd059210b4213903700d6220430c87b518a61b2c3668545098e179462d422f825a118a0f7c6730046086c1d0828120463f8437b82cd048904b609686830d021a140dfc9b7139209ac4bc4181843e19cc5c9864e825b31ac4378821013e0604096848b0ce604d464041818266144c0c0866f0cfe1b844c88ce30bf20d444f14181857219fc4f4899106063542099c09f025b19fc4e2409f813e268409684310502027c62b412d88c6027e096809f0ce610c4033828102660a6c50f409f825a10cc15c8569013e0604518835307420fa40f781bf08562ada0dfc5a70dfa1a0453181bf159906064d8809f825a10cc1a982b90dfa027c1d381810b260e742fd85a7045d06061ce8180874f027c2b4812d0b4e10cc1a986fb074212741f481ef06d20e9c1d582b90dfa1a0443689df0bf629dc372847108b6302c2a08c528757169c15c86fd0d0229dc4ef81bf8bf606fa1d3c3a708561a0456f43a785721bf42d385110bf608be0df8a76813f15a4096843306a60ae437e88770fe621bc3ee87cd045e027c1ce818104b2293c18f83a7148d06060c085d8873b10ac51a422f8ad204b4219835305721bf443b87f310de1f341d083e903de0964108c31f105a081408e846e83df0e84108412d857207bc2188281025a08bc3428974845f1bec339856903ba10c4117862106d208146118d55040f3e644ab412d857207bc33986fb0ad2077421882810586308c096836883df292410381ef0cfe278a103c68103df26c41ce825903de272c08e843306a60ae437e89e11aaa081c31585f70df60da443b87f310da15a40ee82c318460f4c372847108ce11dc23e83ad0756145c2de8c1f18422d4c49c84431bc50e764d88433042e0d4c15c86fd10ee1fcc4378795073a0b0c7b9896b0cbe04741e983a50bb9197e00689a88bbb26a44ec8f591e010e761ce85dc8c5710cc2c989e68c3b28ac3458a9c8bab169c30f904b1e9e1804098878e8b271a044ef455b92fa1a2c4f54067843e019a288c681161106fe43787cd10da1444372412d843e23bc4768e6b025a2ed201dc39d175606fc30f86cd00750cb65a1832c862319cc188453b804e1b72012c2cd004912ae07484aa85df035c17742a381ce0a8a119c0df0465019e30e80668a3f1b2429d40678b26019a220c6f108810d160178344884f1804213444986fa112221cc34308710ed628f83b48a8f01743a1452d9792151a072c0e51aad00260d78008854706bc47c429b85360a8a0dfcb93037d0ca67e586b8825f0ca409743a7874e2aba24ec5d50e3910ce2198cdf08c71274343846288670e4429682b90e0621dc3f9862b0ab607bc6aa8ae9149210cc08e82050e663caa296ca7704b21604334852c8ab719a42ad8d548c570e4431586fb06d204ec15c866f17ea263c3ea86fb06d204ec7928bf48c570e4437d8369057219bc2b481dd1846337c161868112ce3dec4d7461d8b261a6a1c8c3910046122a158c2b305620bc4149453b8d9e14ec302460b8a9a1caa1c8c391149116fe6ec85cd0d6d15ee1de832a88cb07542d18e21021622e2231c67f152d0ae623182b90cc21192231c2b90cbe19642318f611976086c47644638d6a09ac3d9443394922ba405186e10e0235547d88877040a04743f98f4b0e662b42114c2f711d9085610b8a48826707bc6aa811d040a0d6c365861c80cf04cc033835b0452085215cc2b909150cb62e1822d0e6e3d9c35186f485730ae403c8659065a10cc0fe8205134635544c8443388c610ca263c5a30e3206440cc81590235118e15c832d803a19641888fe306590c46366830f062219ec7f2443380f21f044d186591aaa081431542b98572122c32c821f0c550e7e39c8307860e2ba21b7c7011ace21bc16f87951f3a0aca15cc2b904b219fc1b742b9857215a41cf42f995ca1a0c58d42b988660dbc32f82f9098e0ae423187ba898f0ae466f8432857310cc1b786d715d2169452486ad19460ae2219c36f073e15fa20ec739077a07921cfc36f0cbe0e7c33f8432873f10741b786611ec20e7a20ec36f0cbe10743dd443396023e3c50b441d95d2008c476436f85f210741b7843308c710c432c85610b4a3d8466184c7110211fc13587aa886710741b7842188621f421b7c41d0cb20dbc2108c6703f910863e0836f883a10847b0826b06dd108603c85bf03de121409084c4883b29dc21089e286df01e43d9865f08c5006600c87fd08390be6219860b0cb207f47b0836f00f21d442bd811d0f86) (ReplayFast.packedGroup 6 0xf04278879903f6034a13cc6f307a909962d090350766034a122cd7f1ae90866006803b817e0ae401d420b8b9640f201dc4c504ca16a401d86d71946293a0d2c077048905962e586a117b500ee2628265089a293c1cd85a91fae028c17b8f4b1752081410c820b04f21c0c437868104b2195c08e81a502b6131c0b283ff0a0200ea263c7dd0d02096472589a8889b131413285a9149e028c0ea839b1d5a3d2a0d1c44d0345131600680bf0d02099452786af04b2182434384a79e623e3c581449d93e2110c51d44858d0e1a3c51242b1805e05ba005c00b0745058e0b182b0858b0484191861119b9099634682c48447008c57441fb87821bcc132835d047a07ec111426586ba09041328fff02a90bd617e82f5128a034a229c73d128a1c1c1f844418182129a21ac0bf1b69108e0738d80829b06a40a6442184223e1a202c6f10b9a3d920d3c921034d0fa64a98fd6868b3e4c7b2432787ce168c2e080d2862b0b741f84229811202342c84151872a3eca014c69f0f7d008e2108229064e23b41d0802308620fa42ea402391da0a040a88421086a008c37982b911da0e8438186730c361b2c2118029062a408c1a2848482a323b4140832711da108437d8023172a0ae420980e102ca19cc30d8441023a05442b843458daa0d142ce903508090c9e1938452805300a404382b0870f0c4c3c9838688a723b4140842111da0e8415c870310de20842d180bf082610d47eb86730c361bac1a28452890b21bc410841308a711942294163809e058a210c421017e0ae413bc4850f82110c16184c481731b2c05c835a8453008c114827688cb19fc34489ba84ef19cc1ae8c4504ed11363ec87a70401068e0ea85a30736068a1c8cfff1fa5094e2e48bba840307542d184650e8d07ee1ae86c50d9a0f041c8832a83070f0437981fa8047008c24e800d11da113412983410ce60802011c02311da003436a8ca305ee3d2c0cb8182893b23b4011800d0daa167465140cb8742032a226c023089a0032237c0bf143d114e2428ed305f1113636a87c4888704845e38f210df90d7e2e48a8485cf28f444589f2804700344768f4b04a6008c17b8e1918c619cc138429385760f3c173416386be058c062829288831c0c43788210a66121221ec45306a110ce62b861c885f1ef433f855a884f18c4702847e880b1bac29843d58bc6142c1e48aee87a71394271873087a32e3c3b941c3838628e216aced905a90eb639c83c3208d0eae37885230b922e6c39782dd0d4a1104275890a87532efc77e40bf988602fa1d3c50b192107f62918f7e817f07f405f8f1e842b380439841fd83fa08521cecf270d490c9e2188ad2848b13ac395421595d202fc1938af0817f085412280bf001909161228a48872f3ddc0278035014a12fc0638f6887231bcc1e4823d069d036e06d85c303de165c1e48e3f0c850dbe0068f1e86c73f544f64361953e19fc5504031801a2bc2010c02100620234298849886bf2e7c15543598cb627ba188c67506bd087e239847104e90856188821f04290c461b08363072e326418883590ac609ba1acc47d06b10c461b18b8b17220c44524435986c62e2c1ac8b9106220e5c1b0827704da19bc631892a86c30d8c5c58b9106221dfa1a8c4670ab90c7e14d83ea85e3378c6b780d7175d0b3616686270c523152166cc310c4a30ea161c68912bd0a7e14c842e853703140ed4289853e3d1a141c039006e001211dc0df039d08962cb864a84430b44352421798aa30ec3148c5c840f1bcc2cb82070b8605ac32184eb092e192c108c02f02d9081e1e280da83df1bcc0b54181885616f209aca2f0d162aca098c737075104b666c844d1e6504ae2e18f6682531a244dc40c392ba26b205cc13102561baa04fc6c715dd00ee5d6869f16bd003600689a1001a19fc4d1400d813e0ae4370803b0dfa21bc43b87cd0fe6030c05c800d025209641c8812d06aa1f4c2e2873709ca1dbc2f985a111d904b615c86e10dfa21dc3f982c313d60b944be412992fa20b44f582e51ab2157c161400d8172030c01d82b90dc21bf443b87f310de1f7404f800b02520e4410b812d026a060448a89a905721b8437e88770fe6003400587d31bd609fc06383a502c60f4416f8224830306043b787d283030d543e985c50e6e13942f985a115d104d616189eb1ee606044d482b90dc21bf443b87f3001a0f541e982df074a04d411241819ee63d2415c86e10dfa21dc3f9800d07aa0f4c16f83a5056604d6780804f0ee904a604f80b900760ae437086fd10de1f3412c882d0ac2356205cc03b0ab604d40c08135013e030c01d821700160ae437086fd10ee1fcc43787dd15d224544d482170b620bc41b0863f0b52028c36c830d017204a414480330de210142808bac826b1bec1b481ef05721b8401d86fd10de1f34061825910ee1fcc10840c3936200ee110848b026a0ae437086fd10de208401d867f0ce63ce464086cd0826030c08e8533138900ee245813506c2027c005821f007610f421485390d2d04d611082b90dc21bf443787cd026a081c33f822f105a2642117c2831389081e15c848b026a08bc04f821b0cfe157c00586e10dfa21bc3e68683047627dc103858106de047428d423b905a047428d89bc845f19fc4d94135891604d40c08220826b04d4110c67f0f7904d637d836903de)) (q (ReplayFast.packedGroup 6 0x30bc1a4890303ee1462001c1fd1862018c61b8091186a03bc0768c2b1836000c619808502ae30ec15e86ab0845055e61980eb16ba024461a8c370386055c61741c3899e00f47f94157986603b460d81af01de30ac0758b5d012230d406380c502ae30a415b82690e91055e0298c3301de03ac5ae8091186a055c24a82a50c2e070a24acb5d195e30920abc091186a031c06287530ffe09a4697400381de30ac0488c35099e035400187530eba1ffc40e815709f612ac1fb849f08ae30ea001c0ed183606bc0778c2b00c6024461a84cf01aa031c59c800309f63124255849f187230ec0108c29041a125469a8156804324d422b87410c6e008224ac0c707f2117e5228c2e82af024461a80ef185612ac61d84cf01aa13ec24f893501da306c0d780eb16ba031c59c844510b214f42a2862318061d046148407107216e42b99013092a1b4401786f302ad000e0768c1b01d62d740488c3501aa117c00144dd8a7a221a22fc0ef1856031c59c82bb057a30b461d845f092e24d4392802088bf03ac5ae80910c7230d20fec091186a30dc26784dd08be30cc2048627173a03ac0778b5d18560af40fe8c3b1032115c6a08639896e18e2313cc3709ba117c6198091186a133c31387630ed2350440e81fd185603d41774627986e137422f8c33081203043138b5d01ea03cc6158c1b057a0adc61d8c2908ae127c6568d8f1c3e166c6128bdd021e07cc376464f9a86377a325c8190c5335046ef4627812230d426780d51bbe1d7440e86268aab05e460a445f812230d426786291032205c6a0880d0ec2117c61580ef01ea0bbc5ce445f812230d415d82b7185a30a43258b9d0aaa30bc6ef845f16b915567798dcb0ae615d40ba85551829192e6148091186a03ac5ae8caf184a0a9465a4639926630ba314c091186a035427d84a509422e7461780ef0c9630aa26ec091186a30dc26784dd173a03ac07780ed16ba30ac3148c4903fa30e4619845d0b0230ba314cb5d1836024461a80d5000507f60488c3501aa13ec24f81fc8007017440c88151a820024001807083fb320c0488c35167212ac6248c3b187218e449a81fd110113760488c35186e133c06a807f09ba300c02f81b9108a18a226ec091186a30dc26780d5018e031406084dd183603cc6828b5d185600dc0388c010eba12bc40e8c2f0c97312422e8c388c572d7401b8091186a133c49844dd80fe024461a8c37099e18ac26e80088c7f0a5414e8299184a3924614462b812230d406a8629902a189e27d8625895e116c61744dd80ba01ec5ae44db80be300a0a4cbdd023e30ca07bc091186a031c24f84a5148a30ca078cd8f04c63092048c0f101ee2e745ae80911bbd047e0ba8179182a042c74d4091823e30ec07d8c1b01e22e74259809117ba11840a440918eaa1d8404844b3835e06b461b84598e5230b20a4cc310eb21e843a9877d023e30ec07b8b5d00ba03ec60d80f1173a03f461580d508b2134c28d8c33096614f42a78c0305fe052460a81011d361ca40ba84d79b4a30b2259c5e30e52092c6168c15079e37ba22cc7530ffe01fc0728c2d08b214f43948c3709b238946014459888a37440a283f7185e30cc2598456823f03dc5ae80f1173a00dc06a807108c230c426d8459186e03f461582bd01ee2d7402e80f1173a01fc07d8c1b01aa1d4c08f88450352305222cc459185e03f461580f716ba01740788b9d01f6306c26e81af15da350471442ef9bbe2d7208fc7550ec21d4c22c8c2f01fa30ac15e80f716ba01740788b9d006e01fc07d8c1b01aa135c0728845185a06ac60181110c3a12a46198589023e05cc0ba82ef070230a230ec09501260a640ba8ec51851135e26d84d71862249c619445988b230c426d80fd18560af407b8b5d01e22e7401b807f01aa35bc07d8c1b035e06a40d58c37182a330460145b18a9e300a145c21b004507e62d8828b1751002e389800b0b923e8a08dc76f03f215646f0811a89f319c41bb84f88c3708bc33f898e8c233db430884b3050118462168ffc8a0314045af45f9965e19fc59845f781be342a10cc98b043213ba132c5c30b421cdc36087150d7e163c0b5872f05ba0994285809d1e522bcc07c82ae8a9316242a445f38a7240822eec0831bb917663538e910c4a2f3c403803b109e19922eac6a709f914fe3788f64858b0e6c36a873918ed089e41087cd0589084e116853f01a500ce113821300650a0e14180708b831b44126c1f5049916a6031808509a634da115c65b0835070e0f980bf0455056e0ad81c28b3f12bc643824e8b2703141e545818996128443f456381d233d46c48295093e23821bfc37f1d4113663be87ff0a8a136438f85ee8abf00f4038893301be30722aec2a90385156e5208f868a8301740318b608a6706dc6b7453184ce008a1d9c6f307820e42070c18306ba0382188c023086e188211ecbb50045060e0c1835d0765060e188857109e21af41ae86f307822eec1c8823d0762060c38b84f107d6194c331872114690d1e36383468a3730c426c8c36873b0e7457345118da61cd463c4051814a007c028867c898f09e457944c5944e1a2c53f40e18de63c1c1e084f101c20a147ff444d80a23ea20d0c1731c4a06821ffc3931f710ed605883b487ab13c42e78bba868f1b2c3678346806b014401a43b383061c540fdc73d016e) (ReplayFast.packedGroup 6 0x306c0fa8c03035601b402e8003012230d406a845b186213340fe80ef185635dc6a0820d185207fc0728085010230cc60a8117000d0396001806d00b2306c22d8c3103fa03bc615805d03ea300c0d58091186a133406a8d771a82083461480e5089230b2072c06d00b2306c22d8c3103fa03bc6158091186a133402e80e50ea6077a0fac00301e2044c0aa405983ee30bc06080c7018a19dc6158663173a03cc5ae8091186a016424f84a50ef630ca02ccddf0eaa1d8401b80030d921b3c06a80c501822ce444b8d8f01260a5414c81c9184a05d46148c1503ea016421a828d02f60c64214830d0ad62f720fbc0c1018e031433b8c2b0cc62e740798b5d00061b243678091186a035459c84af03ee30546f4889702f60a5414e8bdd184a043402a831d086a0fdc3048b5083ef03140638663173a024461a84af018219dc61580f316ba03c40e488550ebe1fd42f38f0b0496050e2b981428393000c36686c90d9e031459c8295053207da0a1cef3186503c60e480f10a9a30c2078c143185e03ac5ce8043012230d4257853d076e2004406876101e1072629e8143185e024461a8b5d0a9a07246184143812230d40a184cd08b630c20fbc57d1851077e6bb8b5c828714f40018091186a077c2a6854f1862300c0a18b5d184e326c17f8c150b920dfa0a1cc3101aa03d40798c2b183606ac00882bd028504fe0ba80bf027d077e61680c1018e03140fb8c1b0cee30ac15d81df173a03cc5ae803700fe03542a78533180507de616853d01aa06b40fb8b5d01ea30ac15d854d0a9e30c40088c0283ef02440e18c3483bf024461a80eb01da2d7460d81c38a9a07dc6184167899630ca0a4c091096230d208fc11f17b903c60758b9d01e6306c70f8bdd01aa024c0a4817502f215cc030c1671829000e0018091186a03540308c3100c613340e18b9d03be03d4615821f185e12bc0788c2d08fa30e43598237103234d41278729059903c60798c1b01ea30ac03f8091186a035415d81ad01ca36243af86b301e230e210fc47303bf070c5ce8091186a018461884cd0006031c06280c116ba07f460d86771856087c0ef826908e230ba134c091186a133406a83f904d2377a177c53d076d09a601b87550eba1fe440e841b0d0e13f210fc00303862e740488c35095e30bc06080c7018a018461881fd183619dc10f41fd973a2d7401b8091186a133406a862903ee1d8c3cf880f103207f4617826909f60c2c24f84a505bf30544558c3284d3024461a85d11e1615cc258814981aa387c04983e5029107f626684af1c1a1a2c27e41c381d603b45ae8c1b1aee024461a800300c203b460d8013185e03bc61587530eb6202c3e381c308e230e443d8c2d0e5230ec166854283ef14f42a782331805070e0018061002630bc0778c2b012230d435984711871004e0778c2b01d62d740488c351862133406a80c7018a00f441580710c461d4c3ae8d41103a004c35586a51875004e0488c350ffe0edc29e80ed183603bc61584cd00c603542da84ff186617441258c15010206a40728013185a050e3948c3a80c3119c0308b9d01d603bc13a40619672031c00184671872116c617854d012230d406a84af00c230ac07c80f518362d74325814d1876050c391840a829b13442ea4143985e024461a84af011e30e400180d51672381432381c31866130426584fb0ba23c2c38287290ae6161c15c834f182a2b8c7f48a89029a050c60141c38b0a152c6448f0a80c3000c22d8c2f012230d4257808f1672031c2338c390a9a0b7c359846916ba03fc0ef85e70b9e01842688c33187622042c28e048007024461a80c7018a30dc26780030ba6306c079866301f22d745ce8c2b004230c40e1846703bf024461a80d51872377c3598ea48387000c0108c31018a031c0488c35186e174c60d86630c4a2e72088cf831865008606280c7012230d461b85d31836198c5ce80211866044406280c7012230d42e98c1b0cc62e7407c8c2b0c7e03140638091186a174c60d8663173a03cc44b8b5c8043024461a85d3183603e461580c5018e198c5ce80f316ba133c1fe84a5004215e43b1875f1a6a1fd40a285af090d0086062863e800730dc0fe8c3100062e740108c1b01e605ce0b9862b186505ce0798b5d006e024461a84cf180204460488c35018e127c257845e804301fc0318091186a133c06a80c70042002440a84fb093e1294257845f186500860888091186a133c0e18b5d01ea30ac15d82b7185a30a40108819102e34d4406876103ee30cc1fe84a5028a077c2438545182a15cc601838102e507de0488c3501aa03140fb8d8f184a07cc72488cf052a0e042aa809683ef127c2578457080630ba010c091186a03540638b3909f6312424f84a51872008461941c3812230d426780d50c52206425884fa8223024461a84cf01aa30ec0888c2b01ea2d740e18c33094a192c27d41c39876044461580f516ba03e460d8063012230d40e181f70c9621f20fbc111185603e460d81af01ea2d740488c35099e035406386990b3e30bc3148819106e13ec2dc849f0ae62c320e1cc1b00fe024461a800902af1d4c177411180fe018c0488c35099e03540638b39057a1aac25584231032205c40a8c1b1a821d84422801b06ea03cc24a81b9185a30545ae862b180600dc61981110c3a127c2578153110e)))) (q (q (q (ReplayFast.packedGroup 6 0x19b413a409788e630ba04ac2d109d63782048c0bf010704242f9406181ba209c049404989a2133c61d86a9186d006661c8001093e02a414a804904ba3b1c00c8c251852105420b81e70411012661c8c2b04de1acc2b182a50ed5006612e8ec7184a30a4024860f03ce006202cc081187230ac13786b30ac613f415d82b7102e30b4614878b03e60a946de8cc680ab042c09b813d02ea06342958b9d095e08d2010cc3100c613340008dc500f200843288377185a32146144021986230ec1668e910d4e32a2009c013003e11a4618806308f230d426680e708fa30e408a802f004e00b42398c2f182a2f740828177035202040de8b39186e174c0788b9d004230b40ac83491b9a038402a8c2b04de1acc2b182b7057a30a461d82a519950156000847d187202fc2398c2f17ba0974612860f00aa386477082671315015623e835b1c02033438885a30e1a15c2010c081074a1de46428c2b18520b2c1508b8906960a32009c473185e347c61b847908d230d4618851b02aa174c073853d076e34d440c8e02801302fc09d4003817e04f2000c001173a03ac5ae805d01de30ac0098c3700aa306c0d78091186a174c01084cf0006035402c8c2900120a546bb82930ea61d643ae8c2d0f4220741bf81cf10fa3054171837480b301740d784cf041a01066a08d76801300045ce80eb16ba01740778c2b002630dc02a8c1b035e024461a85d3099e000c36686c90d9e03540628b3903fe0a342be837d182a30b404083cf113900060098c3700aa306c0488c350ba6133c06a807f029213ec40b881510361d843d080590546024c0008041006e00246128b5d04ba30ac170809680b301645ee8055183600840ba817900c101660488c35002630dc02a8c1b0ba6133c06a803f02fa03c461780f71f9e024a02ac013186e000c06380c50cc603e45ce8c2b00aa2f7402c878d01060a5414c81c9185230540da81ff051a05ec0828dbc810701643b180c5018e198c5ce80f316ba00dc0108091186a03547068579012a30bc619849f1619016606280c70cc62e74079862916b901560108013186e0de460a81b5000603140638663173a01fc0798b5d006e03e46158091186a004c61b84cf05e20aec15b8c2d089230a2010c5730042016460a8083173a05e40bd8c1b17ba03cc07c80ab00aa09b2055c0030ae6008402c8c1501062e740bd8bdd021a004c022813e8107004c00186cf0ae601642c7859b0e2e011460a802102ea03b460d817717ba04340558893064a0c34187816280b300840ba8091186a004c61b84cf0006045c1b9816d185a0e0c0dd8c2900b22e7407580ef01da2d746158c1b080e174c1e787a104750166001802102ea045c0b683831852020c1b98c2d0582004c61b81bb00b22d740798c1b02fa087c5ee4059812230d40098c37099e00dc6f140218026000c02c8b9d01ca306c0798b5d01ea0084618811f0286300c0e688bd02e630520e6c6290f1905ce07c8c2b01e62d740e488688287044c692411f802600846188c37000606d40dc81bb182a300c61683431d1d03d60728c1b01e601645ce801302e630da078c4af1f9e372a072c013186e06bc0488c350ba603540e58013186e06bc0488c350ba6133c3ce80c1906a16e202cc091186a004c61b84cf0006035407580ef01da2d746158c1b00ba174c0d78059018230b41e782bb05461e7441a83750b6e137460a40c182260d0c0a94059812230d40098c3701da306c2e980eb01aa300c118879f1a82077a009c003012230d406a80f100b2306c0fb80e5185e03d45ae855f007a1d4c3aa87590f121d843d08143182a004c6e5806f03962e742e880ef1e1630ac2b983cf02c230b408381f480270394617809100b203d45ae855f0eba20743ac87a1000603c460d81f7186a035408f8b9d01de30ac0098f0b0ba212ac0e78c3b079e1162009c11f173a016460d8143182a05dc5ee804f000604340728c2f01ea004c0488b5d0abe1d4c3fa81cd186a03042b98ef31866102434e813682870394617809100b203d45ae855f0ea61fd40e68003186a045c0b78e9b0285047e0728c2f0122016407a8b5d0abe1d4c3fa81cd1836000c61a8179023e3054619811702de0a762b98ef281eb073402c8c1b000603ac5ce80f502f205f460a8bdd0cd6087e026863481eb03946178091186a03ac5ce84af01ea30ac6e58769103a0f5c61d8729012230d40758b9d01ca30bc6e587650f4203d4615800301e2016460d81f701aa135a0e6c0e5185e016460d8091186a05d40e68c15043e03d40758c2b173a010c2578dcb19de1da440e83d718761ca461683eb079e0aec48d8c41099a09a62348c30843f073460a817501ca30bc00180f100b2306c0fb8091186a03545ae855f007a37a43a9875900de2e743c487a101de072c61585d1079e3c2c6168573087205840838c02839b05d40728c2f000603c402c8c1b03ee1b3436486cf012230d406a80c5167207345ae805d0abe37a46a08b9d01de004c04c809b185615f44a68c291866132c10641cd82ea0394617800301e2016460d81f70d9a1b240488c3501aa2ce407a80eb18562e7402184af1b9607243b287670ed21e843e3881d07ae30ec3948c2d079e0aec0e682eb09ee0ccc26d8d0e81cb03940fec47316b907de0d681ab185a07d621c8c02823f05f408f40e580b2) (ReplayFast.packedGroup 6 0x14c053817508e62d7401c846d186a038c03887551a02001c21f852b024a03c608181051806221c60a400788e2000425b8edb2046001c0788053000212dc05384e91ff2126a078c4b71489024e2f4850e80c32d64038403f80c22d7461a800317ba00fc049406188e630d46178de916ba000c5ee803f04d2372c3b187fb095e01841fc859481cb000c5ee8103020a300c60a8f19110e0bbc6184061899a12bc0304093896204fa041c00317ba14f42a98b671805006e25b8f831862014c25b80011c6e3b6c201853d00062f74239846d08e215845ae8c35187210fc01c80e3099a408c0388055000e1d4c40c81010ffe020c0728c030a9e3fe200ac4030a7a0234000807f08b611cc236847118622d742a08c351872038c6ef84cd00aa1d4c40c87ff088a112c00a82cd010613ac601854f186e378400b82b5003630b2041cc2719361334046800317ba000417f893f0bde30546168c3700ee152432882cf093e30ec6d38c2a80df000c5ee8c1502f62d740008c2f1bd230d426f806d8be2143a020c10d09be000c5ee800101be01043ac87a100da05d40be8b9d126e029a036c4df0002143c2e885e3039606bc61b4041800609445ee403d8a7a15144438c02804b009413a4009926635fc2c04003807a15a40018008806f15a40044003807a17440ba8037173a013c0c9818d1836305404081a9008230bc0378c3501ce072c3cf8d4112662d742348003186211f4601806307f21334083806c80df00dc5ce81990211010601b8b9d033200f407881fd006e2e740c98c1b031a30540d4803d0ba205d461a80e7039601043cf4043893e12dc0b384fa806f00f40ba85d100de30bc0418b5d006e306c0218c3501ae377c0498759186e1e842c14043808630540c78109807a03c659c85ea808700dc60d808316ba00f42e88043061500de041806f185e05d401e818703aa305401b8c030aca389201bc5f116ba035c02e807f0ba230d401b8c3902ae025c266845d1861025e0d8877d0f12211468b8ea7056a0ebc197836b079630b201bc1b1006e035c09f8ddf093e12943a9875d18661e2440e88bd0ae62c340ae84c918761a9c27f4083812e01be03780dd01ae043461a406f82ea00f42e8806f1806020c23c8469186a30c426680f0810705d42e88b5d1bd230d42f88c1b008608c2037c03d02ea17440848d1f186e000c5ae8de9186a17c460d81af0c9d010e314879e800715a4001403d807a04bc617808300de05d4088849f096a2e74021815f821a04fe6ef80d71bcd044601e813f010700f423b8c33025e30bc01e847908c22d7461884d3030a0444041414d908a050e15a80d2827301d45ae412f88da00f2049c0e7006e377c3aa87590ec21e840498eb10616127c16f409181ce0912001c109009a000a02bc4ed049630cc14e85ce80ab1edc5ae403d986a044402b8c1b01ce0244617803d16ba11a4026847d186202fc1fc888500aa042460a8c030106047e13d83b680db039c11880f10f462e7440e801909f500f60378091185e24cc3ae881d0eb21e843a987890efa01b460d80e7022204740ba8de9173a06640c6819b182a02040d481cb0ba630dc0e18e250ae2300c17f88bd007a27142da881e8123306c08f80911805047e22d8c3108e62d7423881110466020e29e87050ae101be088800880af30d4088800100de30bc02b847308b611c45ae8c31010636dc09c8c8b186e040460185450c5a17ba041cc39003a30d45ae80e3186205d40c98187173a305401b8ddf0ea61d543c4876101263ac424f8c33080620cc09785f30106040460181b109b205844538c3680df04440378b5d08d211f46188c39017e0fe4266813b02ea064c5ce8043095e372c03081630ec6093c3fd822a80df00040ed8175032637a45ce403d81ce2ce45ae805d007a24cc03787530eb20f343d081cb09ee211415a82e318560a9c12182728223047c61a852b0a7214d429b8c2f0ac215b4088849f02862d74234847d186230e40a6816302be093a0b1c3f9100234d43fc88191de2309412e8c2b01d21acc11b415f829224bc4f2414d8c060a047d741498cba0d620a1cb3901c600f449987550eba1fe440e862f0832107c61883f707f6119c6198c39011a22040a6860f1876309470386470639044629c8c2f023e30d4295811118620fe40a4815f16ba00f40a1893282bf15b44df847d057230e20a4c539095a30ba088c56d0a7230bc295846908ce2d7461c803d12661d543fc8149094204420a4c9bf083e19844de41438e161d5208fc539185e050c08f84770ada30e461982b9137e27b42548483173a27541c585cb1cf1050e08f813f8002137c287413d89c6143a08fc49f023e306c29584790a722d7461780df007a11840388c310eaa1fe4317411f8b4a127c295842b0ac230bc81b8e25180611e423b846116ba30e4618803d0c5e1fdc3fe87ff09b21d7444d8c371d0230ec3548c2a822f03840ac410d88f22d7207bcc1b00021dc207acee30f5503be5ae80811672033c1f18c2d18560aec6f140eb9872306c1e68c31099a018c61580e90d6603ac61d82cd05da1f2442882b90cc903ae6158189182a02040ca81970326196435980eb07be30b40d982bb0ac503ae1378c2b01d22f7460a810502ea2ce41f6855d1df2127c61b81b500b103966188145089630cc0af82cc8157)) (q (ReplayFast.packedGroup 6 0x16c166404380020aec15b82bd185a30a461d808b1ac901060ba80431c6d00460088c368033000c5ee817d007d00460088c31000e30cc0018bdd0082012400c853d0a9e051402e8c028093000c5ee8041185e011c0038c33002230c41fe84d30ba2178c2b78c3501ce128400484fb16ba206423e8d350ff630e41278149083501060038c33002230c41fe84d300c6000c5ee800108da11cc2388c3516ba30e4073803900e2007402a87530ffe111c1668651185a06b46a98377185100660038c33002230c42698063010a0004617801909c611e423b8b5d1872037c4158d6d003a0b343a984b30299006661780071866004461883fd09a630d407384a1003211f45ae893310561d4c3ae87f5103a3bcc2448237004b15cc34a8fc9187500666178007186630d425080e7186230e400c82371032205c69a880d049e3bcc16685731f91006600e80010d661a9c615879b187500460038c33010a000c5ee845b0a9a30bc02383fb08c230d407384cb094211a42338b5d187200244998b510ba21d4c3ae860f0f121fd440e8c2500ae313460a8c2b051204140d48a5d1ade151c13e8c28800f00445ce80191836000c5ee817d007e001c61780470082127c0af4011804a12d461a80191836012461b85d3099e004461880e7093e13ec234809116b901260088c310032306c0018bdd124e11a460a8b5d03d215cc656401180062f7400c8c1b002230540d480810096009425a8c35093e001c617808d0002050c26683f900c6039c02388451b121fdc2ca40118092012c01284b5186a133400c8c1b01ce12e404680011672034c15a805903221c642f2824b0a7a153c60181ab002101660258001011a012406985891d3605c400f80a5078e14ea024c025096a30d40038c2f099a006460d80e7093e000c5ee8c37009206bc2e981cb09f605dc40c8c151a6a00f41db404b804a12d461a84cd0032306c073849f00062f74274848f186e01240d785d3039613ec0ba8177102a305426c8f5f1805009600c8c1b000e30bc0018bdd0002009461a80e7009613242748c37009206bc2e981cb02ea05dc70c80a7182a2d7400f893302de1d4c2b980c08097009461a80191836001c617800317ba012c02c853d0a9a153c6188c03099a374402ecc9d1c35016602580191836000c5ee80591862320c4a6857308d230540f48b5c80b3012c00c800300b22d7470c88e100ba177c06685891fcd017602c8b5d11c2386402580190006092c066859d093101660128c35099a001c61783f900c6012c2d680191836039c0018bdd008e1204499882b0ea61ffc3c483b70dc601642e8824b182a020408281a902ee048c0b08a5d0e7e317c28b83050bfa219202cc025186a1334031804b0032306c046800317ba000406982b500b230542c4849880b302040d481770bed012e00c8c1b004a30d40738c37099e06bc2e98049039605d470c8b5d0122380a024c007185e1e7c6a0893316ba09a43ce8073000e30bc3cf8d4112662d7469a8c370032306c00183b7007a1364009c0131805009600c804118350066000801b173a006426f84b500d90066000808d186a01bc00c804b1862139c4408467004a300c0038c2f16ba24cc6a08c3516ba038c02e8001015630b40db8275009219e46a98c28804b05640128de08097001c617801916ba24cc3ae881d0ea61ffc6a080e300ba01bc00d8b9d0002093c0258c0302aa221c0ac801f182a020402c81b5036630dc61683c900ed0166266808d000234dc15a80d309d630ec2ee8699057a30a411b8c2b093e3b1a025c4cd00de00840038c2f00322d7449987530efa3504071805d000217bc61b85e7049601dc60a82b5010206c469b4021800603c45ee401980362e740038c2f011a0004025846908fa30c461c806307f2133400c816301ca111c16684eb002e0084616877d011e30ac07486b305760dc414a8a870f5630540ba81b300b1023e0468001012a1aa460185ef186d00861fc800317ba011c3fb88151de2106c612865b04ba08dc0748c2a8033000400d8b9d009611a461884cd000e30bc1fc806308fa30e4046800317ba127c053833102ea30540408105003202b40da81b1186e008460140838002012c0018bdd185e011c1db8163093e029c19880a902ea3054140810513921054092406f800e30bc0398753126601bc5ae40738a7a001c61787ff0efa0edc618854d010630da037c53d00362e740038c2f00062f74025846908fa30c461c806307f20edc2668163093e0cc460a8081020a047c00c8c03036a017e2a78c368037001c617801b0a7a017c0378c3108f230d401f80dd095e0edc26681751a6a206411c8c8c80df11a402fc01b011e001c6178b5d01ae017c2a68c370106326c3ac8d6c80bf2d7429e8007185e000c5ee8c3105061d4c3ff877d1ba202ec28d90170b61006e001800717ba006c60a817b007e11e45ae8c2f008e04fc24f806e8037001c617800317ba221c601810300e630dc00d84611862146c00a401b910e300c0398c370372000c5ee810300be01fc0038c2f008e000461a80dd0036133c61884e70ab211a415a8cf30271006e26680158bde15143c388091ba1001e0018bdd000e2e7400a845b186211b461a803f01ba05f40bd8c1b182a11cc5ae82830ea6221c60184d900e630da003c40300062f74000801b096e) (ReplayFast.packedGroup 6 0xcf401e8224804b0084579801b0b8604645a185970d761b1c30285070079008657985c30e6e00941a68aef0e620b4407e8020804b2bcc00c801b0a1a1d5a00dc0190b862eec08c87370b2e0344063801b15e6137c28183d309ca0094321401b8e6e031c06885c30232165c0ea864309d6069439886bf019d00662e18bbb02322d0c39b85970732394c01980190086012c70a858d008e137c0b284eb09ce124c7e8816d02822bcc39880bf005a007c1ed833107ba405412389010ad20ab4027826300a600ec4c5801b0009014e27780270037006c5a38bf7058e2fba027c47f07a2000415c85f8808f00645a1804b008d00662e18b431e1a00641e18504809704642cb82651945011e2cb85c3023200cc021858d0422125a021c52902d900ce1cc85c30e6e165c3028591068a149c63a845680331cdc1a683d305e5005600a856d06c500562b080430096273436f8047009e278c21882b90dfa21bc43a87951086014c4d1803312da00644e9851d0b3216f408e8057025a02fc1888023136611dc39080151f2d015e4b6811d0a6a14dc09689b3071e0ee405f88da80331b7c37e886f105e00643488c61094626f2019c047008615844e6804b009e278c15c843111820e5403380b9007e0154102901b118202e402a85a70b7a0d6c80e89d30a4200647f7803302b5014e0218561139a1b7c02789e305721bf443787cd017e014c01f40559cd6008a029c82d00a63552023c04308f6011c02189ab0ac2273436f82b900ce00fc184877700a7081408e823c809f182424540478916010c4d5896d009615844e686df08620ae437e886f105e0cd44e985bd023a22cc023404b8ad2010c4ed40498d1226da023c0bf007d010e245846504d610ba020c73919d900fe2bf8990807b10847054039859a0afa013c4ef062d00962ab81a300431b1c193401d8c220a2a00cc6df05721a447be84f30902330a00ac04f0216063409b401380121952008c1e307921cba004c5c302d60b7457740079b62377a001c5bf0a7d000600084f5042d0006234800108f22d740018bdd007200540038c3316c630c2000c0151862001c619800317ba30d40a288090eba00045ae803918a100060048175007e2e740088c1b0002001c6198015186205144008d01186a1594239847d010630e2000c0090022306c0ba803f173a065c61a8b390002038c0748b5d18560f8c4414001800e30cc00a8c31028a20243ae80090022306c0ba803f173a06540cb8189010e30d4009800317ba00048078b5d0e9a220c08b8019093e12840548c2f05ee11d407540198022306c0098007186600546188145001205d401f8b9d100220340c48c152062017a004c0151862004460d80071866000c5ee8019186a00246468b5d0072038c0304009803230d400a8011183630c40038c3300022ce42e88009003a2e7406e84a51621007670c80f5097a15da004c019186a001c6198c3109a600245ae4019802203da004c0111836001c619800317ba00e4071800900e230bc3ae881d09f6127c25283371739005600a853d0022306c00980030002055401381150226045c08d40158a7a004460d8013000e30cc0018bdd02ea00545ae80390042221c0ac8c150032179c2f88c37186a06d42ba80e3038d00660088c1b00020ecc0f040158a7a004460d8013000e2ce40ac888702aa0d1c60a802701c2220c2b78beb0022306c0038c330bce11f461b8c390aea01e44ea4013800e30cc61883fd09a6004460d800118060054009853d0a8a30dc2f38db703c205d400c808708f211f40708c35187203ac2ec86a9187500665ce8479007d004e0098c03000e30cc618814500062f74081800718660ff426980111836000459c8801100a203464d8489029617bc17f893f065e30dc60a8c2d011219445d181471d160e041ef872705a900566018c31000e30cc0018bdd16ba00e400a801d0289005600a8b5d0026300c618853d0a8a30dc0088c1b0bce000c5ee8039000e30cc61883fd09a6006461a80e300e21d4c3ae87ff0fea207444c83e50912009427e40199862004460d80071866323c00c857309760f945ce8629101d00560018bdd16ba00e40098c030206001c6198c3109a6004460d8c2f002a00f461b853d0bce010461a8c8f0ae60f944078d4100e901060038c3309a624cc07187530eba20ac3fa881d07b23bcc01285b48033004460d85e7000204f2009c00317ba300c0818007186630c426980111836000424f8013186a00646178015186e138c049403d808e374400ec8051012326c3ae85ab202d0066601801308da30d2009c49f000e30cc0088c1b094a12845ce8c2f00a60cdc1988175032e305400980e303f9004e0d8800317ba001c6198c3109a6018c0088c1b010a11cc5ae803900e203bc04b87528023004400e8c350ba6001c619801318620064617800908d22d72009c013003230ba009c00718660ff4008801d186a174c07384d50942002427d8b5d1032004c69a85ba8033007400c8b9d002230d42e980e7035e000423980550f3e206402081ca803b00440d780071866000c5ee846d185e011c00e847908c22d7461880df00e235042d4401d803a0432009c53d002216b4001803d0a8a004a00ec0af00062f742368c2f008e001c619801109aa01c43a98461186220ac26c8c0308ee010c61c8c2b003a))) (q (q (ReplayFast.packedGroup 6 0x88c2cd870880e300041af82b900460ef41b2838f052200ec3e587390b5a172c35e8ca1037a01c2022c2b9077a1ce417b8ca1037a0d941c78291007600041af80230f9601140398730808b0ef439c82f719420d941c78291052e0d7c011800100ea01dc7328045193e1a9203bc03b0f9606f4039407580460ef439c8365071e0a4401d800106be1f2c17b8ca1037a1074039c5ad00e332f44eb406f817e00da035c3530dfa21bc43687cd00de104c01b8efd007e1ecc038820503d601aa038c6850cfe0b9c62b406b826a01ac51f406f8dfa21bc410806d9dfa00fc03690530d0a28da036cefd007e414c24e867f13e500de01f8d550865008e39c86d520c2008c01b80010df615c4129835f0b92148c036835f0e7217fc1d5406d80da1bc436a80bf0c321b44126863a80db1bc436a80bf0c2a17041a84023804610b436a80230b361ce45f080370df60b14310861f0d961b1400085710b9210f201bc0bf086214c415c85bd040a1c0c08e803680d71b8c3a5406789c22b02032c48514421a2c4c840638482221c4914061927623a202fc6670bfe3d7422d8b8c80bb02d452182f904d61092023c7370daa011c01186cd0d8a18041648d910671016632683930e6e1bcc1e28f85070e2c1c2e3828480af0314063869280a71b2417483410dde0ef43528fea809f02f4111404d8de60c4c1e2903305a605447af838c8097355451440479e8a008a01cc3bd0e62016c020401f82e205bc00f8038808b0eec14d8ca080870efc18f4021807e329c010402f805e001201ec0a315d100de43787cd006d00e619482b1071100de191803e80671ce417e840e80630f842f0402f994e0192014c3b5072d009e1908258804b19fc4e14021935619fc4d4401b824e20b200cc73d0881005e2cd820a80270c6c0b8400b81a21832004c0790e05001e10d826b004500162bf8a72800315a400b80bf0c362d0c00080190b861cdc010800d0426006c26380f3045a04ac35186631f0a0cbc03c801303ca00140048605001633ec120866f000d002e000822d02561a8c5a1801b098e198c37780a100d6145422d84710c0d002601080190b861cdc000800d00f21c0c43787cd109202fc00b8b430036131c116812b0d46198c10980091f0a10442cb864304f2147c00986ef0b163854794870f1492099415782ad03e21b443188e050016081420985f50c8a0c8c3098a6e804300042b7801b1ec23c7a00dc0170ade00641038030802f00045a1832d02561a8c28240138b2e170c08780bf000204ac00b85f30036008428f81370276013436b851d0026109a010c01b002e0004377832d00261b0436785070ab5006e00b85970b86043c05f80010dde00641c58591027605a40984013817e000409586a30b861cdc37780191686078c28588310025005e000812b0d46170c39b8b431f0a141405f85c300022bcc1968e0f008a04ea004c0f901fa2bca000c5c3001200045798017073900260008af31686006c37980090a09006e010801b05b6000457980170d4900860008af308ee006c0008af31686016c05f801906d200042278af28037170c57380bf03de00641b487370e6205ac36383550b2e1634440800115e62d0c00685f90a0a11dc16c8038802f170c2cb84df09ca1922009c0b11f0d00065a185c30e6e165c000801703a6061c30285910d8e00240d28012802f00dc000c00103de170c39b86f31686165c00b801309d616442c6818b0d82311a003cbe717be001c5a440178002170c39b8f8501b5000600080170b863dc400c836e802f006c00c85c30b2e005c06280c701aa074c07d80f301da164c7c58153073a0064352816b0d8e181474583550b2e170c0b586c70b1a220447f8019017e0da42e8857306764144006802709de01fc5f88be317d22ef45f98bef17ee134415b81b90c65005e00c8b430b86009400b82dd09d600841e54025803205ac363860503b2062c39b905d02d5006e00c8b4301f2006c75f866d004a05ac10e81d8804b00642e184eb00433c540ec401b81f2170c39b859715de1cc436382d10b1a13ac01040018032170c39b8597000203e400d8e5307263afc39882d10fc61dbc010401b9bca0852000c6d50032170c39b8597000216442c686c70e5e078c1bd87a88003170c00d8ae700321cdc398816b0d8e181400685f906aa220405f836900520094079855905b219cc00040258032170c39b801b02d61b1c3028029005e17c4012402f831204ca012c5c300361cdc00c816b0d8e181401480251f7a16f2014c0d10ede05a420640258032170c00d8ae7017e0da439b873102d61b1c3028e8b001a0d547468881004a05a420680d109863d02012c76f09de009c2618bf117c62fa45de8bf317de0a7c5f6401b89d6006c35240219686170c2ac8017013e181200dc74109d61cdc2cb800905ba1b1c364860500361f8c1c2816d005e09ac24b401b89d6031400486c70c0a006436286c905b61d0400d8497005e00840b481d880431b5439b816d0316311a00dc0bf00322d0c2e18597092209fc0c583a31f16008400d88950f6a187a010c44d0c82187a00dcb430b86165c644843b0052083c10140199686170c2cb81190032006c01081d50d62075c3218aef0d8e18140b6801f005e029424b8025149210b464440258be200860108af3003604642e18597004a) (ReplayFast.packedGroup 6 0x3e3438681094e00fa005c42f003a122a000c00b017e000439b800f0b4610bc1d087e30022003400b80190d86016402b801f0792034c2e3872b09d61404574401f8742168c2b287370002002c39783570bce068200cc00f019610ba00bc737000202cc11680590d2500462d18fd6801f005c39b800b001a000c00880bf001e096c1d183c50e5a00040268046802f0034004886f017e0044235806500263e7c34782271479004e37d8012801f003c008846e801f02fc0088223040a003c004886f0f9a1eb4191400f8022003c1114011800602fc0068079002209dc6f583c90b8a1cdc2d0801f0032142c3d887d28023001c57480210016000c006801f0032008c39b825705b603441108001002e004424680c509f216b41e4805d0b4202fc0b8800910de20bc03c832f072200ac014847304be12fc15584811ed22f1438a8df7004e1b42015c737001a007c00c800b0006008c12b82db002e00441e48391018a0344110800109f216b402e85a1017e0024437882f04c211c415584bf0e2a12046c88df7004f0c043e680750c361a04013402984e20aa459e8b37167e0fcc59d40238b421cdc01185c70f61008e39b80010d4a034c12a872a8043003413c801f8b42141c0154019845a1cdc05980010426142c04e8e35074d005e00687370002002c1c9864d078a0c4c1ff836d0e5a018c468401388d61152007c2050095002e379800b001b000c006400b8dd21b14007800b002619fc73d8b2880271a1c005c6e9160a002c37486ef0bf217ec599400b8dd22ccc005801306061ba437886db0d8a1a145898f1f14a23cfc2ed40138dd21bcc1b0400f8dd22bc2005c6e9017e264406c86c5001619cc79c400b8dd202fc26240038016001c00588ed0026003c39c801900060314063842d1ec219cc03d86a50c1611fa001c8ed00160b1400c8017001e23bc00980030daa10b473d86730d9a014437c4019801623b400988ef058a003c36a80170e72006400184e50eae1aec21685310ce61db402d803503821c5c3d780310045006628488ec8027004c00588ed058a005c00c801f040a01ba00fc0bf003e00a200cc00f00161b5439c83c100be00640104029857202fc035819d00dd008600b83d4803f01542d2823d086e00a2009c00b11da0b140094019865603240fd4013801e1ce41de872d1ed61b541c7801700260cfa007c0bf002e1bcc15c86db0dfa21bc41086c5001600dc521800f040a047402a83a8801f21bc41082b90de61b1400580bf006e23b410282c5176a187c209806c80172924005801f00761ce401082b9001e06f400c872f0b5a2d5c4eb40198016006400f800f037a0ae401d87390d7e1c0c63c887510861e044f183671371003e01080190e720bdc007402180420ef400f8ebf003207441e1839b017e00bc33886b70cc623c40168fd6805f006400f800b00420ef475f802d03da10140fc8ae8805b00641cd839e8043006401e8019002e0ef401082f7077a0f0c1cd88f11a260aca010c39b034e22e2005c0190736005c39c83e703aa00840058f0d0b8e0bcc020874507e1002e00c801f004207541f380170e72178c01c8057005a1cbc00586ba805b006439c85a307363d4a010ca350032075400b8739004200b439885c700e100b61f383c3077a142c1008f0d01361f6a010c73903aa0e6c01183e70a163c342e387290066034a00fc00910ea210c5dd85ad00320f041cd873907620d7414883ef00d23a0c03040198032007c2788f0704421ce437983c1065600841ae80428043007c39c80210de60f0405b832b0192060a010c0bf00760ae4010401f803e0f0400cc03b003202fc15c873914920e641838a7708c61b8437f86fd005e21bc33f87cd033e284c8218afc803f29241cc86ef0e721cb40f283ad0032005c17b894507e21e4407686530c7a013a00cc019017e0e3c1de8bc9052200ec00b833f0572007c0b7802d051e0d04010c569008900661c780170e720064378836d0af6006454285cd077a2f24179838f0e720fc400b86f106da1db40768dd90042013c0de80d50b5a02fc2b0813b047e14f415c86fb08a2014c72e866f0f0a1c0c01d821910ea27845fc8bfd17f6210c2eb86831621014e78282490cde398a00cc01700a61bbc00c871a80a71ce41c783bd002e01dc11180730d920ba4143828907e23d4c02985ed193d014e1de838f08a6014a03bc739071e0ef400b807305ee053c1f88c9f00a501d63cb8afe80e71ce41b6857a808b11ac017ca151322110c57f402385a20c52010c739077a14b200cc22d075a0ef45e4801901a5005e0118017181a292200bc021005e008c37d8739017e005c1cc83b111ea086200bc0bf005e005c010811d0b92008c37d81830432060451a40218046250400b85c9008a008c05f818300761f2c380886f0f9a0082017c0231492005c2e482b9004602fc1cd8073052200ec3e586fd10de1f342e582f50b3a16b402280010e7201d400783f50d6e154408e802f08021f2c04c825f0b6603fa03ac0bf073601cc00b81bd0b920ae4011829100761f2c37e8875108616b400085d713ad01ce2ce83e880e30e6c00783ef00fa1af200bc04500e2005c0118ae8802f1ce42cd8ca304521b0435f80170b1e1cbc7b286b705f63a540fc8f2880e3008c52440458e720e3c1de804500e23c3c39882d71c92)) (q (ReplayFast.packedGroup 4 0x2e00a8001000a002405f803f0022000c0038b4f002a0014090826b1ab21a144aa40078d121a1c34581bf0a2614bc4cb897304d6267a000c0250002007c00388ed0fc62ba2001c015017e00fc0088009139a27144d185130dce3e84181822f004a26f4346802313c5000600a8009002202fc010803f000227344e289a31f4200941174001802a02fc01f80210022000400e8017004a002c00d4001802a02fc01f80210026004400c8af9133a006c0018001001d006600a80bf004200440098027004a04ec00c8959133207143c18bd2804f009c002c0150009009e00a80bf007e006c012802704d62d3a013c0150f590096000842e804314940048049002a02fc0088021007e145c34489b5132e1b9c181802391da0a0479c841302fd0086343812880031444000400b8016030a00fc7350001007600580668033002c0ee401780162652009c56f0001004600087351771003e345897a801b19d4000400b8e760002004c5670001001e2ce805c80030d8c00a8000800b00944e2400395f225940024001817e002c0008609001d000600580bf0026003400488770fe6002c000800300222be403380170cfe28240e282e5000e28ea00bcb030d0a001c51e4011801600444b6800b002219fc4b54011817e004415c80bf08862642008cf8f0afd) (ReplayFast.packedGroup 0 0x340018001001602fc0088009007e001400381210585))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28185 : (runProg 6 (evenMask 217) (s28185,get4 s28185 0) p28185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h100 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z856 65),Z4984,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z7176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2541 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3895 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5433,Z1044,Z1044⟩,Z1871,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨Z387,Z4314,Z387,Z387⟩,⟨Z1235,(R Z5779 u117 117),Z1235,Z1235⟩,(R u100 Z2057 100),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4784 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,Z6896,Z1487,Z1487⟩,Z2325,Z3425⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1740 100),(R Z7448 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2612 u118 118)⟩,⟨⟨Z292,(R (R Z3998 u12 12) u76 76),Z292,Z292⟩,⟨Z1105,(R Z5506 u120 120),Z1105,Z1105⟩,Z1925,(R u127 Z2868 127)⟩,⟨⟨Z459,(R Z4458 u120 120),Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5839 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2119 121),(R u127 Z3247 127)⟩,⟨⟨Z701,(R (R (R Z4809 u12 12) u76 76) u117 117),Z701,Z701⟩,⟨(R u126 Z1546 126),Z6971,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2388 126),Z3472⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5282 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,Z7637,Z1765,Z1765⟩,Z2651⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4040 u12 12) u76 76) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5614 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z1973 u118 118),(R u121 Z2952 121)⟩,⟨⟨(R Z492 u76 76),(R Z4680 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1378,Z6713,Z1378,Z1378⟩,Z2204,Z3318⟩,⟨⟨Z768,(R (R Z4862 u12 12) u76 76),Z768,Z768⟩,⟨(R u127 Z1586 127),Z7051,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2429,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1011 84),Z5338,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u108 (R u100 Z1849 100) 108),Z2677⟩,⟨⟨(R u7 Z340 7),Z4194,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,(R Z5722 u120 120),Z1184,Z1184⟩,(R u71 Z2010 71),(R u57 Z3022 57)⟩,⟨⟨Z621,(R (R Z4741 u12 12) u76 76),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z6841 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 (R u100 Z2270 100) 108),Z3373⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4890 u12 12) u76 76) u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1644,Z7107,Z1644,Z1644⟩,Z2484,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),(R Z5017 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z7254 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3935,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5462,Z1054,Z1054⟩,Z1894,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5802,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2069 100),(R u108 Z3116 108)⟩,⟨⟨Z680,(R (R Z4792 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1497 u125 125),Z6901,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2336,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,Z5211,Z910,Z910⟩,⟨Z1746,(R Z7568 u28 28),Z1746,Z1746⟩,Z2623⟩,⟨⟨Z296,(R (R Z4012 u12 12) u76 76),Z296,Z296⟩,⟨Z1119,Z5564,Z1119,Z1119⟩,Z1931,Z2885⟩,⟨⟨Z472,(R Z4544 u120 120),Z472,Z472⟩,⟨Z1337,(R Z5858 u117 117),Z1337,Z1337⟩,(R u121 Z2128 121),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1556,Z6980,Z1556,Z1556⟩,(R u126 Z2394 126),Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z5300 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1789 u36 36),(R Z7734 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2657⟩,⟨⟨(R u71 Z325 71),Z4056,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5633,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z1977,(R u121 Z2957 121)⟩,⟨⟨(R Z515 u12 12),(R Z4696 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1386,Z6746,Z1386,Z1386⟩,(R Z2212 u44 44),Z3326⟩,⟨⟨(R Z779 u12 12),(R (R Z4870 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1597 127),Z7061,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2439 127),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1015 84),(R Z5370 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u108 (R u100 Z1853 100) 108),(R u84 Z2696 84)⟩,⟨⟨(R u7 Z344 7),Z4228,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5740 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u71 Z2018 71),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z635,(R (R Z4746 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1443 u76 76),Z6884,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u108 (R u100 Z2279 100) 108),Z3380⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1652,(R Z7118 u28 28),Z1652,Z1652⟩,Z2489,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5036,Z895,Z895⟩,⟨(R u65 Z1704 65),Z7308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u54 Z2579 54)⟩,⟨⟨Z268,(R (R Z3982 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1073 u117 117),(R Z5477 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z1902,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u65 Z424 65),(R Z4360 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5811 u117 117) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2083,(R u126 Z3202 126)⟩,⟨⟨Z686,(R (R (R Z4796 u12 12) u76 76) u120 120),Z686,Z686⟩,⟨(R u126 Z1533 126),Z6921,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2345 u125 125),Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5241,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1752 100),(R Z7590 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2640⟩,⟨⟨(R u7 Z306 7),(R (R Z4020 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z5575,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u54 Z1940 54),(R u54 Z2894 54)⟩,⟨⟨Z484,(R Z4578 u120 120),Z484,Z484⟩,⟨Z1358,(R Z5866 u120 120),Z1358,Z1358⟩,(R (R Z2161 u46 46) u58 58),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z6998 u28 28),Z1574,Z1574⟩,Z2403,Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z5310 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1799 100),(R Z7751 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2661⟩,⟨⟨(R u71 Z332 71),Z4078,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5640 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1987 7),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z535,(R Z4716 u117 117),Z535,Z535⟩,⟨Z1390,Z6780,Z1390,Z1390⟩,(R u108 Z2223 108),Z3339⟩,⟨⟨Z798,(R (R (R Z4879 u12 12) u76 76) u117 117),Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7076,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2454,Z3569⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3860,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1019 84),Z5395,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u108 (R u100 Z1858 100) 108),(R u84 Z2707 84)⟩,⟨⟨(R u71 Z364 71),Z4254,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1209 84),(R Z5748 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u71 Z2023 71),(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z649 u79 79),(R (R Z4768 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6888,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u108 (R Z2291 u76 76) 108),Z3386⟩,⟨⟨(R u65 Z840 65),(R Z4933 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1656,(R Z7132 u28 28),Z1656,Z1656⟩,(R u108 Z2498 108),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R (R Z5051 u117 117) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1734 u36 36),Z7334,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2607 u118 118)⟩,⟨⟨Z287,(R (R Z3990 u12 12) u76 76),Z287,Z287⟩,⟨Z1079,(R Z5496 u120 120),Z1079,Z1079⟩,(R Z1921 u117 117),Z2832⟩,⟨⟨(R u65 Z431 65),(R Z4409 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5825 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2099 57),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z695,(R (R Z4803 u12 12) u76 76),Z695,Z695⟩,⟨(R u126 Z1541 126),Z6939,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2380 126),Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5265 u120 120),Z943,Z943⟩,⟨Z1756,(R Z7595 u28 28),Z1756,Z1756⟩,Z2645⟩,⟨⟨(R u7 Z314 7),(R (R Z4030 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5605 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1959,(R u57 Z2941 57)⟩,⟨⟨(R Z488 u76 76),(R Z4635 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1372,(R Z6410 u28 28),Z1372,Z1372⟩,(R u108 Z2177 108),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z4853 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1580,Z7038,Z1580,Z1580⟩,(R Z2425 u63 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),Z5322,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1845 100),(R Z7761 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2666⟩,⟨⟨(R u7 Z336 7),(R Z4106 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5710,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1995 7),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4736 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1421,Z6790,Z1421,Z1421⟩,Z2232,Z3355⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1637,Z7084,Z1637,Z1637⟩,(R (R Z2478 u46 46) u64 64),Z3579⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3866,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,(R Z5405 u120 120),Z1023,Z1023⟩,(R u108 (R u100 Z1862 100) 108),Z2735⟩,⟨⟨(R u71 Z368 71),Z4282,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R Z5770 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2044,(R u121 Z3060 121)⟩,⟨⟨Z654,(R (R Z4775 u12 12) u76 76),Z654,Z654⟩,⟨Z1475,Z6892,Z1475,Z1475⟩,(R (R Z2318 u46 46) u61 61),Z3413⟩,⟨⟨(R u65 Z849 65),Z4950,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z7156,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2512 57),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5009 u120 120),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z7217 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3899,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,Z1879,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u1 Z389 1),Z4326,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5783 u117 117) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2058,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4785 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,Z2330,Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5204 u117 117),Z907,Z907⟩,⟨(R u100 Z1741 100),(R Z7451 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2613⟩,⟨⟨Z293,(R (R Z4000 u12 12) u76 76),Z293,Z293⟩,⟨Z1107,Z5540,Z1107,Z1107⟩,(R u54 Z1927 54),(R u127 Z2869 127)⟩,⟨⟨(R Z461 u12 12),Z4514,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5840 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2121 121),(R u127 Z3254 127)⟩,⟨⟨Z702,(R (R (R Z4810 u12 12) u76 76) u120 120),Z702,Z702⟩,⟨Z1547,Z6973,Z1547,Z1547⟩,(R u126 Z2390 126),Z3475⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5288 u117 117),Z961,Z961⟩,⟨Z1782,Z7642,Z1782,Z1782⟩,Z2652⟩,⟨⟨(R u71 Z319 71),(R (R Z4042 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5625,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z1974 u118 118),(R u121 Z2953 121)⟩,⟨⟨Z509,(R Z4682 u120 120),Z509,Z509⟩,⟨Z1379,Z6719,Z1379,Z1379⟩,Z2206,Z3319⟩,⟨⟨Z773,(R (R (R Z4864 u12 12) u76 76) u117 117),Z773,Z773⟩,⟨(R u127 Z1588 127),Z7054,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 Z2430 127),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1012 84),Z5346,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u100 Z1850 100),(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z341 7),Z4204,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z5723,Z1191,Z1191⟩,(R u71 Z2012 71),(R u57 Z3032 57)⟩,⟨⟨Z625,(R (R Z4743 u12 12) u76 76),Z625,Z625⟩,⟨(R u84 Z1431 84),(R Z6845 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 Z2271 108),Z3375⟩,⟨⟨Z811,(R (R (R Z4891 u12 12) u76 76) u120 120),Z811,Z811⟩,⟨Z1646,(R Z7108 u28 28),Z1646,Z1646⟩,(R u108 Z2485 108),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z891 84),(R Z5018 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),(R Z7255 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u54 Z2561 54)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3943,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5469 u117 117),Z1060,Z1060⟩,Z1897,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u65 Z418 65),(R Z4354 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5803 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2071,(R u108 Z3117 108)⟩,⟨⟨Z681,(R (R Z4793 u12 12) u76 76),Z681,Z681⟩,⟨(R Z1498 u125 125),Z6905,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2339,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5218 u117 117),Z915,Z915⟩,⟨(R u100 Z1749 100),(R Z7578 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2629⟩,⟨⟨Z298,(R (R Z4014 u12 12) u76 76),Z298,Z298⟩,⟨(R Z1124 u118 118),(R Z5568 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u54 Z1934 54),Z2888⟩,⟨⟨Z473,Z4554,Z473,Z473⟩,⟨Z1339,(R Z5860 u120 120),Z1339,Z1339⟩,Z2136,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z6981,Z1558,Z1558⟩,Z2396,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5303 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1790 u36 36),(R Z7740 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2658⟩,⟨⟨(R u71 Z326 71),Z4058,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5635 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1981 7),(R u121 Z2961 121)⟩,⟨⟨(R Z517 u12 12),(R Z4699 u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1387,Z6749,Z1387,Z1387⟩,(R u108 Z2217 108),Z3327⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1600 u79 79),Z7067,(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u127 Z2441 127),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1016 84),Z5371,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u100 Z1854 100),(R u100 Z2700 100)⟩,⟨⟨(R u71 Z361 71),(R Z4240 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,(R Z5743 u117 117),Z1206,Z1206⟩,(R u71 Z2019 71),(R u121 Z3046 121)⟩,⟨⟨Z644,(R (R (R Z4747 u12 12) u76 76) u117 117),Z644,Z644⟩,⟨Z1447,Z6885,Z1447,Z1447⟩,(R u108 Z2280 108),Z3382⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,Z7119,Z1653,Z1653⟩,(R u108 Z2491 108),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5043 u117 117),Z897,Z897⟩,⟨Z1712,Z7320,Z1712,Z1712⟩,(R Z2584 u58 58)⟩,⟨⟨Z269,(R (R Z3984 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1075 u117 117),(R Z5478 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z1908,Z2825⟩,⟨⟨(R u65 Z427 65),Z4396,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5814 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2086 57),(R u126 Z3203 126)⟩,⟨⟨Z689,(R (R Z4797 u12 12) u76 76),Z689,Z689⟩,⟨(R u126 Z1535 126),Z6923,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2346 u125 125),Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5244 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1753 100),(R Z7591 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2642⟩,⟨⟨(R u7 Z308 7),(R (R Z4022 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R (R Z5581 u117 117) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z1951,Z2897⟩,⟨⟨Z485,Z4602,Z485,Z485⟩,⟨(R Z1363 u28 28),(R (R Z5869 u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4835 u12 12) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1577 u63 63),(R Z6999 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2406,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),Z5314,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1805,(R Z7752 u28 28),Z1805,Z1805⟩,Z2662⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4082,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1167 71),(R (R Z5647 u117 117) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1990 7),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4724 u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1391,(R Z6783 u28 28),Z1391,Z1391⟩,(R u108 Z2224 108),Z3351⟩,⟨⟨Z799,(R (R (R Z4880 u12 12) u76 76) u120 120),Z799,Z799⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7080,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2463,Z3570⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3861,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1020 84),(R Z5400 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u108 (R u100 Z1859 100) 108),(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u71 Z365 71),Z4258,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5750 u120 120),Z1210,Z1210⟩,Z2030,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z651 u79 79),(R (R Z4769 u12 12) u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6889,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2295,Z3388⟩,⟨⟨(R u65 Z843 65),(R Z4934 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1657,(R Z7134 u28 28),Z1657,Z1657⟩,Z2504,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R Z5052 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1735 u36 36),(R Z7413 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2608 u118 118)⟩,⟨⟨Z288,(R (R Z3992 u12 12) u76 76),Z288,Z288⟩,⟨Z1082,(R Z5500 u120 120),Z1082,Z1082⟩,(R Z1922 u117 117),(R Z2847 u63 63)⟩,⟨⟨Z436,Z4425,Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5832 u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2112 121),(R u127 Z3243 127)⟩,⟨⟨Z696,(R (R Z4804 u12 12) u76 76),Z696,Z696⟩,⟨(R u126 Z1542 126),Z6959,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2382 126),Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z5273 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,(R Z7596 u28 28),Z1757,Z1757⟩,Z2646⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5609,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1963,(R u57 Z2947 57)⟩,⟨⟨(R Z489 u76 76),Z4652,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1373,Z6442,Z1373,Z1373⟩,Z2187,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,Z7041,Z1581,Z1581⟩,(R Z2426 u63 63),Z3522⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R u84 Z1007 84),(R Z5324 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7766 u28 28),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2667⟩,⟨⟨(R u7 Z337 7),(R Z4110 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5713 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u7 Z1996 7),Z3018⟩,⟨⟨Z599,(R (R Z4737 u12 12) u76 76),Z599,Z599⟩,⟨(R u84 Z1422 84),Z6791,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2233,Z3357⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4886 u12 12) u76 76) u120 120),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1638,Z7095,Z1638,Z1638⟩,(R (R Z2479 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3868,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1032,Z5406,Z1032,Z1032⟩,(R u100 Z1863 100),Z2738⟩,⟨⟨(R u71 Z369 71),Z4288,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5771 u120 120),Z1222,Z1222⟩,(R Z2052 u36 36),Z3071⟩,⟨⟨Z657,(R (R Z4777 u12 12) u76 76),Z657,Z657⟩,⟨Z1476,Z6893,Z1476,Z1476⟩,(R (R Z2319 u46 46) u61 61),Z3417⟩,⟨⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z7161,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2518 57),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z5013,Z864,Z864⟩,⟨(R u65 Z1694 65),Z7227,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3911,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5460 u117 117),Z1049,Z1049⟩,Z1885,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5786 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2061 100),(R u108 Z3107 108)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4786 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z6899,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2332,Z3428⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R Z5205 u120 120),Z908,Z908⟩,⟨Z1743,(R Z7491 u28 28),Z1743,Z1743⟩,Z2619⟩,⟨⟨Z294,(R (R Z4006 u12 12) u76 76),Z294,Z294⟩,⟨Z1108,(R Z5548 u120 120),Z1108,Z1108⟩,Z1928,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R Z462 u12 12),Z4536,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1322,(R (R Z5847 u117 117) u120 120),Z1322,Z1322⟩,(R u121 Z2125 121),(R u127 Z3255 127)⟩,⟨⟨Z703,(R (R Z4813 u12 12) u76 76),Z703,Z703⟩,⟨Z1553,Z6975,Z1553,Z1553⟩,(R u126 Z2391 126),Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5289 u120 120),Z969,Z969⟩,⟨(R Z1787 u36 36),(R Z7650 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2655⟩,⟨⟨(R u71 Z321 71),(R (R Z4044 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5630,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z1975 u118 118),(R u121 Z2955 121)⟩,⟨⟨Z512,(R Z4684 u120 120),Z512,Z512⟩,⟨Z1384,Z6728,Z1384,Z1384⟩,Z2207,Z3321⟩,⟨⟨Z774,(R (R (R Z4865 u12 12) u76 76) u120 120),Z774,Z774⟩,⟨(R u127 Z1592 127),Z7056,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2433 127),Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),Z5350,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u100 Z1851 100),(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z342 7),Z4216,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z5729 u120 120),Z1197,Z1197⟩,(R u71 Z2013 71),(R u57 Z3033 57)⟩,⟨⟨Z631,(R (R Z4744 u12 12) u76 76),Z631,Z631⟩,⟨(R u84 Z1435 84),Z6866,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u108 (R u100 Z2273 100) 108),Z3376⟩,⟨⟨(R u1 Z814 1),(R (R Z4892 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,Z7109,Z1649,Z1649⟩,(R u108 Z2486 108),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z5026 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z7295,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u54 Z2573 54)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3974 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5475,Z1070,Z1070⟩,Z1898,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5804 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2074 100),Z3119⟩,⟨⟨Z683,(R (R Z4794 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1499 u125 125),Z6919,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2342 u125 125),Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5219 u120 120),Z917,Z917⟩,⟨(R u100 Z1750 100),(R Z7588 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2632⟩,⟨⟨(R u7 Z304 7),(R (R Z4016 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z5569 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u54 Z1936 54),(R u54 Z2890 54)⟩,⟨⟨Z476,Z4558,Z476,Z476⟩,⟨Z1340,(R (R Z5863 u117 117) u120 120),Z1340,Z1340⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z4828 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,Z6983,Z1559,Z1559⟩,Z2401,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1000 84),(R Z5304 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1791,(R Z7745 u28 28),Z1791,Z1791⟩,Z2659⟩,⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5638,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1984 7),(R u121 Z2962 121)⟩,⟨⟨(R Z518 u12 12),(R (R Z4710 u117 117) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,Z6757,Z1388,Z1388⟩,(R u108 Z2220 108),Z3328⟩,⟨⟨Z782,(R (R (R Z4873 u12 12) u76 76) u120 120),Z782,Z782⟩,⟨Z1606,Z7070,Z1606,Z1606⟩,(R u127 Z2444 127),Z3564⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u84 Z1017 84),Z5380,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 (R u100 Z1855 100) 108),(R u84 Z2701 84)⟩,⟨⟨(R u71 Z362 71),(R Z4242 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5744 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u71 Z2021 71),(R u121 Z3048 121)⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4748 u12 12) u76 76) u120 120),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1458,Z6886,Z1458,Z1458⟩,(R u108 (R u100 Z2282 100) 108),Z3384⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,(R Z7129 u28 28),Z1654,Z1654⟩,(R u108 Z2493 108),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R Z5044 u120 120),Z899,Z899⟩,⟨Z1729,(R Z7322 u28 28),Z1729,Z1729⟩,Z2590⟩,⟨⟨Z270,(R (R Z3986 u12 12) u76 76),Z270,Z270⟩,⟨Z1076,Z5488,Z1076,Z1076⟩,Z1919,Z2826⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5817,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2089 57),(R u126 Z3206 126)⟩,⟨⟨Z692,(R (R Z4800 u12 12) u76 76),Z692,Z692⟩,⟨(R u126 Z1536 126),Z6925,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2347 u125 125),Z3452⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨(R Z941 u20 20),Z5262,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1754 100),(R Z7592 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2643⟩,⟨⟨(R u7 Z309 7),(R (R Z4024 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5582 u117 117),Z1129,Z1129⟩,Z1954,(R u57 Z2939 57)⟩,⟨⟨Z486,(R Z4610 u120 120),Z486,Z486⟩,⟨(R Z1364 u28 28),Z6030,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 Z2166 108),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z4849 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),Z7024,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2408,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),Z5320,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1808,(R Z7753 u28 28),Z1808,Z1808⟩,Z2663⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5648 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1992 7),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4734 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1392,Z6784,Z1392,Z1392⟩,Z2226,Z3352⟩,⟨⟨Z800,(R (R Z4881 u12 12) u76 76),Z800,Z800⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7081,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3572⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3863,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1021 84),Z5401,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u100 Z1860 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨(R u71 Z366 71),Z4270,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),(R Z5765 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2032,(R u121 Z3058 121)⟩,⟨⟨Z652,(R (R Z4771 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1471 u30 30) u61 61),Z6890,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2310,Z3390⟩,⟨⟨(R u65 Z845 65),Z4937,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1658,(R Z7135 u28 28),Z1658,Z1658⟩,Z2507,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R Z5054 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1736 u36 36),Z7418,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2610⟩,⟨⟨Z289,(R (R Z3994 u12 12) u76 76),Z289,Z289⟩,⟨Z1088,(R (R Z5503 u117 117) u120 120),Z1088,Z1088⟩,(R Z1923 u117 117),Z2848⟩,⟨⟨Z440,Z4441,Z440,Z440⟩,⟨Z1282,(R Z5833 u117 117),Z1282,Z1282⟩,(R u121 Z2115 121),(R u127 Z3245 127)⟩,⟨⟨Z699,(R (R Z4806 u12 12) u76 76),Z699,Z699⟩,⟨(R u126 Z1544 126),(R Z6961 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u126 Z2384 126),Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5274 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,Z7634,Z1758,Z1758⟩,Z2647⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5610,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z1968,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z490 u76 76),(R Z4658 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1375,Z6486,Z1375,Z1375⟩,Z2189,(R u126 Z3306 126)⟩,⟨⟨Z758,(R (R (R Z4856 u12 12) u76 76) u120 120),Z758,Z758⟩,⟨(R u127 Z1583 127),(R Z7043 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2427 u63 63),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5336 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1847 100),(R Z7768 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2668⟩,⟨⟨(R u7 Z338 7),(R Z4112 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5714 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u7 Z1997 7),(R u57 Z3020 57)⟩,⟨⟨Z609,(R (R Z4738 u12 12) u76 76),Z609,Z609⟩,⟨(R u84 Z1425 84),(R Z6808 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2241,Z3359⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4887 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1640,(R Z7097 u28 28),Z1640,Z1640⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3591⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1034,(R (R Z5412 u117 117) u120 120),Z1034,Z1034⟩,(R u108 (R u100 Z1864 100) 108),(R Z2745 u61 61)⟩,⟨⟨(R u71 Z370 71),(R Z4300 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5775 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2053 u36 36),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z663,(R (R (R Z4780 u12 12) u76 76) u117 117),Z663,Z663⟩,⟨Z1484,Z6894,Z1484,Z1484⟩,(R (R Z2320 u46 46) u61 61),Z3422⟩,⟨⟨(R u65 Z853 65),(R Z4976 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z7165,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2522 57),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5014,Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z7248 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3919,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5461 u120 120),Z1051,Z1051⟩,Z1893,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u1 Z398 1),Z4334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5793 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u100 Z2067 100),(R u108 Z3114 108)⟩,⟨⟨Z679,(R (R Z4791 u12 12) u76 76),Z679,Z679⟩,⟨(R Z1496 u125 125),Z6900,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2334,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z5206,Z909,Z909⟩,⟨Z1744,Z7567,Z1744,Z1744⟩,Z2620⟩,⟨⟨Z295,(R (R Z4010 u12 12) u76 76),Z295,Z295⟩,⟨Z1114,(R Z5556 u120 120),Z1114,Z1114⟩,(R u54 Z1930 54),Z2884⟩,⟨⟨(R Z463 u12 12),(R Z4540 u117 117),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1336,(R (R Z5857 u117 117) u120 120),Z1336,Z1336⟩,(R u121 Z2126 121),(R u127 Z3256 127)⟩,⟨⟨Z704,(R (R Z4819 u12 12) u76 76),Z704,Z704⟩,⟨Z1554,Z6976,Z1554,Z1554⟩,(R u126 Z2393 126),Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),(R Z5299 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1788 u36 36),(R Z7695 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2656⟩,⟨⟨(R u71 Z322 71),Z4054,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5632,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z1976 u118 118),(R u121 Z2956 121)⟩,⟨⟨(R Z514 u12 12),(R Z4695 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1385,(R Z6738 u28 28),Z1385,Z1385⟩,(R Z2210 u44 44),Z3322⟩,⟨⟨Z778,(R (R Z4866 u12 12) u76 76),Z778,Z778⟩,⟨(R u127 Z1594 127),Z7057,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2435 127),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5369 u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u108 (R u100 Z1852 100) 108),(R u100 Z2695 100)⟩,⟨⟨(R u7 Z343 7),Z4224,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R Z5739 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u71 Z2016 71),(R u57 Z3034 57)⟩,⟨⟨Z632,(R (R Z4745 u12 12) u76 76),Z632,Z632⟩,⟨(R u84 Z1438 84),Z6882,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u108 (R u100 Z2276 100) 108),Z3378⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,Z7116,Z1651,Z1651⟩,(R u108 Z2487 108),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5029,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),Z7300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2576⟩,⟨⟨Z247,(R (R Z3976 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1072 u117 117),Z5476,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z1899,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u65 Z422 65),(R Z4358 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5808 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2080 u120 120),(R u126 Z3200 126)⟩,⟨⟨Z684,(R (R (R Z4795 u12 12) u76 76) u117 117),Z684,Z684⟩,⟨(R u126 Z1530 126),Z6920,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2344 u125 125),Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5231 u117 117),Z935,Z935⟩,⟨(R u100 Z1751 100),(R Z7589 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2635⟩,⟨⟨(R u7 Z305 7),(R (R Z4018 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),(R Z5573 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z1937,(R u54 Z2891 54)⟩,⟨⟨Z483,Z4570,Z483,Z483⟩,⟨Z1341,(R Z5864 u117 117),Z1341,Z1341⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z4832 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1564,(R Z6996 u28 28),Z1564,Z1564⟩,Z2402,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5307 u117 117) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1794 100),(R Z7746 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2660⟩,⟨⟨(R u71 Z329 71),Z4062,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5639 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1986 7),(R u121 Z2963 121)⟩,⟨⟨Z519,(R (R Z4712 u117 117) u120 120),Z519,Z519⟩,⟨Z1389,Z6761,Z1389,Z1389⟩,(R u108 Z2222 108),Z3337⟩,⟨⟨(R Z783 u12 12),(R (R Z4878 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1614,Z7075,Z1614,Z1614⟩,(R Z2449 u79 79),Z3566⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3859,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1018 84),Z5384,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u100 Z1857 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨(R u71 Z363 71),(R Z4244 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),(R (R Z5747 u117 117) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u71 Z2022 71),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z647 u79 79),(R (R Z4749 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1461,Z6887,Z1461,Z1461⟩,(R u108 (R u100 Z2285 100) 108),Z3385⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1655,(R Z7130 u28 28),Z1655,Z1655⟩,(R u108 Z2497 108),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5047 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1730,Z7332,Z1730,Z1730⟩,Z2602⟩,⟨⟨Z271,(R (R Z3988 u12 12) u76 76),Z271,Z271⟩,⟨Z1077,(R Z5495 u117 117),Z1077,Z1077⟩,(R Z1920 u117 117),Z2828⟩,⟨⟨(R u65 Z430 65),(R Z4408 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5820 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2095 57),(R u126 Z3209 126)⟩,⟨⟨Z693,(R (R Z4802 u12 12) u76 76),Z693,Z693⟩,⟨(R u126 Z1539 126),Z6934,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2377 126),Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z5264 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,(R Z7594 u28 28),Z1755,Z1755⟩,Z2644⟩,⟨⟨(R u7 Z312 7),(R (R Z4026 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z5602,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z1957,(R u57 Z2940 57)⟩,⟨⟨(R Z487 u76 76),(R Z4612 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1369,Z6286,Z1369,Z1369⟩,(R u108 Z2175 108),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z4850 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z7037,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2423,Z3517⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1005 84),Z5321,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1817,(R Z7756 u28 28),Z1817,Z1817⟩,Z2664⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5650 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1993 7),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z543 u76 76),(R (R Z4735 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1393,Z6786,Z1393,Z1393⟩,Z2230,Z3353⟩,⟨⟨Z804,(R (R Z4883 u12 12) u76 76),Z804,Z804⟩,⟨Z1635,Z7083,Z1635,Z1635⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3575⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3864,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1022 84),(R Z5404 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u108 (R u100 Z1861 100) 108),(R u54 Z2729 54)⟩,⟨⟨(R u71 Z367 71),Z4278,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),Z5768,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2038,(R u121 Z3059 121)⟩,⟨⟨Z653,(R (R Z4774 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2316 u46 46) u61 61),Z3412⟩,⟨⟨(R u65 Z847 65),(R Z4949 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,(R Z7136 u28 28),Z1659,Z1659⟩,(R u57 Z2509 57),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5197,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1738 u36 36),(R Z7446 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2611 u118 118)⟩,⟨⟨Z291,(R (R Z3996 u12 12) u76 76),Z291,Z291⟩,⟨Z1103,(R Z5504 u117 117),Z1103,Z1103⟩,Z1924,(R Z2850 u63 63)⟩,⟨⟨Z450,Z4444,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5835 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2117 121),(R u127 Z3246 127)⟩,⟨⟨Z700,(R (R Z4807 u12 12) u76 76),Z700,Z700⟩,⟨(R u126 Z1545 126),Z6968,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2386 126),Z3471⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5281 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,Z7636,Z1763,Z1763⟩,Z2649⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5613 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z1971 u118 118),(R u121 Z2949 121)⟩,⟨⟨Z491,(R Z4662 u120 120),Z491,Z491⟩,⟨Z1376,Z6594,Z1376,Z1376⟩,Z2200,Z3317⟩,⟨⟨Z762,(R (R Z4857 u12 12) u76 76),Z762,Z762⟩,⟨Z1584,Z7044,Z1584,Z1584⟩,Z2428,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5337 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u100 Z1848 100),Z2671⟩,⟨⟨(R u7 Z339 7),Z4192,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5719,Z1182,Z1182⟩,(R u71 Z2007 71),(R u57 Z3021 57)⟩,⟨⟨Z620,(R (R Z4740 u12 12) u76 76),Z620,Z620⟩,⟨Z1427,Z6818,Z1427,Z1427⟩,(R u108 Z2269 108),Z3372⟩,⟨⟨(R Z808 u79 79),(R (R Z4889 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1642,Z7105,Z1642,Z1642⟩,(R u108 Z2481 108),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5415 u120 120),Z1038,Z1038⟩,(R u100 Z1867 100),(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z386,(R Z4302 u120 120),Z386,Z386⟩,⟨(R Z1232 u120 120),(R Z5776 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2055 u36 36),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4781 u12 12) u76 76) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,Z6895,Z1485,Z1485⟩,Z2323,Z3424⟩,⟨⟨(R u65 Z854 65),Z4981,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1678 1),Z7170,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2535 121),Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28185 ok28185)
