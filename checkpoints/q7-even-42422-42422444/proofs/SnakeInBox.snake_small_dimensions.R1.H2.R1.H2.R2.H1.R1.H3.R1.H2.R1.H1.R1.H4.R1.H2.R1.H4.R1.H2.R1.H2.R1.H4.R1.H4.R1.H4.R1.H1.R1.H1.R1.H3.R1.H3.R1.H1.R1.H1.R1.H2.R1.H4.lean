import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 1080947481909264408) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302434948) (lf 1035951066443415628) (lf 15302434948) (lf 15302434948)) (node (lf 9076870067985174806694) (lf 936823496263729160) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 221195) (lf 981879282806915079) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 8855491092258906521644) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1008923972731666518) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 882787997316579350) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 123154631229524) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 9150620987438333214772) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553853078) (lf 134702523547656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 107764488405060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1794203) (lf 7084369463003828371480) (lf 1794203) (lf 1794203)) (node (lf 12752142506) (lf 981890277923455040) (lf 12752142506) (lf 12752142506)) (node (lf 53332690018337) (lf 1103512763743715396) (lf 53332690018337) (lf 53332690018337)) (lf 3227941))) (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8855256905078282829868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094343) (lf 128651317035084) (lf 7047094343) (lf 7047094343)) (node (lf 131407546245347) (lf 666609717644263436) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385041) (lf 1026919677798285319) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 864790089602433076) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 9150593986731289870426) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107209818288) (lf 855785095008075808) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238650343447) (lf 1035945571099918422) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296204436) (lf 1008906378532192310) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 1103472078591655956) (lf 5973385241) (lf 5973385241)) (node (lf 17248821441) (lf 891817185730150462) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 9150449835259330035736) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 8412679173491640680512) (lf 12953575599) (lf 12953575599)) (node (lf 6778806339) (lf 666607517547266056) (lf 6778806339) (lf 6778806339)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 1116987273641558060) (lf 12416508041) (lf 12416508041)) (node (lf 12101532535097922191368) (lf 1080983764853276756) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 15906676909) (lf 1071933684510949388) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 105558753935371) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1080962874132234292) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 101166210547750) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 1026943867054456843) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 8043744286519220420662) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 1103490771363348516) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 107759119564868) (lf 3293449) (lf 3293449))) (node (node (lf 123705863905425) (lf 1053925882802634776) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194036617376) (lf 8855464081656258527296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603338648727339076) (lf 720650714149552136) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309887))) (node (node (node (lf 188423) (lf 83567984181255) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 963864886713696300) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448843) (lf 1117019159478976596) (lf 5436448843) (lf 5436448843)) (node (lf 110621361578709332567638062) (lf 720658409657204758) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14026940553) (lf 123151745384459) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607917) (lf 9150548929844295155764) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 1080989263351119972) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 909820590197129258) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 7084324427007554584600) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1008906380545622070) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418639) (lf 134701986414640) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162391) (lf 1071971067906293840) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 8486511163792654336024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 981902372551442508) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 101164197412872) (lf 56631493189671) (lf 56631493189671)) (lf 3277139)))) (node (node (node (node (lf 286727) (lf 3539301) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 7896017206044386557996) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044291) (lf 123153758814284) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 1071931485487693832) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269899) (lf 1053936877918584843) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 1116987274044571692) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 8634112172065223917654) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138928) (lf 7674755344256643710998) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182981044251920580612) (lf 126450682986507) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1482805) (lf 1080962875072053300) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 134699301928968) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 108864000032838) (lf 2007277) (lf 2007277))) (node (node (lf 10403094669) (lf 8264961083723387158552) (lf 10403094669) (lf 10403094669)) (node (lf 104465551409306) (lf 1053947873035124800) (lf 104465551409306) (lf 104465551409306)) (node (lf 141302345490641) (lf 1103512763877933126) (lf 141302345490641) (lf 141302345490641)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 864785692092792876) (lf 15503515811) (lf 15503515811)) (node (lf 7047012361) (lf 981902372551442516) (lf 7047012361) (lf 7047012361)) (node (lf 131407411765419) (lf 7674521151578461880332) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 98964502642699) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8412580087702768582708) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 8855464095949909688410) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 999887084515426336) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 117656804900950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1080963973643862070) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 134700107235348) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 936853182003937342) (lf 3260675) (lf 3260675))) (node (node (lf 35736342749209) (lf 1008889885857775640) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 963875881829974080) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 1008900880974118956) (lf 12416589961) (lf 12416589961)) (node (lf 58829040083011) (lf 1035951066443415636) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826572574827) (lf 675621314945531924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 1026926274868150279) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678124) (lf 981883680853753908) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569875) (lf 1035951068054077536) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7305766428382346068006) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346057) (lf 123153758814219) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 9150548930943806783542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745557) (lf 1103489671985922086) (lf 745557) (lf 745557)) (node (lf 3260685) (lf 936857580050448454) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 8043744270026546003992) (lf 2885984291) (lf 2885984291)) (node (lf 1153027619828400288) (lf 8855491103254022799424) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099008066820260036) (lf 747672310840082440) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408193))) (node (node (node (lf 1237127) (lf 963853892201398296) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8634058105779951190060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996941) (lf 128651317035092) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090799) (lf 8191102048734865047574) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 128649974611979) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 8486484157588052852788) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 1053968765098475622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 891809489148756016) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349909) (lf 8264916047727113371672) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288703129) (lf 9150611981338590085174) (lf 106115288703129) (lf 106115288703129)) (node (lf 123710025195735) (lf 134704134553680) (lf 123710025195735) (lf 123710025195735)) (lf 3293463)) (node (node (lf 55528894275619) (lf 8486529178191163850776) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1053959967663112268) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 7305793433487435923464) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 810742499382820908) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1117018059967332428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161893) (lf 6272559594774731063308) (lf 7584161893) (lf 7584161893))) (node (node (lf 9887652990688889487364) (lf 98961147199495) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 7896026217641687826484) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 8855491115348650704982) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363537) (lf 82470352125974) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876933) (lf 131948912214027) (lf 10268876933) (lf 10268876933)) (node (lf 169328347742228) (lf 7896071254737473241142) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287348761) (lf 1103475376589717516) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 114361558171728) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10335977612) (lf 9150404799263056248856) (lf 10335977612) (lf 10335977612)) (node (lf 69823350956087) (lf 981890277923520576) (lf 69823350956087) (lf 69823350956087)) (node (lf 140752589668560) (lf 16442523736) (lf 140752589668560) (lf 140752589668560)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8855301941074556616748) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159877) (lf 1053959967663112276) (lf 7047159877) (lf 7047159877)) (node (lf 1071986469458493610) (lf 765688909446594572) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 100064886947894) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 864790092957876276) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8855473103149164445786) (lf 5839167571) (lf 5839167571)) (node (lf 1666396739890462770) (lf 90166933520420) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 1053962166686400523) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 981884780365381686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087627) (lf 134700241453078) (lf 6376087627) (lf 6376087627)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884619280) (lf 1080947480969445400) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926222913568) (lf 8855419045659984740416) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 8191029983444245594120) (lf 15772475619) (lf 15772475619)) (lf 3506485))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 1080958476085788716) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314800843) (lf 123153758814292) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 828753600833699860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436219409) (lf 105561572507655) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 1053941275965423668) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385285) (lf 1080987064327864416) (lf 5973385285) (lf 5973385285)) (node (lf 8523817079) (lf 891803991590617126) (lf 8523817079) (lf 8523817079))) (node (node (lf 48930482233353) (lf 1080989262411497483) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 8486484158687564480566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696397) (lf 1103512761730449446) (lf 696397) (lf 696397)) (node (lf 3260687) (lf 999907975907491910) (lf 3260687) (lf 3260687))) (node (node (lf 6644097059) (lf 8634040080386325397528) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 119852807913548) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 7305676339897124077576) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522881))) (node (node (node (lf 1677860873) (lf 1053925882802143243) (lf 1677860873) (lf 1677860873)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 8412697199984778100822) (lf 5167947789) (lf 5167947789)) (node (lf 131407411994799) (lf 101165136805910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570224147) (lf 8456339467) (lf 5570224147) (lf 5570224147)) (node (lf 3557187619) (lf 8412724202890844700724) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631495) (lf 9150666053121420951658) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 96764003287088) (lf 2039929) (lf 2039929))) (node (node (lf 720660063086346376) (lf 9150359763266782461976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614280857) (lf 8855491097756464660534) (lf 136901614280857) (lf 136901614280857)) (node (lf 123160269373654) (lf 134706147819630) (lf 123160269373654) (lf 123160269373654)) (lf 3522841)) (node (node (lf 55528894275589) (lf 1026904286380720152) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778626117) (lf 1008926169741606988) (lf 6778626117) (lf 6778626117)) (node (lf 135805726941383) (lf 882780300735184904) (lf 135805726941383) (lf 135805726941383)) (lf 3211615)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8043600165833586163756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973270597) (lf 1117019159478976588) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545429098570) (lf 7231790286609372577804) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11610988677) (lf 98961684070411) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 8486322028001467220020) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 1117010363788755030) (lf 7583965261) (lf 7583965261)) (node (lf 141303419117745) (lf 101165405372442) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810731505810817156) (lf 9329164372) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 864791192469504054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 1103490769752735756) (lf 6510288981) (lf 6510288981)) (node (lf 17249018081) (lf 122058139566174) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228128799) (lf 8412580072309605793816) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 1053947873035190336) (lf 69823216672799) (lf 69823216672799)) (node (lf 140752589553824) (lf 5534689829625983565832) (lf 140752589553824) (lf 140752589553824)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 981879282807177260) (lf 12416508069) (lf 12416508069)) (node (lf 5973352457) (lf 1008926169741606996) (lf 5973352457) (lf 5973352457)) (node (lf 15906726117) (lf 882782498684698636) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 1008905279020564532) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 1080983765792981082) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 882806693175001126) (lf 2007219) (lf 2007219))) (node (node (lf 963870386017198214) (lf 119855828156506) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957911) (lf 1053942375477051446) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 134700912672800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 936856480538820676) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 981868287690965016) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 828750301493461000) (lf 15772442787) (lf 15772442787)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 8412679162496524402732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1053962173398212746) (lf 1117018059967332436) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324271) (lf 81370840498196) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456909) (lf 117656804573260) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 8043744285419708792884) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 1035953267077333092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 91266445148198) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573015638421438472) (lf 1080992560946429963) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 136901614297269) (lf 981884782781349942) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701911) (lf 134701583630378) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 1071967769371279434) (lf 3178773) (lf 3178773))) (node (node (lf 15235063971) (lf 8265123213309972791320) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 128649974677580) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 882806691161735176) (lf 61029942616135) (lf 61029942616135)) (lf 3539273))) (node (node (node (lf 10268844169) (lf 94563100622859) (lf 10268844169) (lf 10268844169)) (node (lf 1351104630041640972) (lf 9150611975841031946284) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 981902374967394390) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317645164718) (lf 855766399552307222) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161191059) (lf 119852807913483) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 8855464075059188760628) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 1103458883646619656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716307161176) (lf 104465953390654) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 828750302635262088) (lf 810731501447970840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 1080963974583681078) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1103490773510832196) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 10773348927598900822020) (lf 8855491081263790243864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15302435010) (lf 1080983764853276748) (lf 15302435010) (lf 15302435010)) (node (lf 1108016365720846502) (lf 8191246156226359771144) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1116976278928293912) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1053965465221333068) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 999873890375893000) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 352267) (lf 1008900880973791243) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1053936879261270060) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 8634103164865969160278) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 891795195497594902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29138736029715) (lf 125351037140999) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282388627) (lf 1035926878798266420) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1103489669972656136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200461496) (lf 936857586492899398) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14698111123) (lf 819738700165857304) (lf 14698111123) (lf 14698111123)) (node (lf 12752142490) (lf 1008911876090331200) (lf 12752142490) (lf 12752142490)) (node (lf 6510288977) (lf 1103496271203270726) (lf 6510288977) (lf 6510288977)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150404810258172526636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399625) (lf 1117024657037197388) (lf 5436399625) (lf 5436399625)) (node (lf 131407546245291) (lf 8781316788803793485836) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 253963) (lf 1026919677798285323) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 864790090139303988) (lf 11879702699) (lf 11879702699)) (node (lf 131956429430990) (lf 1008926171754922074) (lf 131956429430990) (lf 131956429430990)) (node (lf 1153054011731607728) (lf 101165807894560) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447000599) (lf 1080981565829988359) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1026920777310109750) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1103478675661520916) (lf 66526426865689) (lf 66526426865689)) (node (lf 1157561459784024256) (lf 8191246185913173721150) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375596055) (lf 83568521478168) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8486466149786613104704) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 666607518621007880) (lf 7181492323) (lf 7181492323)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 94566456328236) (lf 12416589989) (lf 12416589989)) (node (lf 12101532535098593296392) (lf 1117012562409111636) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1080994218402152620) (lf 5903633724897170210836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2214731789) (lf 105562445086784) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1116991671688069172) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 1026943868799320160) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 999900283486847014) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346069) (lf 1053965465221333003) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 8412679167994082541622) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489179290) (lf 134701180977188) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 1071964470836396100) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454617) (lf 1080947480969510936) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119024) (lf 9150611986836148224064) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603338648727339044) (lf 7305649318299359805448) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3326271))) (node (node (node (lf 319495) (lf 83571944030232) (lf 319495) (lf 319495)) (node (lf 15772000427) (lf 8265123224305089069100) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 126452293746772) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 8191075027137100775446) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 125351037075463) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 963869284760207412) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 1117018060370149476) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 101166881636400) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349911) (lf 774702703892070424) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 8486529194683838267446) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418591) (lf 134702926594110) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 122052770775128) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 1008923970718318668) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7231979435594699227144) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 8043591158634331406380) (lf 12148056197) (lf 12148056197)) (node (lf 127008023109831) (lf 1035953265466703948) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161895) (lf 5903624713299868942348) (lf 7584161895) (lf 7584161895))) (node (node (lf 1400971) (lf 1080958476085460999) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 7084369478396991160372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 8855473100950141190230) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 936831191771381782) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10268876947) (lf 128649974677515) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 1116991672091082804) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106603545) (lf 134699302060040) (lf 48934106603545) (lf 48934106603545)) (node (lf 17181868268) (lf 111063023288394) (lf 17181868268) (lf 17181868268))) (node (node (lf 10805747853) (lf 8412535036313332006936) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 1116998268757835840) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 134703731114058) (lf 123710025113761) (lf 123710025113761)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 8043645201829859950636) (lf 12282355879) (lf 12282355879)) (node (lf 5973352517) (lf 1008923970718318676) (lf 5973352517) (lf 5973352517)) (node (lf 129207851638955) (lf 7231817308207136849932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 100060658843659) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 8486367063997741006900) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 9150612001129799385178) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 87967910264864) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524359) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633159703) (lf 1116992771199696950) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901657) (lf 134700107366420) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 999903577189843006) (lf 3293443) (lf 3293443))) (node (node (lf 35736342700049) (lf 1026904284635693080) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 8412697187890150195264) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 7231799291609604079624) (lf 15772459235) (lf 15772459235)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 1026915279752036396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1053965465221333076) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 6493974571253223391252) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473609) (lf 1026926277485690944) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1008905279020630068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981902380672499858) (lf 8855491120846208843872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007269) (lf 855775194571587622) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 1035953265466703879) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 963870384271835190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745549) (lf 1103490771497566246) (lf 745549) (lf 745549)) (node (lf 3162383) (lf 936857581124190278) (lf 3162383) (lf 3162383))) (node (node (lf 6644080675) (lf 8265105198911463276568) (lf 6644080675) (lf 6644080675)) (node (lf 4765294659) (lf 1053947874377547840) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 8191102041038283653128) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440961))) (node (node (node (lf 1368199) (lf 1008889888475185176) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 1117024657037197396) (lf 5436448837) (lf 5436448837)) (node (lf 132507192058063) (lf 792716003695263766) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 131948912148491) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497320592) (lf 8634058110177997701172) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151126) (lf 9150666050922397696102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 891809490222497840) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 8412490000317058220056) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184565) (lf 1026920779055136822) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195727) (lf 16443179096) (lf 123710025195727) (lf 123710025195727)) (lf 3326231)) (node (node (lf 29140078338053) (lf 8634103130781108699160) (lf 29140078338053) (lf 29140078338053)) (node (lf 6778560579) (lf 1080981565829988428) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118569510) (lf 7674728314962298044424) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 819749695282135084) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 125352782102604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032805) (lf 6493920523659648335884) (lf 8121032805) (lf 8121032805))) (node (node (lf 9887797105876965343236) (lf 98961147199499) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 8043600170231632674868) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1053959969005453398) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 1071939182069088278) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12147957909) (lf 136348502523988) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 8412580088802280210486) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 1103478675124649996) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884563509310) (lf 122058139484248) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10738630796) (lf 864774696439644184) (lf 10738630796) (lf 10738630796)) (node (lf 69823350956079) (lf 1008911876090396736) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709957996704) (lf 134706147213416) (lf 123709957996704) (lf 123709957996704)) (lf 3260715))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 864785694911365164) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973254153) (lf 1080981565829988436) (lf 5973254153) (lf 5973254153)) (node (lf 1062978719843958954) (lf 855785093665898508) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433739) (lf 963870384875814966) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 98961684267060) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1035947769519194202) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1071946878650482724) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 1080983764853276679) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512780695877238806) (lf 1008906378532257846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 134700241584150) (lf 6107586635) (lf 6107586635)) (node (lf 3514795) (lf 891820484265033796) (lf 3514795) (lf 3514795))) (node (node (lf 10805780625) (lf 1116976278525280280) (lf 10805780625) (lf 10805780625)) (node (lf 106115691389105) (lf 981890280339488832) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 675614717875765256) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 1116987273641623596) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 1035953265466703956) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 891794095985967124) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 82209907429036952849055752) (lf 9060384844) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12953460911) (lf 1080962874132299828) (lf 12953460911) (lf 12953460911)) (node (lf 5973385237) (lf 1117015861346893920) (lf 5973385237) (lf 5973385237)) (node (lf 8121147495) (lf 8191246172719034187814) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421454868) (lf 125352782102539) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288719541) (lf 8634058111277509328950) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1103478677137915946) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8781650087062056714310) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 8855401009271242670104) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 123151745450060) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 1116976279532273688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1008900882987483180) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8634058128869695373398) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796814) (lf 999900282413105174) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 117653516222471) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 8486511179185817124916) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 1080992561886003306) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295513) (lf 1071953475720118320) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 828750302635278484) (lf 774702707247513624) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 9150639002936354357302) (lf 12953526425) (lf 12953526425)) (node (lf 123160269373646) (lf 1103489673596534846) (lf 123160269373646) (lf 123160269373646)) (lf 3162395)) (node (node (lf 10773132750418740527108) (lf 8634112137980363456536) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6778691653) (lf 1026940568519524428) (lf 6778691653) (lf 6778691653)) (node (lf 131407143297191) (lf 8781532959386884407304) (lf 131407143297191) (lf 131407143297191)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 126452293746764) (lf 7047012421) (lf 7047012421)) (node (lf 1630363545429098538) (lf 7305577262904345001996) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774698310208405636) (lf 963869285364187188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 8855256909476329340980) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8412724223781565628506) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731837136) (lf 8781541976481743814682) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237015) (lf 981902372551442443) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 100061195894838) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 1103496267310956556) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 130854232637544) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375612447) (lf 8486367048604578218008) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 1080969471202066496) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 1008900880974053420) (lf 11208532105) (lf 11208532105)) (node (lf 7047094281) (lf 1026940568519524436) (lf 7047094281) (lf 7047094281)) (node (lf 15906726061) (lf 7453376395475658784780) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 100064014286859) (lf 1695919) (lf 1695919)) (node (lf 62125695688749) (lf 1026919677798481972) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586627) (lf 1117012562812010586) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 891813892429758502) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 119855223881739) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1080963973643927606) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 1103475378200330276) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 936856481612562500) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 1008889885857841176) (lf 15100813457) (lf 15100813457)) (node (lf 141300197744817) (lf 1008911878103760960) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 7305631303900850290696) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 8634040091381441675308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1053962173196812426) (lf 125352782102612) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826438291535) (lf 1071938082557460500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 119852807847943) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 8265105214304626065460) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 8855491123045232099428) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 999890383721447462) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 128651317035019) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 8412724203990356328502) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701903) (lf 134701583761450) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 999913472794493008) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 8412697165899917639704) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 131948912214092) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 891813890416492552) (lf 61029942616103) (lf 61029942616103)) (lf 3162443))) (node (node (node (lf 684626317392527492) (lf 94563637493767) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292621) (lf 1026915281496997932) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8412724221582542372950) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 7453367393773962166294) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 119856096297044) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 999917328870719638) (lf 1103464381204840456) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 206716307046488) (lf 104465953521726) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10404368998033136959498) (lf 8264952076524132401176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9150449853405433594008) (lf 1116992771602710582) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510338137) (lf 1103496271069052996) (lf 6510338137) (lf 6510338137)) (lf 3244321)) (node (node (lf 11611185315) (lf 9150638986443679940632) (lf 11611185315) (lf 11611185315)) (node (lf 13222035588) (lf 1117012562409111628) (lf 13222035588) (lf 13222035588)) (node (lf 1071983720075411622) (lf 891787499989942280) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 810742496027377708) (lf 12148121765) (lf 12148121765)) (node (lf 6912925767) (lf 1080987063388209228) (lf 6912925767) (lf 6912925767)) (node (lf 66527500755045) (lf 74773770731528) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 614411) (lf 1026915279751708679) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 8855464093750886432854) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 8191246163922941165590) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29138736029701) (lf 125351037141003) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466531) (lf 8855491096656953032756) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 1103490769484300296) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 108863999901766) (lf 2105589) (lf 2105589))) (node (node (lf 10805797013) (lf 819738700702728216) (lf 10805797013) (lf 10805797013)) (node (lf 12752076954) (lf 1026926274868248640) (lf 12752076954) (lf 12752076954)) (node (lf 6510288929) (lf 134703462678598) (lf 6510288929) (lf 6510288929)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 819749698637578284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047159879) (lf 131949851967564) (lf 7047159879) (lf 7047159879)) (node (lf 130307900137643) (lf 7231799293808627335180) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385035) (lf 1080962874132037643) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 7896071253637961613364) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751184) (lf 8486529214475047567450) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153054011597390000) (lf 101165808025632) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832447049751) (lf 1080981567373705302) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680295) (lf 1035927976699068470) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 1103489670777962516) (lf 8120967257) (lf 8120967257)) (node (lf 3195139) (lf 891817186803892286) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 963853888912982040) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 8855401031261475225664) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 5903633718300100444168) (lf 7181459491) (lf 7181459491)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 963864884029325356) (lf 11879620745) (lf 11879620745)) (node (lf 12101532535098593280008) (lf 119855223881812) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1957999) (lf 6493929535256949604372) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 963875882433953856) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 98964502839348) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 8634112177562782056544) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 101166210678822) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 1080987063388209163) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 8486466144289054965814) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 134701181108260) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 999906876395864132) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453030032) (lf 1116976278525345816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1153027620231119008) (lf 1026926276613275712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1603336999258325028) (lf 828753600028393480) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3350935))) (node (node (node (lf 581639) (lf 83568521052167) (lf 581639) (lf 581639)) (node (lf 15772016811) (lf 8412697176895033917484) (lf 15772016811) (lf 15772016811)) (node (lf 5167996997) (lf 1080992560946430036) (lf 5167996997) (lf 5167996997)) (node (lf 132507192090855) (lf 720658410730946582) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 125351037075467) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 8265123228703135580212) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 8855491124144743727206) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 101166881767472) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 774702704428941336) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 8634103147273783115830) (lf 136901614297241) (lf 136901614297241)) (node (lf 105784551419033653416149022) (lf 134703329247300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 130849266532440) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338083) (lf 9150593950447406153752) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 1026938369496236108) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 7305766411889671651336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 8412526040109193527340) (lf 15369412773) (lf 15369412773)) (node (lf 963883583311200390) (lf 1053967664244621388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032807) (lf 6051198665889813790732) (lf 8121032807) (lf 8121032807))) (node (node (lf 1663115) (lf 1080958476085461003) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 819754093328646196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 9150621006130030886998) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792259289136) (lf 936831192845123606) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516071190675) (lf 128652189450324) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 864791189114060854) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510288983) (lf 1103512759717183496) (lf 6510288983) (lf 6510288983)) (node (lf 69826438225983) (lf 114361558040656) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10738679956) (lf 8633895965198249279512) (lf 10738679956) (lf 10738679956)) (node (lf 35738356211759) (lf 105561572606016) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490593) (lf 134703731245130) (lf 141302345490593) (lf 141302345490593)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 8412580083304722071596) (lf 15503581351) (lf 15503581351)) (node (lf 7047094341) (lf 1026938369496236116) (lf 7047094341) (lf 7047094341)) (node (lf 1071986469458690250) (lf 828753600296828940) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 100061195714567) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 8633941016587685855284) (lf 12819226795) (lf 12819226795)) (node (lf 131956429430928) (lf 1026940570264436826) (lf 131956429430928) (lf 131956429430928)) (node (lf 811059) (lf 1071944679627227168) (lf 811059) (lf 811059))) (node (node (lf 100615582834835) (lf 1026940568519524363) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579116744491030) (lf 100064014467126) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 134702523662358) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 104460584681534) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 1035911484024651800) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 8486484164185122619456) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 1035922479140995116) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 1080987063388209236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 720657310145576980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 1080969471201902599) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 1026919677798547508) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704933445) (lf 1053965466563592288) (lf 5704933445) (lf 5704933445)) (node (lf 2007221) (lf 8191210143922015158310) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233365) (lf 1053967664244621323) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 8265123229802647207990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794709) (lf 134701315194918) (lf 794709) (lf 794709)) (node (lf 3211535) (lf 999907975236354118) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 8412679151501408124952) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1080969472141819968) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 747672311913824264) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473729))) (node (node (node (lf 1630343) (lf 1026904284635267079) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 981879285223211052) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 131949851967572) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 855785094336987158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570207763) (lf 136347495530507) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1080990362862747750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 936845485422542896) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349897) (lf 8633850929201975492632) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 8855473083357955145782) (lf 12416622745) (lf 12416622745)) (node (lf 123710025162959) (lf 134705074077790) (lf 123710025162959) (lf 123710025162959)) (lf 3408153)) (node (node (lf 55528894341157) (lf 8855464059666025971736) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 1117010363385823308) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 882780299661443080) (lf 131407143526599) (lf 131407143526599)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 819749695819005996) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1053968763756265548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098345) (lf 828743704692031500) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887797121270128132100) (lf 98961684070407) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228259887) (lf 8264961099116549947444) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 9150666042126304673878) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 7231862351899992031258) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190661) (lf 136347495596043) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 8486367065097252634678) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 134702523580428) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884026638398) (lf 12348883032) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 2214846491) (lf 864774696976515096) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 1026926274868314176) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668512) (lf 5460866824533992112136) (lf 140752589668512) (lf 140752589668512)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 94563637755948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7046995977) (lf 1117010363385823316) (lf 7046995977) (lf 7046995977)) (node (lf 1071985919098699946) (lf 101164465717260) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695883) (lf 981884780365135883) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 963869282075770932) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8855491117547673960538) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 765703203097755686) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 1080983764853276683) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512784544503480342) (lf 1026920777310175286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107521051) (lf 1103489671583268896) (lf 6107521051) (lf 6107521051)) (node (lf 3547567) (lf 891820485338775620) (lf 3547567) (lf 3547567))) (node (node (lf 12953329817) (lf 83571340050456) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389089) (lf 8412724209487914467392) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 7305604282303086018568) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 94566456393772) (lf 101166882259080) (lf 101166882259080)) (node (lf 981897982089117834) (lf 1053967664244621396) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833839) (lf 891794097059708948) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9731940489) (lf 5637767179) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 1116991671688134708) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 8855473108646722584676) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 891803992664358950) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573011789929414664) (lf 1080990361923141639) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639157) (lf 8855419040162426601526) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 1103489672254357546) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1071965570348154950) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 9150548914451132366872) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125351037141068) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616163) (lf 792708307113869320) (lf 61029942616163) (lf 61029942616163)) (lf 3457353))) (node (node (node (lf 9731907717) (lf 810742494416699403) (lf 9731907717) (lf 9731907717)) (node (lf 1351106279510458404) (lf 8486529189186280128556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 8855419057754612645974) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317913796782) (lf 101165136936982) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 117656804573268) (lf 10403094675) (lf 10403094675)) (node (lf 3691405347) (lf 1008905281033994292) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068487) (lf 1117021358905032810) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264484952) (lf 1071953475720249392) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 828746454143238280) (lf 7084360455804573614104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 1053942376819408950) (lf 16711688377) (lf 16711688377)) (node (lf 123160269340878) (lf 134702925807678) (lf 123160269340878) (lf 123160269340878)) (lf 3195163)) (node (node (lf 10773348927599370608674) (lf 8855473066865280729112) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 1035947767908483148) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7674737322161552801800) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 8412535047308448284716) (lf 56628540137507) (lf 56628540137507)) (node (lf 4765294601) (lf 1080992560946430028) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545428901930) (lf 7674512144379207122956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139271) (lf 981883680853491723) (lf 139271) (lf 139271)) (node (lf 4228243495) (lf 9150404814656219037748) (lf 4228243495) (lf 4228243495)) (node (lf 7584096337) (lf 8634085152666482901082) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837104) (lf 828753601639006240) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 30238247673875) (lf 1008923973335646294) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002839869819446395028) (lf 963870381587398710) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 134699570364428) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248952545) (lf 882809986475393086) (lf 17248952545) (lf 17248952545))) (node (node (lf 2080595991) (lf 8633941001194523066392) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 1116998268757901376) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 6493920521460625080328) (lf 6913040483) (lf 6913040483)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 1035922479140929580) (lf 12416589991) (lf 12416589991)) (node (lf 7047159817) (lf 1035947767908483156) (lf 7047159817) (lf 7047159817)) (node (lf 16175177957) (lf 909804097522712588) (lf 16175177957) (lf 16175177957))) (node (node (lf 927837190414745734) (lf 105558217064459) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 62126769446959) (lf 1035926877187440692) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 8634103170363527299168) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 909828290939273254) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 119856096591962) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 1116992771199762486) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 1103478676735262756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 8781587035567761784900) (lf 3227913) (lf 3227913))) (node (node (lf 15101075617) (lf 1026904284635758616) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744801) (lf 8486529200181396406336) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 720650713075810312) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 1105927) (lf 117656804573195) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 8855401020266358947884) (lf 11745468587) (lf 11745468587)) (node (lf 8634058124478159274122) (lf 1053968763756265556) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438291503) (lf 6493974572352735019030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715081) (lf 119852807847947) (lf 10805715081) (lf 10805715081)) (node (lf 16174686381) (lf 8412679166894570913844) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 9150639028225121796196) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 8781650069469870669862) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 131949851967499) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 8855446061760190873654) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451415) (lf 1103489672657010736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 114356189331536) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 981868290106933272) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 136347495596108) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 936849886690279432) (lf 57731273252903) (lf 57731273252903)) (lf 3195211))) (node (node (node (lf 1138699) (lf 94563637493771) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 8855446079352376918102) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 7674728322658879438870) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 123154362794068) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1026919679543509044) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 1103469878763061256) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477940) (lf 936856486981271620) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269907) (lf 8412526029114077249560) (lf 1269907) (lf 1269907)) (node (lf 12819259547) (lf 105558754033728) (lf 12819259547) (lf 12819259547)) (node (lf 6510338129) (lf 134703328460868) (lf 6510338129) (lf 6510338129)) (lf 3277089)) (node (node (lf 12148056227) (lf 1053925884144992280) (lf 12148056227) (lf 12148056227)) (node (lf 125357547602052) (lf 119855223881804) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108012517094375590) (lf 8781541966586139164680) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342691))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 810742496564248620) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 1117015860944044108) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047274597) (lf 999873891047030792) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155211) (lf 1026915279751708683) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 1080958477025542188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 1026938371241181270) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662138960) (lf 891795196571336726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801155093) (lf 125353654517844) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 9150666023434607001652) (lf 1466515) (lf 1466515)) (node (lf 5973401685) (lf 1103496267042521096) (lf 5973401685) (lf 5973401685)) (node (lf 2105581) (lf 999907981276201030) (lf 2105581) (lf 2105581))) (node (node (lf 10805797005) (lf 7896026202248525037592) (lf 10805797005) (lf 10805797005)) (node (lf 11946770586) (lf 1035933474257207360) (lf 11946770586) (lf 11946770586)) (node (lf 6510223393) (lf 134703462809670) (lf 6510223393) (lf 6510223393)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 864785691555921964) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973270537) (lf 136347898544204) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962027) (lf 7453160222693544607756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647179) (lf 1116991672963498036) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 8043645206227906461748) (lf 12819243183) (lf 12819243183)) (node (lf 131955422773392) (lf 8634103167064992415834) (lf 131955422773392) (lf 131955422773392)) (node (lf 974947) (lf 891800693055733792) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1117010364392734806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 1053942375476985910) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288921) (lf 1103490770289606676) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 909831584239665214) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 981868287690899480) (lf 1318945) (lf 1318945)) (node (lf 105565935550638) (lf 9150548936441364922432) (lf 105565935550638) (lf 105565935550638)) (node (lf 106993846205060452603936802) (lf 6493929528659879837704) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 981879282807242796) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 1026943867054456916) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 675621313871790100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 963875882702389312) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 963869282075836468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 1108019663920054450) (lf 1071957877524906022) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233367) (lf 1117015861950873696) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 8855401025763917086774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794715) (lf 134702523793446) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 1071964470836527172) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 83571340115992) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231053472) (lf 8855473088855513284672) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1603338648727093284) (lf 7305658325498614562824) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375425))) (node (node (node (lf 1122439) (lf 83571944095768) (lf 1122439) (lf 1122439)) (node (lf 15771984035) (lf 8486484153190006341676) (lf 15771984035) (lf 15771984035)) (node (lf 42336231399437) (lf 1117021358502264916) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 828753600967917590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 126450682920971) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8412697181293080428596) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 9150639029324633423974) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 855780692129726512) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954912905) (lf 7895981166252251250712) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 8855464076158700388406) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 134703463465030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 1071978764487688286) (lf 3277079) (lf 3277079))) (node (node (lf 55528357404707) (lf 1008889887871205400) (lf 55528357404707) (lf 55528357404707)) (node (lf 8338874188302428700867) (lf 1035945568885194828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 8191210127429340741640) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 9150395803058917769260) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1080989262411497548) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 6124985642184786214924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 94566456066059) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 819754093865517108) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1035945570495938646) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 999881586957287446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925139) (lf 131948912214023) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 864791189650931766) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563640414) (lf 999913478834339920) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10738679948) (lf 8855256894083166552088) (lf 10738679948) (lf 10738679948)) (node (lf 35738356211743) (lf 963875879145603136) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345375905) (lf 134704133898320) (lf 141302345375905) (lf 141302345375905)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 8633941012189639344172) (lf 15503646887) (lf 15503646887)) (node (lf 5436383241) (lf 1035945568885194836) (lf 5436383241) (lf 5436383241)) (node (lf 1071986469458690218) (lf 7453232280287582666764) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 100061195714571) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8855301945472603127860) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8634112174264247173210) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 101166076461092) (lf 679987) (lf 679987))) (node (node (lf 118209782161559) (lf 1026940571136852058) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 963870381587464246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087635) (lf 1103489670912180246) (lf 6376087635) (lf 6376087635)) (node (lf 3449251) (lf 1071961172301643838) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808763408) (lf 1053925882802569240) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028256) (lf 8634058116775067467840) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 675614716802023432) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 1053936877918912556) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 1117015860944044116) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574823) (lf 720657311219318804) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 1080969473014235200) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1035926877187506228) (lf 11879702701) (lf 11879702701)) (node (lf 5704933397) (lf 9150666047623862812768) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 855775195645329446) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 1080989262411497479) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 8412697182392592056374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794701) (lf 134701315325990) (lf 794701) (lf 794701)) (node (lf 3244303) (lf 108858631192646) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 8486466127796380549144) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 117653516222540) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 8781397851398063046664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506497))) (node (node (node (lf 1122313) (lf 1053925882802143239) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8486511174787770613804) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 136347898544212) (lf 5436448781) (lf 5436448781)) (node (lf 131407411994831) (lf 882806692101259286) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 8456339463) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 981883683269722164) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215052822) (lf 1117019159881777254) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 999895880608448560) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 8855211858086892765208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 1035927978309894198) (lf 16711622837) (lf 16711622837)) (node (lf 122610245099727) (lf 16443179112) (lf 122610245099727) (lf 122610245099727)) (lf 3490073)) (node (node (lf 55528357404677) (lf 9150611964845915668504) (lf 55528357404677) (lf 55528357404677)) (node (lf 5704884293) (lf 117656200593484) (lf 5704884293) (lf 5704884293)) (node (lf 127008828350631) (lf 8191237149027105013768) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 7896026213243641315372) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436399685) (lf 1080990361923141708) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 7010429357724455305228) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 98965106884660) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 8412535051706494795828) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 1080981566769725526) (lf 6510223437) (lf 6510223437)) (node (lf 132507057660081) (lf 828753601236353050) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925125) (lf 8456405003) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 8855301946572114755638) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 1103489670241091596) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 130854232637528) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214846487) (lf 7896071238244798824472) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 1035933474257272896) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564843680) (lf 7305541231908302716936) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 963864884029259820) (lf 11879637157) (lf 11879637157)) (node (lf 7047159889) (lf 117656200593492) (lf 7047159889) (lf 7047159889)) (node (lf 16175177963) (lf 101164465848332) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 1026920777309929483) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 981883680853688372) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1053962168028708954) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 1080983766665396314) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091763) (lf 1035927976699134006) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905995) (lf 134700912541728) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 909834882774548548) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 963853888913047576) (lf 15100813465) (lf 15100813465)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 6493974564656153624584) (lf 15772442819) (lf 15772442819)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1080989262411497556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438324303) (lf 936830092259754004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 9328820300) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 98964502904884) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704818709) (lf 9150621013826612281444) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 999890383050309670) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421454856) (lf 1080992560946429959) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107974297) (lf 9150566945342316298294) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 1103490771766001706) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490065) (lf 999910174259609674) (lf 3490065) (lf 3490065))) (node (node (lf 12013838499) (lf 963853891597418520) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 126450682986572) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482279) (lf 855785093397463048) (lf 57731273482279) (lf 57731273482279)) (lf 3490121))) (node (node (node (lf 10268778629) (lf 819749693805658123) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458380) (lf 8634103141776224976940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913600174) (lf 8191210135125922136086) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013707411) (lf 117653516222475) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1117024657439916144) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161192) (lf 882809992917844030) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828750302635278472) (lf 810731500911099928) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184537) (lf 9150666024534118629430) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610177982670) (lf 134702925938750) (lf 122610177982670) (lf 122610177982670)) (lf 3178785)) (node (node (lf 10773348923200854310916) (lf 9150620972045170425880) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 1053962166686400588) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846534) (lf 891787498916200456) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8633895976193365557292) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352519) (lf 1117021358502264908) (lf 5973352519) (lf 5973352519)) (node (lf 1630361895557480490) (lf 666609716570521612) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 981883684142137396) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 819754096684089396) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 8855446081551400173658) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919390896) (lf 792721501253402656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47830433718291) (lf 1026938369496236043) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098977826827436180) (lf 981884780365316150) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 134699570495500) (lf 8120901717) (lf 8120901717)) (node (lf 17248952513) (lf 882809987549134910) (lf 17248952513) (lf 17248952513))) (node (node (lf 6375596059) (lf 8855301930079440338968) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 105561572671552) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 1053936877918847020) (lf 11879637129) (lf 11879637129)) (node (lf 12101532535098593296452) (lf 1053962166686400596) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175177901) (lf 76972793987084) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 105558753935367) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 1053941275965358132) (lf 35737416605713) (lf 35737416605713)) (node (lf 102157552558725185994768402) (lf 8855464099248444571744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023603) (lf 936849888703545382) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 1026943867054456839) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 100064014532662) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 1103489671851704356) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 999906875724726340) (lf 3260681) (lf 3260681))) (node (node (lf 106113677861009) (lf 1035911484024717336) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 8634103152771341254720) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 8191075019440519381000) (lf 57731139018789) (lf 57731139018789)) (lf 3277119))) (node (node (node (lf 73735) (lf 819738704125280280) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 9150548925446248644652) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 1080990361923141716) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 828750302432985110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 119856096297036) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 8855401024664405458996) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 9150666049822886068324) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 101166479114282) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 6715389545532692463640) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 9150593966940080570422) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451407) (lf 134701986283568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 1071971067906162768) (lf 3277077) (lf 3277077))) (node (node (lf 15235113123) (lf 8412724187497681911832) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8456405068) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 101164197281800) (lf 61029808365607) (lf 61029808365607)) (lf 3227987))) (node (node (node (lf 106507) (lf 963864884028997639) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 1035922480751755308) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 9150593984532266614870) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 882787996242837526) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 123151745449995) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 8855473082258443518004) (lf 1499315) (lf 1499315)) (node (lf 1108003719927611542) (lf 1103473177297993736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 107764488273988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 9150395792063801491480) (lf 14698111123) (lf 14698111123)) (node (lf 12819194011) (lf 963875879145537600) (lf 12819194011) (lf 12819194011)) (node (lf 6510338081) (lf 134703328591940) (lf 6510338081) (lf 6510338081)) (lf 3195173)) (node (node (lf 15369281699) (lf 9150666008041444212760) (lf 15369281699) (lf 15369281699)) (node (lf 125357547602052) (lf 1026943867054456908) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108016365720617126) (lf 936823495189987336) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p31024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c3d9479f8fa61e7a3b8c7d30ee1034e3fd80d28fcb1fec3f247d78ff61f5a408c82b1031202e41588108fab20ac3ea4805905620123abc8510ead1ff642888128f8b214440545a78f8a169a3fcc7c510411fde3e287f88feb1fdc40f472b903a1caa3f0c81d0fe91df640e877c8e4b212c392477f90961dfa358c8370d611f7e41a86b08eaf20bc35845a78ffa169a25fc7df097d1cae3f084be81a71d5c06940158e560052394c72900291c9e39380148e4b1c9400a41af8192017c0d74ff780c63fda835c6e51f950aae04582aa8e071b243814fa18d923e827d1c6c91f453e360368f8c88ab023422a45cb8d96172a18ec6cd06390c7e366831e88af023422b445b811a116a11ac06b046909a60458268881f01b4207413980d204e209dc069027501ee033807a826f01a409b413580d204d22e4c6cb0b91174636585d08b9b1b2c2e645cf8d96173a18dc6cd06350c86366832086331b3418c47018d921c0237fc6c90dfd10460368410882701b4209440d80da1032834c6e51fbd3ec63668fb09f570f747d54f6d80d63db20d7c1af00e5402e034815b2015419e2db8034a0cb03cc099c06902651e7613c87af10561e7237ec6e70df9405e14a80cd07560b1a3c7d0170f1d10560368414a0c715cc2ba90618982151282fc0e5094d1f063fb87c08ee721243b9505d80fe0314139803f0121416e04490529f23013c7c8505996a22d543018b4e8447018c11147518c163f02054c7510151415e02480d5200d415607384810179414e0739051890602f2827c2d30179413616a80bc8ebf20743af482d905a1f4c3e883b08fbb0d841a4474d81521f743a64227844e02a27fbc2991fed1f7642587dca097022c15180bca093038c05e501181524044094445d811a1172823c06b054a02f280dc4830aed402619480048eab1d54054439d8e1a0e723a5c74b01513fe617283c690633fe411147a7909a20c4358478b80be00ec0394741828a03241498004859b0eac166400580be1d043fb878b0442003c00290088e83017c3a087692035089e3d382268f7f20743df500f802a02a480787248f2b1fdc3ca504585521a6a39ed03f076106be39e81ae84b3020c12c50438eca1dea820c1b5031940fe41f87ca8e671ccc3f248598da21bda41fc841107d1d4e3a980a88fdf1fbc3fd88588fc721343f1503d827e0c3281dcfe9061540e60de83c6a06f1b6c2ac8712a06b148c59c50338c0a3e22427c851109e3fba818c485017940be15b82528f0f20e43c3473d8ef620e439e502d9fd21bda0b3c04b02cd40ae7f586f68e8b212c3a247a18f420b2a04dc08701351cde39b884f0e2540a67be87fea0071ac480187fea04f212c3c747a78f4e1e1a812c1bd0791408e04380530137036c04d501d80c6407222cc08d08b14086024804b0321407e046847f08b11d3e3a780a8a03b0734111501b80e6000c093501981220b1c3a2901790961e8a80ac08d202711fc05e476590721d92808c7650f4f20e43a7472d8e5a1e9a803c08701351d8642487608f07401c3c1477590961dd2807c84b0e9940363bb81b0a01703cc09947678ece20743c45009824e01cc3b0900790921ce2802c7790eb7212c3ad500390a220ba800c0870112063a7ffc72d0f153ff60de85969ff7214c40ac84d10293fe63c580a90e5a1d4a7fbc1cd044120a616387a181521e84424874a8e631cc44144ff58da21c447f9cf7f0de93e0e1068fba8f7b1b447c147358e6a1ef2399c73310893f9e7f3884e9fe304bc1a64fef8da21c4a7f6c6f91fd70c347f4c83d0f5721343d54fe38d9a3f8a397c83f0e5e1f2c1d64fe78e6e20ec37c4fe58dbe10142744fe385ee0c6a7f0c6e90d921c6c1af86fe9fbf1b2438b86fc9fbb1b4437c4fdb83b200d27ecc6dd0e250dc608983709faf06b41d74fd58f8e1ed642887b486e31b2417c837106351eb63d683af0e5e1f2a7e9c84f10a21ea27e8c2ef06193f3e0918330906720cc358476f8e661dba7e6c4a10b313f2e36486fc9f9306f42cc4fc78e5e1ee419847e990a21fa27e2c383070a0c1413442e990821eb216bc2e905ae02f27e1c2c503560ec2155c2ab04d13f063878687095b213c42888228947128c05884ac9f7f1b741c8832e83af075c0ea83869f7b0e0c1c3808b03aa0ab4134450187ba14027ddc6cd06ce0c627dccfb91bfe10846fb47038e321c0a7dccfb51c0210946fa4fb785961e0c42487a09f6b10dc20f8dfa82cf019c06e816700f53ece40e87669f630be418c4faf81160e1a7d6c0b5017200d20ecc1d703b21b1a7d5c06d090e10327d4c69b0d4a0aa47d3c49101793e9635d86c109f93e8e38d87029f431b943804f9f8d921c0a7cec0e305d53e6e15486788a030234243845489f7140435e84fa8b1f163c3854f998d9a08342e84f8f811a0f5c7c74f97890201b41ea840e9f2b162c24185729f27019c240840e9f23019c070807a9f1f11fc22a4f8d89021032101c217040600d27c5c6d70a521be27c4c6f70b863e1e41e8801909a20027c2c6c50d7a0d84117834c9f071bdc7c0c7111eff20ec7bec851109d3dee36a85170df13de635e86b70e320d9437f4f779eee31342848c7c9eef143c28d8c329eeb1b5c37c4f738df23dc6355830a9edf0b043464f6d83b60aac11a4f6b858209d27b4c499093a301a21fc405087d) (ReplayFast.packedGroup 6 0x17027f4c60f23ae20142e186a70d5a1bdc7f4830ea3af1ebc421830f0d561bda8eac6191ff61c3a8e9c6d10de942760c7909d031947462d485c8a20f172c2e4805b220d473e37784f8a21b167c8868618a39b191c2d18618a3970e441d7508d811a022c84651c98fb6209a8e3c6e5230d47162cf85c3220b441440451c3810e022c3208213051547061028320a37f02d4059808d01161aec37291b49cfb12643434e29811a02242a14e259cfa38a422f8e249cfb118c2338e7ca37b1af437f51bb83860f228dccf7d0e2146de31e870aa327021c0449192a36b18cc31a86370cf146ce3228710a363199434e51af8a4646b60838feca357170c8d4c8050f5d4676043808b05c246728d3c087011206428d1c0870112468a331c6630fea1d4a8d2c59f0b85468e0de818ea343112c30c4fcf8dc63f3a8cfc08700520064044837306ce04640c847e78f661f9a8cec63f0511466e36b919a9f8f3f1c42a5199a3320cc28cdc3310df2466639a8846a32f1b343855195811a02248305193836a063a8c8c0870112463e0db818ea31b1b9c37f518b900621528c4c6e7230f1c6c37f518583ba077c36351838d8e077c1c3518181060a443a9517f853a06943a7517d80a2036413d9006a2f71b643885179891e104a8bbc481094d45d61d78f738f921f2c3d5883f1ee545ce026807a909f213c41d51718c1e171c8b7cf870ded45b62a88c26a2d7130c27a83e10d8d45a605d83a6866b01a419a51678982437a2e2c59f0b8945968a480bd01120e1a8b1cc3f22c3152c5ec515f8aa22fea8aed0bf0c35456e34491598e62210a8abd0cf1ee945562ce85a316c9454e22a8634866b01b427d432d865a1aac19a51518a7211328a7c6bf1f9545362f98234a2971d140495071808a41c28a4c08b055a02f28a3c2a7074d45161838034a28702bc1d3501180c240428a0c05b006944fe373913d8e323f2a89dc5b322731bb43635137816202bc33b478f85220b1c3c78258a26b03ec09d5133891a104a887c487221d44c637483590dfd44be30d912d8716095c1c0512b86fa424a140c28101b2401a894c2e90f95449e1cf82ff070144962af86570e1d448e1e490910b3144862ce85c28fbf1f7c344511f86ea3e8a88ec1130635446e1028318a2331c6c38551178982150288ac6490e21444e15683a6a22318dc385510f87ba103a886c5c122171f6c40b51098e2e1c2a200c63d0d490fe61fc801f0801441e1eb83faa20b1ecc18551038d86173a880c1a70b2943fe17c8386a1fb01fc0418276a1f7084c18f50f98302064287bc5250df10d2e377834aa1eb1c7c172869ca1e71c7438550f185de0e4419850ef8d82172c2e4805b07b20fea3cbc7fd0f2d43b60db8592a1d71bbc097834aa1d3098c1c3461d8c921872873c5ab0c5943960de83c4a1c70e2c1c150e18dde04bc27e50df8302150286ec71f05ca0f2286dc83d0df1436638f870aa1ab435418650d78b5e16b401a50d58d561be2869c08501061872868c9090b2d433e81f83ae921306ec05e4277858209da473c8e70aa22422866c20d0631432e1c583aea1931ad431650c784c618ba862c2630701430e0ea8268a183021404190b4a17f20fc40b50bd85b20f0a85dc83f0df142e624190b7894202f285ac59f0c3d41460729050a16716c431650b18ade42be260853ea10b024484281b0824f06841948126a15b13042b4853e82f305e409950ab87aa13dc83f50818c724202833c055200d17c62dc90668bdb17b42f886c6a1530a9c17550a787c20f7c3634ff7865203a47fb8767024d429602a90a387b60fea850c481081d1e2e7d485908f07071c3c587830441427e17b8318a13b0144803509b9faa0eb284cc5ab0b91424e84983a69fff3ffc7fb469980d202f234bc6990d2e1c2a84bc59d0b89425607184a5094e1a5c2c7509385fe0e1a848c2a720a5423e33c8677211b16c4319508b8cce02f2844c7f90f19421e079813a8fbf1cc43ef50858e8a1de2841c2930bb61a0432f4fa7856a3e9a840c5ab0c6541fe246840ca0fb11b40494e3b9c76177471e507b86161eac3e483aca0f31204252428385061c2a83bc3d507f51cfe39f877d0361410e2c084df0362410c0944fb78526176c3408fb7044541d609487610eb140363a5900ca0e7043c0fe8034a0e31354084506f82121d7e3af8728a0db069c0c641d983b2086282ac6cd0d920dea80cc7570f513ed615a86789f5f18ec143485181ae401a426c02f01fa0c6c10c484b856a02f2424c3d507fd210631d828890731f441d743db87b60f643634837856a0e9a41ac7b50f5120ce38b8f9e9043031401f8273104120c607284a4869f0d3c09a482f80ae0462415c0c5052600fc0e3827304421e143a28090869f1bbc1a44347868e1afc1a7482180fe406240fc0631061089e0318226903b012c08c42cd852a0b3240cc0891f5d204e03690548e83065c3a0480f88723ed2039c05f00e508860318220812b01fc04a417b810205ea048c07f01210896031822482530184094412b80c204aa093c061024d1136042844c812701fc049425b8106096a37ec6c90df9200e42088328ff7210440747ed90821fb23dcc8410f711f6e42088028f3321343cc44bf907212fa393c8390e4d1e0641c87808ebb20e43ae474b90921d2a3e9c8490fb51f463e987d08f67)) (q (ReplayFast.packedGroup 6 0xa4c34880cb089a068c4598f530aa60cd4002900906460cac19380b7087a137c434837906da249c815889a816f01b46c28f21016e1c2c39cc3fd243d02de05b8721074d017623d805d0346139c42e80cb05261d2c8088739000601ca459ce850d2301b40338da91ea611340368067116637dc0348daf09ce01ac6e48d090aa60cd4702841b0bba37b449083fd0bf61c2c2c786910e3224a2459c44d0aa60cd4729922507fa2494385858f0e3222ca492ce53244a01b403480671b5a37ec38584df0e321c744924e5380da019c9188d9f884a10c46f4469780da019c34b8e531b3e36842128da29ca71a5c7298429084e3962729c06d1ca610f472a4da99bb6377c2128de08d2f11342a98335017202b4036806900ce42549148e851bb636a46ef8d0108321a5c6ec84ab07fa163c0bb8e8f1b713a160368e84a45301b49169229084e108c78652299e0a10e47815095a472113484a8705017202b434b84a6925311342a9833500d2019c4598daf1c0a139c49248b3889a01a403384dd084a249c4948dc11b662164747883d06da0d843d5889b1fa222ca492c9250c2a249a90fd21f1e6610f479a521f8866487a84ac06d212a4894914923d1b0a10cc6bc523d883a10a42138f40a12b154c84a85951ea648e60368067247a203c91f92391be948fe21284271c0148f691e923f247148f603680671f72381284ac0b9015a05a41df81c5212a164291bc03b0e7f03240a281970e7e01ca703c1cd103d11362268e07246e48f2921c1ed062246a42e35237883a109c922923724864902922d2251af9490e2138429083a1c2c1fe8f40a483109c91fc42908463d7291ece0700da48642268e07246e01b491e8d851e9e10d491d8f32a03b0a6480e523d9c0e10f4219844d246e01b479a8d8724771c2c1fec0b9015a0ff4253523780da48dc91c85891e9a10f47a8523980da486291bc4230852109c7b185891eb9381e03680671c0e3ee46fd806d00ce3ee4702806d00ce3ee420f8e00a467213c42c522d80da019c6ed8ddf083e3772703c44d1c0e01b40338027002e48b49198425086248d61fd8de8a46748b47e092308f471dfc3d1523180da019c917cdfb083237c2916c0ad0172129c2c480671a1201b46fb870b1c0a0ff420d8deca45718fc385522980da019c6848d050832340a913c6d7205a3f42912c027002e1b2c1ff4e0780ce01b46fc8e03084a381a910c181240d1136910844d06be251c03388fd0a3e48947e08ded08363812912c44d06be251c47e851f2442009c00b83fb0852488e20e8f40a44311341af894700da019c7e088fd0a3e37dc799921f886a3d3a90ec83d0f563f4290cd219087210ec7a752199e9210f47a5507b8a0e219a7e0c027002e0fea0e8c1d1039e1d5a76bc75710753a3e0a384e110d111362bc8ed706be113474780671ea637fa791c5a90b953c4e36086bb09fd3b5e226806d1dae3c4c21e8f531e913c4e05c80ad00da12947a54ed7884e10a405c80ad089a12947ae45ff8f560c422fdc5ff0d7617ea742ce85087a109c7844e859e0a10a478a444d9d0a10ec21c844d00da3d3a723c1451c8d3b4e8f586fa9d9b1b443874e8586be3a14747c5250a32244a742c44d00ce01b46fb474d838e482a226c4230842107c0338e0487fb009c00b863d07f90f4604283d10e9a113273bc7ab061539ce2ce85c09cd307b42e34e638c6e115a6f3c2e10791372e320870a9b7f0bbc83d4db1a0320c2a1afd21b06bd231605c806d00d215d490c857290bf0e2c1a8435f9ce60dd40358dbf1dae01a4747835f118a39cc05b80ad1b620714754814506c6217c19483a71e5536fe1af8dbf118a01a403684271d0936fe739837506be138446281491ce636c41b1806d00d63b4c05b885f06520e9c7914db186f239ca462c06d00d2019c7018db109c237e21afc06900da13ec73980b700ce24746e58e631c060d7c4628dbf10d20d941d38de7116536fe0568067027a06b40e28dbe86bf01a40338db106ee0d7c43488b3028e379c1da8dbe9cc739cc1ba806900da13ec494891d1ce602dc4628e691cc621a41b283a711660e4473b4e63815a01a409e81ad038a398a734c06900da13ec4628e73123a02b41bc81c510d206b40a48ea89b9701a403684fb125202dc03580671dae372c734814910d20ddc1b288c5074e22cc1c88ecc9ce7486c7394f078db2193c7e04e7380d201b427d806b1e263c1c7398ec309c21c0437289210bba3c6290dc0b900da01a42ba85730dce486626084fe9ecf377c0a38da89ea702e405684a49bcf01a40338db10652379a76ecf531db63b4c2ec8edc9ea73d9c7a885db1ea53d9e2ee85e31ecd485e1c88fd9242b0eb4909c7d110b548460c0818ca2071eac18642138c82084c8818318a41f19042e8520d8b5217f2905c293103d482636086c503c1481e17f8382a40b071c14f8222a407012406a807aa40319bc2d885f6a3ff0f5c22a40c5852e03143a7439d834a0a841ce51fd80c2068c3a951fb87ca1b1a8fcc15b02691a8e29e85008d3f1a7c38386a2a3ef433c37d51f5a3e6152c2a48bdaa3e731048f8c55117f147be2a88beaa3db0d6c1e251eb907a20042e051e98da61bd28f3c6ef0d8d4796390870aa3c71ba41b186fea3c31ab418751df87e647762cf85c0a3b71bbc27e51d986ae3f8a8ebc3f10c26) (ReplayFast.packedGroup 6 0xbc0188db4861f46a41875289856e0a1a943c47f0b212ea636a8ba8a50b1ed4197528388fe122c35052818992060c2a0527f88fe115a93ec6050ded49ee16e86a4a4f31bac2fb527787ba121c22b5275830215046d486b709920f8c12f90d90e16115c38e80b11f5a02640c8818f02220712939cfef107320e442d504987ae4122938cb3107223112937c4b3175549b6177903a90bb184442e526b8a261bd22ffc5ff0df149a6356861ea4cf05f40c852658ab231c285dc6d121751f6e40b87db23b9498e1c89156a4c300c400f8118a4bf194c652525d85de0c3a92dc1a7075d496636487190e15495e26180348e7b1cf437c52558e3a1642929c2dd0519494636e83910e21493e11785faa49b1bac27c435f8b461b4c1af524b87ca0f5c2e452498c1248b483dd07b10a947a630491e8a48f1b0435d84f8a48b185437a5241823613ea91fd03b0df548f63078688a477122c33b5239907a1bea91ac81524632094343522d8db2193c387522b98ca193c62e522985d20c42912c6490ca6331a90fc6490ca6317a90ec6490ca62bfa3acc759076117fe2ff883ca43700d4183910b898a1b1a42ec59f2216477a407c85d101d48663099232a2131b2488451eb85be0a3288cc6c92231442e885861ea3b30e9c0b4834ca31b191c6315181909e1be28bfc4050bc91d6e324860f0eb545360ea85cea1cf0b6414650958c923fd27f3cfe7206d421690e8f749fd73fac7ba507d9022215c388507b907e216283ac64f22f541ce15b828ca09308242e7504384121742815c83d0de94026157869e9fef42fc30e4ff3855e1a727e0c50f136d3ee61578676953f474c7ba8a9e9ea7030c8424f21841641ca775c19b20852136079884c8b1318142c4444d8db21132062c07f01893ba6031917e9daf120c2ba4ed583423fda435c6d510d51ce631d873880d7018c0354ed1a47a487a753c1b70b293a3e063907c9d0b0a9c82442cd819a0b32022c03d0089379e38f8de69cab180c8904e5385664532701c3911fb137e617c83809bcb18e48734dd98e3246326e9c11323b137461bb918884ff189413f8dc8924318f433e892111c937266cb8dbb200d370e0eb80530431116622c845707c6437a6ddc01d003e36d613480bb08ad36b60c085429b5706046d4c5410d8a0e1a6cbc0af016209a401984569b0b124466bc2af0179251e15b83c6925307b413c4927924e221c31c8888924f190431d894c924b182437b4921924201fc04188eb10f218dc0f688e904f21e5c86049218c7e23aa48ec2ff069123d636d870e91b3224c2a88898916716ac31c85ca91371a348ac86fa90e70be41c1486b8a1212c427648698dbe1b5436d8cee90cf039c071859290c71844305861519ad217642e8fb8901f2174700880f1c09217692092188ec3171c8e4868882571d9c095475d8b6a00d23adc6d11fe61c3a155c3d51f19076e0ed82aa8a7b122429e85728ceb1c7491541d383a608d2339c673017619d239cc263050d144628585110a2e313a2c4c6d30b3a47ac37b435f9dae1bda00bc86b00da01a4282851b10d221cc90d84fa800b001400b806906be109c20e8fc11cfd0d7e03480671b5e10647e08daa866b3f9c38740b98f0a088a05bc197019a4042056c2590f2a4602002cfc1000a48f400b4005802e02b420c841f00ce00147e08dea800b00140568143002e138405b80b9066a06dc1af891d0a4a0de4493435f80da01a427d855306be23d428c851f128d0cd6036806910d213ec2a9858b066902e60a184e1020201b4034806702e221a427d8553066a162405c922524750cd6435835f0a4a21ca05cc425246102b6002810100d2019c39c80ad02e23f044338ded07de218a056c067002e02b46ff84171f8237b2056c0b9015a005c39c84a500ce162c19a8e0309ce06dc434473980ce005c00280ad027a04fc6de8fc11bda105c6ff875b038a162c19a8e0309ce1ce23adc1bd1ea502de0338e85002e3f0405b8dde8eb340fc37d40179f82005c036921e813f0b041d84091886a35e200bc06d00ce00146ed889b002e37da035c083039a1c92022c0c30125005e0228027002e01b403384d524690116033806d00d236b40a1810100d6365c0228db5030e0242022c06700da01a46d6814301d2067409487630eb6042402288d8812305c4433406b80ce01b40348dad01d201ac6da819d20ea22ca035c03d00ce01b40348dad01d201ac6e381090eb21d743b08747024e04a46f2809f06fe024442e8dd091eb23f429289129137019c036889b1bea37dc21588d99f8237a2459c03d0211226e002806700da01a46d6889b116636ec09f81011166019c03680691bee05c483d48b380ce01b40348dad0b1637e426f8df69137019c03680691b5a37dc26f850d0a260d7c4a3485d84de09c46e982431b851ce647a83ef11b11cce23c881e8d2f210c37d46918aca1fdc3b5458f838e0882226c64f0bc90ff639986fa8657193c1c8917a816f109c20c8dd880bb1b5437c4005a47201a434880050852109c748844d0d2e1a447a98005083a10a421380b7248a154c19a8f411de20ff402e858f028a3aaa05bc06b1db10016348806d00d60014768843d1da90016348806d00d20014741843d1d0d001634b869100da0014774843d1dd500163488f5300da00140a481451b0a3a9c39c858e800b))) (q (q (ReplayFast.packedGroup 6 0x31442a993d38c923b3442a883f2793185442c5349a6924f249e8c54d27954f3e1d38fc4a79b13043779364a797153c5ee53c9a6924f1e6278c078aa2301a981c1810c7a4afc9d586c526054f0e2448456a6b7115c2a2534997e24d242a6935aa57f060495f8542a77f13049a9535ba6924efc2a88c0314763024602864926b54efe0c0939d277d4d260c0939d27864efc2a78525146a2df49a48bdaa78b153c5ec53c383024e746288a4918962e4c9df8c4d0c2a4f0632482c126ad4efe31e93bda20e43bc2a253bb86c23fc29dcc1c90e4e1e4412c53b78b5217329dac35d21d54ece1778330a76318f47914851831a21440c853af8c921a1a9d6c01d00660fea972c04f049d2fc65f892e4a7574e747de85caa2731b2c2d49138a7530b0497c53a78a424e528aed15d0ded4e963ce830aa747168c329861aa74314946284b5f8a322d7a1fec3fd09b14e7e17786d7065d4e7636185af26494e6e2928b92a733046406b53978a3e2cca9cac9e50a3227129c9c4890ae94e262d1864725710086044802126f514369c485190a4a14329c8c54718814e3e8a28380a7134e3c28f9388a71f30ac2898c4ea71b10342fd538b811200ac99253898a0e31fa286c50d18692dbe36886d70da62dba9c3c39f026a0d1a9c2c48926d54e0e2d186470c354e062fe85f7045a19da56ccad915de15545714ad98ab2155c56c537fa64a06340c8801d0372401a9bec54f0a8e2ada9bdc383070a022c8a253798112022c1c2500181560714800537782fa4c929bac52b26e7144c4e55145860a45129b8c6d70daa2c429b7c1c5031d035e0c6819101ae07129b6c2c10759401615182688213042480281b0a6d70f5c22b53698da23fb29b3c6491d994c0e2a284892606115a9b2c6cb060a16bc36353638b46194c897917aa6c306e41e3535f8dda08bc2d485f8a6bb18f488452958dda4a5290ad2150e2123d62ae88f4a6b72e0c160861526ad4d66324883d107620547be861d0a623b329abd15b10b14d5632786090d0d4d4e2fe85f9091e10329a8d2510722485298dc2572635449611d85fa8b4b192436e88590f7a20f4421883b072e0e6440a87311efa187430c86890d0e44942d280d101594d3e2ae870ea69b152c51d4b4d969a152c5905229a4521e6a9a5c6490c321a9c388529b873e449c377929aa0db04048364fe983da4ce426b8fe8a6930b0424e861511354d1e625855118054d162a38c3ea53b449c1cf929ca68707b4307933b8da24cea9a0c7ab0fd54cfe30a861319b52dd636886d716e94cf616081ed1b7d4cee42c8e779f1220f43568e76a67307b430791711cd24cde3559104a66b1e6441e53338266140a64ecc9d2663153c2a38bf6993b32742a58c02a65f211c7ba532d8c8a1a72932c55724c94cae1c8903697f72fec2a58547180d2fee650854f17f516d637685b50d8d4ca62ae855718fd4c9e0ed838084631b0435e8230a5b34b64992c38707060ab413453238a8e153c5fe532185de3fb298fcc090a96328a98ec6130a4a4c4c2e142318462180298dc38b07094c6621b8431084a3cc298bc55d18f54c563618380a6273e1c37a53118b5e07fc2e5530f8c7a4742986c6eb0d8d4c2e95985c4a61346ac188530787224c142c2857b075e484c7ec530587223dd4931883b0afe3df47ec53038c7a492a980c65308b23fec8bd52ff8d920bfc37486c6a29b453413452fd9662151c59952fb9636152c59852f98e5e1bda97bcb9124ab152c5be51d9874e0e0280fd1d9203e495297acc3d0a962f5a979cc4525e3152c5ef52ef98764bb62a58bd4a4ab49548ec92e4a5d70bfc1c452e9872236fa8b7d16f23b94b9e2a58bdca5cb4b942a5854717a54b965e8854f18714b8e56492e18a962aca96fc4591ff64b4296ec4b118ed4b6e2a4855117e54b362a892cca5b31afc2fb52d78a9215445fb514d8b5e4532966c549147149568ec92cd203f407c92a52cf8a924b3a96ac05b07fd4b4e2a4855117f94b4632986d90e1d436e17787a721b54a36117928ca59f154455b52cda3b22fc2965c5490a9a2b925f8c5490aa215345f852c98aa23022963c54915dd4b1635986b50bed47668ec863f257d4b0e2a88a8ca583156438752bf83ba36aa95ec55115754aee2a88ac4a5731014306851325721be23e2c7c510754ae6421880b0bc9432e0d390caa06716743699032a56f0bbc3708756a56b0b941e152938c8a4a4a959d1a90621411682286a4a563485492852af8dce3f7a956c4c1239d4aae2cf82ef0dba36ec3d787a9100a1d5c26685c4816f03a405b52a983da49b69368f74a54f07b481dc2ef20761be2952c54d17694a8e37c883d10021eac2e284d706214a862a68af0a53f1c5c8f1529d83b6247294dc1db06b6247294cc51f1ee94136173904ca52f184c8ef4af395ea194c5795295845e1f7293ec6d324f947668ec8daaa5270adc34f52758c8a49428fdc1ed1b770bbc1854db587c647ea22cc5a30ca618620f9c78103e507766da8dbb1b92076c04684590302459c0c780bb089e3eb42a081911f8a077435e811923f205a40da9292a3b349d48ec871f252147666e48dbb1b6a076c04684590302459c0c780bb089e3eb42a081911f8a077435e811923f24762949c34d074d4a460c0870b0d6e1502947c2ff073e0e0a946c6ed12394a2e0db81189b6b) (ReplayFast.packedGroup 6 0x41040c09393251e3ef41c18387095e4f5452d850f0a3649cc5978c3103da167c6d84a5ba7260e2c2579331283a296c85dd03721762152a0ec25707160604947859f22ea436c8e9860f27da2882998d393095e1b440f6854d0a9e2f640c0928f0b3e3e1c86d860f27da2cea98ec6f922eb20f441d88151efa42d47f784470aa6150a2bdc57b180e41049ad919526fa4fe40f686d122ea4cc22bdd35b283a15ec5f84fe78a1e146c614457b980e06041c1838b0af6153493986d11fce2912939c50f0a3629122bdc1810da207b42a6931d0a1e16142bd9273171d4c768368b9922eb167c98e506da2ea41b42ff541da0824f52a0cd3f903da1534a1392fd172215ec9fb53a58302444a882d1050b8937460f682ef1ba146560c0919526494e4617793a4a083153482053878daa1b5c5a0530b83fa082c01a5041a83a4cc4985941d180e4d6c9c890410a525062820d38726fe26e44c285571f760d9c0f18fbd063646940c287ff21ba3df482089c2a8331b44a0c5391a70e4dfc3078fbb06ce078c7de831b030a437459d89c31f164e4441e54099f7a061418d530ba83a4cc4a0e8c0726b61b44a048dd30a8e2e444dc81ad0a521be441e883b108e20547be87d126c60ebc61e838b0dda4c2aa04d4270a52151ca0454278a8e4fec9828b90a83b5074a12c18128473ef47d8942186aa444aa0fca6d0966284486d8a24a7db076c17293ed049950667c381e31f75505e1d382b5056217ea9adc54d26b54f2e0c09416a6b7153c5ef52d9a4ee4b62603d41906ca301c9e55195830200cc8b384c10ade4d6a8c3c37321b9056e0c086c50d7e0bfc183939321be15148ca856f279e02bc0ad9186a7771bbc9dd541d85f2060443983871f7a4fb47d8538785f24dfc9bb9386a837130c2d9930ca83315349e5513b898644eaa0bcfbd282b0d547d85387a24e0e7c1a981db264e1bbc9c354138c9241047fd861aa7970d949e58c4e97ff2ffc62353e58a9a4f92a08c54b1821503e9de89d8a81b183c9d4540b8966436a3e9c7d30e851a5e402869685231f6c96440ad852202b2a04d3bd13714c2e1aa9326a1b71b5c86d52a3a5461344269930a9f0f1bd47c391a4a80f148c28489caa72320049c8860f234a4d128dcc54f13452ffe2a88bfe904746e441152b1872219249585341861a4d04275540181521f842b2532785fe4c9c48e4db185de36c29bbc02f26ed0d961b28bf0a44b157470150198a922e4a6e8c6e3203236ea1b2c6c903020d9437391670982460c2b7906305fe0c1c9128dd1280148968b386c9098206043739183060e0bfc2b79063232a4f3c057940122ce15bc26081810dce056e93b845709fe007c428900702b6063a8c3c1c515710d968c38364999348946648cd0a80b0bbc083830ca30f06049c986bd0d8a0e0c1c393ed230d500e2a68c68a80304cc373927709fd471e1ba91c6a7ff152461b470186f21c023b0c6110ec14ff62ab855918e94fee2a692fca7f3153452353f79c063f4c6dd53f58db61b7454853a583da4e924e4c5570ab2272283ed07d2593167c30d522983da48a413c479f83da09e43cf91a486cb06049c986bd0d8a13249928387259200740ed837110a207742ba911301620d94803834d23f2063a8c1d183264907760c081dd0a854e4e0c090df27261512964c1811f7a4b247d88359222520260f68e6904f21e7e3cf8808a7e732a42a48c56a7e307b48e2482d905a1a329f5c2c11ede4fac1d651299fae44a418652c9a5924c929f7c54d02d24f962a78bd481af060406b5389966a26f40918c2c9e6f190c3854e39803a00bc9f24d9787de3ce479b84631c712ae60c6818f00a204620b4c16917e22ae49c48d9715954e260b4938927a94f3604d9051031d2ae62a6938902d22ae29c4cd9717e13f1636a93889b2f0be40c08fbd063e044c7d88387264a21cc9f68d971f8a444c0e293cd26df02c42ba4d978a8637246cb936e9f033e0437c53ed83020ed484e80b11b2e418c6d653eb8e621f329f4c38b04ae37e29f3c2f9277b0db488e4f8385f23e0a9bfc36922394afe10685cc9813130c36343778c924d5a10bc117042e0c7a0b4c309181205a45f88181257e0ddc992937f003a00bc9de811886ef060436286bf060e15148c3848906ee115c00f93e5823221429e3c37521b94ef61bb8fa2a75731041608a46a73b21449ccc055032105a69e38bf1030205a488986bf277a1c1c7e5416983024f1c95f939d05fe1ba497f93252756132400e87071f8a4e6442881690dfd4f8e3249250a7c30d8c38053dfa14e17f2889c38722260e0a9eec2c10d114b2600e802f273131469648c50a7b70afc15c80a8a77b4e749de53d9989a30162a88c049993191c66453d78c9e1a22897c2a307011c564128823102a3df438787150d4e44ba9a5c825104620547be861d225a4d2a1fec3e907f94f1e9e38c0927ab15349ea4fc5831e427404380af01623f148498dc920c54f562a78ab2a78f30249a4cacb1573154455c4c0998124c0e9e893c6a083192436e870e98132fc49a492bf0aa64c0c6048181251e15342a78bd917be2f6c58d936705de214c42a87ab107e0c347c581012082268a604d3d517e206049a4928f260615446018c0516420bbc36b92bf1812154c3248ecd10a621543d5883f061a134c37c53d597e24c0c6258c4d257e)) (q (ReplayFast.packedGroup 6 0x1cbe1c8872ea2db19248b0d15b23a51c565c88b9b173e1c5430786d10c92474c7c3868922bf09b49ac472f8e5e3dd2898c81f065942de67982c1179505a600b8169216e44c48af8a631f9b06f438e81811f9a42728afd03b14c544c60b490b70d72190c3858a63002e1c8417f86c50302437c2a2856b0b1a023422b818f279e007c882c0af200d42de35f913d002d40ee17f82f9060e1b1400b818121be15142b5808d279e115c057801f213a4a2c428501d8aa22b427f5d2cf25c53f9e00c8119234d39be323917e82d305a4737801714c63de62b491669cdf44fc00b4e39900248c23b0c3f30ec12dd69bb8017264a063c0c8801d2515077e36e839116e905a60b481df1ba206045314dd1802e1c840de9325031e0074489c09b0b31077e53181812226005c489871d2796009600b8181264a00741c18387055a00949c581de9227244c6e88551183d37460c08913070e095c1c1838b22da374483e85510db62fb26e8c64917c31544611491394c6319c6378c350db6244c9c5801703020e0c99283870716007412b82ad20fa1924635871d2846077e71c81dd036e4f342cc4169802e49643218169037a4f1a0b4c16903be06045b0c35906e315248b0435997ee154461f416983be060400b92590c860d640b48fe70a924a7c25a859f0a962c6c51a8dd1156505a65f0859f002e1c640b491e3096215449678a391ba22c7a0b4c0170e322b248f1816886b3077c0c0937706e204d41ac8e6f16c23de47f3c5491f13152c5e74f798a9212d42ae854b1636268c9fc8b7c96c32d845f0cc290aa22f825b0c3711ef215444d38b1f02460fe41f98b609ef30dc459889b902462f441fc83f116c139be0ef8c0783022eee96992f286b3005c38c913083bf005c7de9325070e444c0ef92ff1ef238e41ac831896eb192416092148e2b192438a853126952d861b78e6e969b0e4441c925095e71b9489e4a6f816215da531ca630a924b9a531d15f1885169624f90b682d330fc5238b3117a207b417783f12209056e25984b51869005e00b816917fe4fbc00bc15b002e4d1a187c59f21b6183c3ad85370b49005e5f88af314c6301c0ad801705fe0bb453781ed169a2ccc26884d3061d2d362cf86d71f1129be00b86c50302151422386bf21be154c603859f02b60bfc3618a1b14e61b5c8ea92df0c8a29bc93b85f694c7301c0ad801705fe2bcc5b0859f14c607b49368b4c94c7292450d940b14c52d865798c0702b6005c17f86c50302437c2a28553088e2d840f6926d16432ccc2a88b2096c3286c53986d720752bce0ad801705f22b2c9658c0702b6005c17c82ff152a1b5c57a859f060a1b0c362818121be15142a9844723aa191496c8af28b8b2d4c9548a6882b7056c60385c50a364f122e2c01705fe301c0ad8b751fce153459c92a7149d0c3e0f6830f0b89056e0ad8bf0944b28642a48a1482b7005c5b091670aa6056c6038fe70a4a06043628545088e0bfc1768bbb036a063408091851fd628943ad901ca30b0bfc0f6926d1f1715342a78b1a977746142a68a55142a25945dd8f8aa30b07b42a6926d167e1b4481dcbbb0df13f9e00b82f927a92eee41e883b102a3df485a931b1fdd2d865b080170d8a4e4c603859f05fe2eec9398547256930e6a0f8a549777151c9c38fe720752d8600b82f90d8a4e4c9be415b82b6301c00b82ff16c24c8c2a3941896c3056c00b82f926f9056e00b82f902b51d7699b85c28af71bac36383658b661d7200bc57b268e2fc400b8365232a143200bcb61180e005c2bd8bbb18721b448c24c399872152c5e94bbba63e2d865dd9195272612bc603857b03024a3c1c3825707060e2c7de859f002e436c5b0917523a6183c9f68b5ca30b15248c24bbb97762fc28c2cc3914c640660f692a297770d9460380170af606048ca8383070e0e2c12b850d17761b4498e4bbb94e62eec64081ed0daa41b242fc7e91efa12d42ae84eb0e26046c42f40178af6005c9a348fd83020e0a00bc57b002e2b2c60394210a122b6c8ca92ca802f301c9fd857b26ee4e2ca10901926fe4dd48ca83670632078c00b91a50ffe3df43fe936311fa148c2a489d8a033508460393fb0af64ddc9c5918520320c6488e81e326ea005c8d287ff1efa1ff49b1854911f9005e9ba86cd0c0a23f4291801725fa278247ec6cd11fa312497ed41b2615406660393fb0af640648c24f898c263e2280cc52d0b3e1b449a683552032184c42c8f89107a20ec423854925fa20547be87d10722380c1d6853104da187a8c2d421180e15ec8c28319223a3ef40c09426a30b50843668c070af6461409e8113063e3ef40c0940ea30b4dd48c294279872148c4ec5185830213049d28383264a0e1c19e9184a8434fec6038bf1283b1b440c08383070e0e2c12b931ca7f74fec296931f8af64c7a9fdc57b15ea328c0c08fbd06323eeca1053f98db6048c701929b8fde13aa2bdc5470af546068c38a50a03b461c51047918b3e186485a825705360e041c5939f039a09643c887870e4e40740f886052241410612b88152591296e36891808d2f1a5c2e1457b980e14942bd8a5b2536301c9ad86d12082296ca0e919520764fe2414c29501a220a281dc1ed20764feaa0ed19526f94cc61ad8db094b715ec52d8bf0a56b291c50c8a570962436a6d8c71f2569296e603935b0da2) (ReplayFast.packedGroup 6 0x2a32951c0f5031d41ee24b907aa093025c0c74c8f8da6323a013c5ab0c76098c3178027209206041c282b5212541ee1f785191e71231683d8ecc804f16ac31d82630c5e18cc245808d0d9649cc01386bf25162314824c2630b5618ec319862f0916412422a4da9874202f2462d273030236a41c288c51f4d4a2e31d91e4804f02341c3838103020e8405e802708a949ce04b82df051148c6a048318a3db47b42908507132d47b65c7851513292e9e5d38b9c9e6f3cdc2848f370a46265a8f1c54b1345475e2a9859096eb2dd488a51d583da4c22836d06d0a12148c4e851978a2e270a79bcb8f0a2e2652679cf370a4233ca64acc6b13fe142c64a4ba7974e142c4d051758da245d28cac60f07221ef28c0c80123b945fe2958978a2eb13448b751638a3e14ac4b251618a3e14ac4e0515f8a3e14ac4db4fe780523f9a85bd0b70a12148c4b350b7948a145c4b2506d9862145c4e0503b8a3e40662898a449ffb147c2898c309ff3144c5c74fef8a3e144c6144fe98a42280a7e6c6eb0bf13cde61a8515138933ce28389d494bf294c52f850b12e1324e09984fe9873167c8eb4bb1883a055251fca3f0a9629a2575c6d10daa325a556c6d10dae2de2541c6050c1e2bfa540c64f1e35251e0c0854491a7152c5624897830a444a42fc1930f3f036c83347918c8649623adc71923c51cbe158824a8d2f06dc2cc45c587aa10422d2c49f0942459225ec59f0c310c3e1299173049907763038cea82d31b6c42f4025804a12f42e28025097a324c2d2830f03ba05a22d2cfcd002d12f60128fef061e005c012872102d22bac25e879f19e62a0229bcb6f0de90c3e2cf8017004a05a418782f905fe14dc7e685a50d2e2a0c61c46978a924b3c95486968b4b0c1c17c87211f9a06f433e82ff0b4a46041728ab906fa0f1a29bc017004a1c8418784bd8d723cda187c59f002e009439081bd02d2324c679830f0b8a1d6c61c86d10e5e1b442cf8a4710f621f45038a1521b612ec25e86f905ca20f441d83c7100220547be87b507161e4429b87128eb733cc00b85a50a921d6c368889720322a4a44bd2a9259d1d6e57792a916b1169639081bd0b4a1d6a2e2c0170e4206f42e245a591a62ec436891a30e4206f4954889705ca0f1c37c838b074220ec7be87130aa616947fe48d395ae4aa459f475b91a617161cf8ff8861f00946498cf3002e1c840de81691fde0c3c5568cf31fde0c3c00b8721037a15244a392a915da1d6c577430f8b3e17145238a5110f6281c50a830f187117162e28fe89fdf005c6e8c721037a2a7e1cf91ec8b8b171459d8a8f1ba22cfa2e2c6d725522b4c56b860f0b8a2a7a7f4cac9188231146e8c1ed0c1e1b447c34cf383023742649c017004a06f45758bcb86ce4372575c02515a3005c3908643232d2ab62a48a6b0eb629b24a3cb5516b21d6e307909522da0e2c4a345c5a2da457c7c341dd8b8a07742a4875a83bb1524568402583ba009417f82f902d240ec9678aad03da4b32556d26d0e2b152434bc551163d077601282ff05f205a40ee903b11a6291a0eec715145d00960ee8697155a2bac01292d695d7509496b4aad955a00948b14aada8462a1e0c091628d2f07740b48697150e0094966816903ba1a5c543802525a61b4480c92ce950f50942a4855117fa2a0e368872f8df220f440092968d2f07740b4872f004a28cc2cf816915061a5c9704a838b3e2b2434bc1ed0d2d234e56492a91661009600b871d00491cbe9c58a83284a1cbc54386cd0a964bcc46986d10df220f441d8355102a3df418c831b26c63c8497a85b30dda08bc9ef4a878b3e31145e886d1150e1be2397c59f15d61cbc50a8aad14691cbe3978bb18a962c6a397c59f1eea4bcc41e883b0e5e20547be8e030a6242d413686978c261a5a575c59f17a22cc4556cf75150f20f440091d695072e7c5be941d22fd2a062a485c58b8a2baa3cfcad10eb7293c9548b388e2b152c55981ed24da2c6a0eec16922c2077438a9185150e2ab454181ed0a924a8c3688cb88e2b07740b491610e2a1d6c540860f0f3e1bec2a4883d14da2054324909516eb44b4964479f8b3e183c3cf860f058245b4963475b8c1e1d6c5688a4f18d22c160f6933a8eb72c143ad8a54960b167c307875b0f3e2b5a38acbb10a922e6438a8a28955b152465a4a878a9229aa541c54915d92a062a48aeb1fd229a2519ca47145f152c51a479f83da1a5a0eed16102d2005c0c08f7907060e1c5ba838b04ae023c83681dd0f3e3f7441e91750f322c144948a808f3f2c245438cf3192e07b436a92a283bb005c0b4916103023de41c1838b070e095c5ba808f20da15443078a2f0f3e28cc8e9883b1efa3fbc2a981dc94672a0c85b8c930daa4be23cfc60f03020e0c1c59095148606041c382570f3e2b12517c60f14662ab45e58a2f12524cd48e94a338c1e4254558879f146541b68ca923123aa31b4528906d15a548c65688a4f18d241b60f686d120d94756307909515ae1e7c52a519595462e6c5cc8a290c1e1e7a8b0c169284a46542a492d30aa22ec45fc8a3917ee183c32482c122c1465697992f722c61d6c8c2cc410a962f6a3adc60f23a6210c398883d102a167c3ad86490d12186429893aaa2ff152c5c85041a6160c627fac39107592ec65d98baf176219243078ff523a60e2c41e90410701)))) (q (q (q (ReplayFast.packedGroup 6 0x30d2a47c4d30d96184c616548d8a462732a45c2af050d4ad6336939a838307042cc49c993924ad44f354898dda0d42a43c63b0b6218ba8aec5a30c8e18248ae50bd86ea42f2944c257251152161f1853b08b9520e42186f6a90307b43ae547f84be0e1aa3ec2090c82172a9bed37d006939be3058e6ea8f70e1c18a8307023151e61d58821852a2082a3bc5571d994a6e36d929b0e2551d625886db206e1564282929a821303a40cb8108a8e71b448b75471a52e147c989546f8c92186aa36c4911cd5442e2d8910a9e0f180c783546b81160abc9cd5469a052280a646cc8d13ee142c63054678902104aa32c35b045e0932a31c3f10b811fb63dc87ed0662518635784eca8bf484c8e551598b2203942ca433f847e0cfa7b3d1590d1939ae15a86769bab3d9c0a881451ce1369e6d38151028a39aa6d3cda7028e37529b5c0ef02511cfe01b873ea697039c2534e4588fe4daa6cec4470a7d0d0e722934b1b390cfe1a1833f078151760e4826d0f1d01ae14c806aa8b719042e453e18dd24f82a2cc63b24b1515e38c8598a8ab03ec09a545381ba071220ac48707ba1052a28c63d21e9503e31c940e81730184031833280d701ac05c544fa406092aa26c63f050d1c9e3b28727096e3982a25c3731b6151260798136a207041c88152878ad64a1c29f537b8a82151424483d71b524dea73bc12f02ed1d7673b86a70eb939de73b86f6a88f0acc0e95445837a0deaa21c1b5230d5106a1d8a731fe150fe33585f8a87b153451a50bb8a1e42ea918c2f9246150ee2d984090bf91c3e36986530e1d462e36085410a8a0f949e150b7a3161c4a4b4d0b712d2146c4b24a7194a629c428e8970a16f14a42918a4894bf42dc52f47758aca05ec3ba87f0a39312641f8868723921702a1cc64922de12f422f8686a86f193c72a91c9247950d611794338dda50c62d885f8a5074a0c333862c905311d40d28828a85f202c42b542d88a614faa15d39b078d40a683a90291ca950a61ae81b507810d4e1a98fe2a13f0d4c84f53df8b3e201440893df0b85509e32492f3078e0adc9ab542585c21c7c1e35235a46a1862a11c05b1b4120d636e8834a8432ed42a68b949f8f1b747e38fd8a83f4144a0ec48109f1506e132825d002d404e04480e520250656075819502f550663148fb89c8b052c0a28e44a81f16ac3174ef99d820ca477c540b8b62431aa04c1810d8a0e0a9f7d3ef06a14fee10f85e6a7df0e2c52d5159a2b21bda9f6c13f075d37060a0813f1b814f7e96481e304ae0a1a9e7c63f0e3e0b8434e53cda18e098c98a50c78c76431a9e5c13f2795442e31b910aa087190482145af8c8216ba8fcc0f323f14f2e0cb8e60a78f199422b4fdb809a3f6a16fd0f3002d0b4616f82d101794efe025807aa757424434e53a781c2129a593cb390aa22c9a9d0c05907f54e6e0729030a72f09741c250cfa19e1bda9cac12f02e94e4e28f85251895213e42791d2a3d7025c8f54f178ca63c5a9c6c089011a1512621ced11bda310c702538b826213fc75584fca70f0b9c126537d94e64b629bbc33d0d8d4dd6044808d20c638a2096c12d069943be205866b24f10086044808b0166424c01050a58c7a1b2c877820905ba17442e5828d0d861aec852535b8b524d66376822f26a54c7e98f8b810aa22e4246fc5490aa2237a9a6c5d10b9616b41fd534b829604fc6d3473b8eea1cea9a3c1bd032527662a9859487630ec44ec533ba16202f299bc6ed0bf943be365863d21e6005c2d5910721de251c5f84f2b9e562d7a2d7c5af0402172a994c193031e03d44174ca180b2046263bd32918ee328299ac03502fa4dea647c2ff1fe130263778c0890d321a464753238a522f4a7fcc51f1ff1445e2b49116a63f152492a531d95461544550510b8cca18ba7acc6eb22153cfe31e85ca9e3b3cfc78e4c51a6b631426d0c08d1b413d5e0be810f03213c9e7ab8f590e1a3c9a7a1c54d0a9e2df279fcf3f0e1a3d0a98dc6bd277d4c262fd8fcd1f55479e26091e6a5ff3f349c652fd85460aa431752f387161ef296ec05b0b913a3e0208e8e9c9b0be418d4e4781f604ca6d7c2f926fd36861eb80348f8736bc7268e471b41198633087f90f85398607481289b5f36f46d7814b1cc136f609f81411b7943c609a834c9e5714949cb47ad8f5a0c2a33dc2b50cf53aae246840e8e833aac7028ef11d221d0476c4eef8dba43c21a7c34f068d3aa67548f2b07563bba621c41b1bed05fe264817f18864f0c2a24c438a7e150422b817f1f59056e0ad92dd188520d66dd883521e14b2e35292cb0d39466636891991fb94b8e15285f882f305e40b752e18a4a4dd296fc34d01ff03fc3634ddb884210ec6ed52d98dde442a969c5cb0d8616b42d7831f1f03043c01a42fb85f60bf401a4a7386023e02530ca7314da155453052cd9eca3cb43868f62a59712142524f81860600d279bc6d11f010cd6368833498ef156463b4527a74e4e542938c4e974f3cdc5d344c58dde131418186c69fcb12d42ae8fe49dc73b8c28f93a09fe31bbc7f852c7825e0d1a5dcc11306412d7e5af8b3c8a334b1c5ce851917714b1e28f939a9dc731bc28c8cd293b32e7c2a48bb2887f126421f49cb9df23b8c1d58ea2939327244ec855d13954ad64ee855513ad4aa63dc885481ef03dc07c86c6836706cc05e52a78722) (ReplayFast.packedGroup 6 0x384470b83ab295a51747064e1f9c4210dc70f4e1581ce40c2707ce151c1d52ae19482208b6b17bc2fa86c684630c0411885b49c3752ac70d5031855240c2a5cc01f00f5032e06680cb1c1638646ca54af887a387a70ac2411c29386670c94af009e037403d4e199c4238642188e1e81ff03f407f40118022004c0948767044552de02783faa96b04a40078222a967429c7c6514187b64502a58c00f044152be0b68e149c27384c1248e14a90b098c80f84892909381e0418e06a95b091c70a50898cbe422411154ab9c3e109471054a7812e064aa52d4a51bda108c79c54a5882e10746ff45278a4e26ee28f852b0a4a26ea751c5230a52311a72fc63f05ba4e520e9c1d304a936e67518db90292397a721cf7516d529c60a4814f02a2390a4b4c96914e100b6016828a9aa335442ed85dd1b1135466a885d91a95527e02a94aca8634114210843b1a092a56332943094372a5450d81ed16b513d638b84f51f9546fe2a68cc29f3f15cc9ba80bc9daf03849df44f589ea001438b86bb237e3b5c85c863725fa19a434e4ed78dce3b5a27ac7170c6e1a6c3328f9f226613d47e54f9f8c6e1c5c352880f04923e7a8cec42d1e91441e88383f891f708bc1294021810e0224010818e8713023404580890712237e362854491af46740458819002e1b0c88591b4805b0064015949e8043008446f88fb0a96235a010c02d00324dd40de8020a8bf517c70154a3810e022c420549f85ba08629bac0b526e9524616e869ca11f423c318548f805a006401052b7896a4ada6fec5dd1bf9522e31e86cb05bd4bae059808b01124bac8939092a36b02d4059808d011646d2a38c22f0bfa1b0c1a450ff8116022487f5445840a2ee2a0fc63f2211507698991dca7a3184ca3841838b5600c41318307218e42041c3848b030611529d5c08b011a42029cac205050d472630891c8a3731c142cc518787ea4772822cd0b208a363a8bbc2b50c5d34b66968ad4a09703748b950458846361a541ca8315ee182457c502d8d961b34309860d15ed34b61fa8ac299fb411c2fc41cf838e073c1854cfb8dae40b46dd4c4f8d5a0c2a415c181251d01a6269806882e311fc253406982e201a48dc81710a521b249e8817182e201a43648c4f0a5626ea0b8c06902e220ac36589bd13460fe41f88d7e905701a40b881010d72050c0a6814f1056480c6808cfd19f641140c3833b070520ae36486cd268e064441583231a5920ae6b78d0b0492091c1208d611a8a347c4158d4e9a5b0dec7238d2ca08b1b243668d01288a33f2801c2b527353fce0de85949f53098c8934d8da8c6268a0dfd0030b8102de1fc8d7e80d305c40df807700d252b436583ff07ae35bc09e824902da09040b28d871b1a358469c8d4f1a66021423b8293016d01a60df807900d205c46bf84190856361c8bb8d8e837f06fc28c81711e5710cc6bf4ed58526088a753c3f91af135ce1fc8d649abb134c623478b8b3a4ada0dfc1711a15058e071828c80d33574034878b02c605c40df86b90e0a1c2440c83811ae615b405e904b1fe535ce3828ea69abb1e2c0b186b907061c140db81810b2a166424f85769a6b1c14384869c8f1701b40028171037e1c14384878b1f4e1a6c382870927551e2e0b18171037e1c1438485950b22127c05e8e85056a1a7228cc6cb07f1058e0b8816283831b5c86741638d9214340df810102c6461c69c8519234e07040348d2f1a6a02f20e0c7050e120b546b0869d075607020b1c13d02021c1438491a71a5e1cb416a81630d3a058415782b3056a34cc6ad8d4f1daa35da396c0690d661adca0f80bc82c704f4382870905aa1a7415782b3056a356c6a782531aee3b540b18d3283830ad46bb41bf837e1c1425081c0837f1b2408080790a1a1cb479581bf0a323b8c8a183911aed06fe0df91868e5b0d849ca4171a91e1e2c0b8872c9a6b01a435986b7294a5072697c7050e121a6c82280690d661adc7d480bd0ed3123c27c472d8d96147c3098525188d05c6a45948f293e109421b843d086252ac36586b30d6e0fe46bc8d6502e2162c0b184fc82e30d841b9867d02021c1438485951a6a13dc0b88d2f04924f2c34e8d5d0ed220dc39682cd1ae5522ea47878b0d962d7e28f94a28f17527c03486cb0e0a1b243849491084a10dc21e843129561e2c293849f09420fe46bc8d0300f6480c00f90a116be4ad4a5380bc96bf04040c9478ba9561e2ca458b5ea9571b2c6bd8d071b0652a6027884896bf524403481010d661c1436487090d6e52a403b94ab295a52c4a5784fd02e634bc1b0824104922d7c6a4869d06523e9c6b954b182da3592a57c1651ac952b63658848a9571acc35b84ff02ca359aa54c0690e0a1c246818d0509023e5c05e866d294f0b5434e548b8d9601e41fc8d028f171e2c03c84a11a0d1e2ea4880690e0a1c243c5949102021b2c24f83f91af2340c03487050e1206dc2ca8193017a13dc82b82d502e61a74123948aa94b1c1438484831f51527ea5284d30d961b24a4f54a58d96134c309861518ad528e29594a18c2626f2a4fcc590c2231aaa4ec60913d9526e6248529137d25fe4bf81ed13dd278628d852313c1526662c8c6b0c063182a4bc54f17ad5256304860f18a5524e62b860518bd524608091a680db1ae440c40698d661adc034806d09fd523e364948f09a6)) (q (ReplayFast.packedGroup 6 0x130427e449b8c9e126a732cf7d22f5393e7278dc11cc94c8e2919322a963191415b869c81fb03f409d54ab896a15742744b4b8dae1b445a54cbb98ee32eaa17c6d9285d529614e94aaa5831b6c96052838c6e4a0a0bfc02f02fd4c6e360931a804b16f40124c8f8d6a323a7f9c7211fe551362bc817489f71bac27d4e0d81ce383246bd1a311ad51161b69444a8770b84a26541982c2514aa03c6eb28754266245941890d31bc44344fdb8c724262033c0671fb54b7e18192dea5731b5495c53c78cd64f1a0bfc01b02fd4c6e263931a909b006c4264dbd828636f2434c6d110d133ce8af8cf2a6d7146ca0346918d22398266bc62d0c66123c66b41d383a6094a798c19d26d53bae0b58ed6824f1d943c394b1024d37de1578629218537d60a38eea8cc7069438686629bd337a4a528427083e10646f54de99bee37a4219842b1be937a679884391bd137de6fb8f32991f1aec3618c8ea98719149af54c18f720cba6d8d3cf1b620c728dbc6cb236d17de2d4920d0bee0acca6051238e42448c872515ba2b61bdaa60c4910ced52fe32787bc9e93105c7a454bda0464ca29f5c61127d552ee0f98746a95f193c36c925ea9370de43814dcb8d96372a80ec63f23c92afe80e8abe9e93167430385e49bef37dc7a44e078e3e381a675d159094e164211ac2351eda0e02673cce719d6194c6784ce78c92193c673549199de33dc3238cf4a85f168c32985e6a7e3066c0cc884ea6774cec22880bca70f060442850dd803e3e326d8c4851b624374072884aa6e730dc29189d69c73192471c91dca5b318cc31682af0cf1497e4118686a2bf144c8af525781c60712649c4ff01e6324a929c64f20ea50bc2f351e182460cca8e2c26703c146ce0c09324846b0ac411a41cd8e3646ca035c1cd00d546ce1b583190d7e1bfa8a8c1e320653f567ea832e989f07b440087ab189e170a875c59b0d4e46cc317508b869217e2817cc0f0aa2315a7f8c3f307e22f6a349c19703611a3e349868f0e153f4e38b94909cf7389473d43ff80b249841ff4fc1a14e10327c2c117021e0d92769c64925913a1623f845499a711e48a84cb7831e01440c64ca380ae014c0c840f981f2495a622c3611889327e31d9118991f429c20842038992131c1014c798e3a4442622c22f191d2ff663b8cd290c7218c0ee86130c1a33520eec86319be16f443181dc97730db45dc49dda1ae173249ec63b04c60a2a24dc49b0d0d24e640087ab23c2170a403ccad24be329a108c11704211f5e31f820724a5110608b8d94881336ec7e9925086af1994a05431d8e3e18fc17086a4852319a4845417785f60c7a08ac2f706ae045418e417585221b5436986d70da21b3c49c8ca318f22d64659893d08822774097822f1f0a0d8487084ff1fe20d1c2b6840914e601dc0ba81771d0a092a220c8070da2110465686a70c261f5c76944fb8b6610242fb417580ae01340ba44418da21b5c5ac86d326be32ca148c6d50da61b5c36886cf0c8a24e463c8b59196624f427d84410cca32dc14886cb0b524ec4987805b045e07fca1d937c85231b445778cad0c261b4435593f114da0b7431f8bfd07e20a4412b91c503c60a1a220c6d1197213ec57786d716b21aac30a844106c2277440386fb107a1eac18681071889201e368852318891f5e1f98c4488831b4465c86d319661b5c5ac822f0daa31e432286cf088217f4a3886c10b6251b48e744418da21b4c65986d716b208bc30a8c9f195a1a9c2018c450a3e0fcc2e0880710021f5c4128441247a01bc8174c9f8da21b4c65986d716b208bc49e86d518f224e436785a92876327c539820f04a2013c2e64c9f8da21b5463c86d716b23fc44ee852b1e2913ee36886d716b20bdc27d8c9f1972183c65683552199327e368893d0da632cc36b8b590daa31e449c86cf0cda19ac1aa8c9e89f71b5c3688b5906aa1b443698cb309f632e4335866d0dae2d6449e86d518f224e43678c9f85ee08bc1a6943b02621a64985938689f71b5c3688b5905ee1b3449e86d319661b5463c893909f616c460492d9193e4c2c7d84c9f8dae1b441aa8b5889f719f436b86d116b224f43698cb30daa31e449c913709f61b444ee852b0da632cc36b8b590c8a1bec42187310d120d5415b822f061d13ee17b812f06ae3fc487585f31f4e13ea615c205282908461088d948a3b15445fa45118a2214742918529185527864f0949a992f023424480bc98ff1c1c1e1451d8a2231fc288851d186927962aa8c9693ab327c9fe8cb88a0b3f044f289c50a0a27527e0d3730a363f02a56c9a31352146c4d9545d880a17aa872c72121c9381e17083c29bef52942178df69bab18fc25342998532381a6dccdd51b7140c6323860b0d0d388e32085ce9c431914a074e1f9db20ca47484e1d819a1e8270dc33109be3f6270cc5511595385e1779103107a3dea709c63b04c618ca1dbc33d076e0e9a1a4c6c30d760d22708c64104123c8a15ac0cd0569383e1ea93a09c1b0aa434a82ea9c1719cc33c848b0c65365617c831e859b0f5420640cb9c42032ca578d94856b0a5c3a740cb9c2652b415a8e230042019c70f8e1d01c2386c24080bd1c1a383c7108681051e032c70c8e0b0bb6071c1118fb70f0e09b43d28e11059a0ab470b42b58042019c70f8e1d01c2386c24080bd0196386470582af056a) (ReplayFast.packedGroup 6 0xe8c11983030781422e28b850913790c0e37682a70552422a096c303025940be30a902eaac70d7489155618aa226aaaafcc710a962f92aaec55117093c8617f8f210705556e9408ab89fc715446094bffa7ca2ffa790d45506a104d63768dd305ee008e0108fe300460d54a0a822f1e420d34a038134aab3153c607555787164882aaac54f17c93dce7b983acaaa71a041d65551873e0d6c946484d9f62082c61586cd05fe0084376822f069a21348208365214e4cda84fc2f706a6427c079834caa9f4cdc8539358aa9b4b7c878411584160452aa5c615197d55262ac850f0669427e985909e9f770d9c72682f91f7607f410586cd1f0a4c3607c930ca8df095ca375547898615ea9f4c83b1efa20f440a8ed327d24452aa2d0392a870e2ca7e554186e6448aa9fc64323c954f61b991baaa770e2ca7752f38c8a4bcaa9cd0df2a6f1b1488955359fa22afa084c13f021154ce0c082f9222505e617e817890630b94418869ea1eb199487a54c58ad25312a98ccb7013554be229862c82f306dc0c9867520ae05e239bc7370f5154b652d85532202498aa95c5950ad24c7aa94c7ab23f5549e0cd847d0cb206aca92c549280140e63909038a3771c848dd51c186ce51148e0820505b2545c08b82550e0e47ac03d5123837a468c8918ff2a9fb53f4919552385823fd2a90c66f0ce202f2900c66f2402121c859551daa3a42caa71c3731b613a7e16782db01790ace05782b300f6093a6d3cda71d3d4d063719340a41308a4904504f85c6413a002c00529c536160028d8495b7001456d44ff800a13fa73dc0051cf538960028e248a230014288533f800a4cfaa64c005299118d60028634a6ef00149bb5491800a524266bc00519ad4cee002933aa00700148015123800a448a6d8c0051b614136002904c93bb00144ee4177800a05da101c0050405325e0028c9681f3001407c50d1800a43421b2c00506c915ee002857a9f0b00147c25441800a5102148c005052140560029014a28300148a05423800a508a70ac0051c29212e002884aa1af001486b4f9f800a3e7a90dc0052435413e002904ea56b001495a546b800a51aa9c7c005271d0b4600282d0a73700149cd537b800a4dea809c005202550ae002942aa66b001499a41b3800a06ca969c00525a536860028da09b5300146d442fb800a0bea2d2c0050b4929ce0028a72a61700149855145800a45128a4c0052291459600291649213001448450b9800a42e2828c00520a13c860028f209f4f00147d35091800a424282dc00520b5414e002905285af001416b40bd800a02f201ac0050069203640a880caa3f19d463c8024aa3b3eac300551b989e2092a8cc33b0271545e1b382d9040a545a7e9c63f1fa5545e8e0825502ce0f22a8ac59d037d4c5613193151c25544e3158386a81350244a35511a5fa0364175550f836e4842a86c82527b950b60028e25285a00d2a85cdad252218946d545f1800a17c2a84c2112a0541060029040aa0f025c4204e2184ae3882a82c63b0e15540e0028dab21be097c7124f81800a045c7c040ff81fe04d2737c5a31cdd54063908fc8a9ff183ca4041c38e42070c1e244018e3e1002812c721204953f62a98ff288db048c236534182460bbc9a054fb8e3a46daa7cc64727b953c630494f0a9ef0bbc36e839124a2214c42a8b4d0f561ee481e8330a9eb083445954f388c24432a78c6d30c8e456a77cc64124b139c677c8e70a9df0be447e54ed83c63ec2a75c6470d0d53a62ce86030b81539e28b8fdca9cb06e482454e38d8a3894a70c267070d4e6602c9398a6cb098c87483850d860bfc41b90c69e5f339c79747018dce1c0222fc64708be1a1a99fc6cb26ca486a011c03100463f8c790941499e3165483c4cdd8e121c1434d46858cfe1a147794ae5a67e33743088cf095b7022405e4ad995b22b6c57254df8e0a1642a6ec7050791536e667851f189953660279076a33b106c8ce4f4d9e823d3c20b8f5c9e273d347ad84211ec513fe37784ff1e261b142884b4b8daa2d2a9bec3f522e11446604937c8a0b14442824e898e0e166273dc6c71c4b13247124e27836e0632712c4c7006911b67128e7b1c4e11b474443b981c60ee417554a58dee20f440a915b04da186a8aec801102a477423291cca02f1b4c8ae473b9c26122c863419589421a82093c329202e0a5409387a48073065439d8038a62f18ec2dc82610c5d21061318840a32f1b0492392770a7d332e6648cca834314248cb412b83420ca409594a49b0b022c6c24af597ae0fcc6054adb95ea157456d51e9a62e330a22fc45f0c313dfe7ba8f7f24a142fe8f490bf27055336a668fa49ebf2b8c2848ad69693114403949879ebe2d244c88509130d2d26285852316913d7e4c28b2f0a2e2cf2776cf5f0d023bb2677ccef19ee180c6715491a28a444a9bbca7326ed29f653e8a850c0629e231ac0b508a2150c2a28fa70d8218d2039c56b0a8500e601c80c9029601ca255c0e709551a5e383869699cf339ca4854d784c6503a7f1c3551fc520e641c9074a9ab1afc36185f8a8c7181c2ce94629fab3f541d754d18b2216642a994d0a9a7122c22a54d1834e517a6ccc1471b3140fe1d7903f10b1533e3098baaa99b3aac78954cb90c63c52a64c1fb040e00d2a63c1a713b143561d787c90f961eac41f90d4a98b))) (q (q (ReplayFast.packedGroup 6 0x102c22b90ad00ce14ac28f91e31371031681780750e3a0084335866d018a42e405e81bb0b3103168178079045e501c03a81cf0c8a1c7403386f3018a0e2c388885b0fa2055e88083ae818b19b4335822f0dda00847e09489239e02f427c84a129be17b203ac06700f231144dd4067a05e01e411794070dda2a540338075018a17ec2058457215a055a062c06700ea40bc03c822f280e1bb454a80c502af533c2a481318c262e52062c66b08ae42b203ac9e70dda08bc03c902f00ea53542fd80c51f9a143c54a8547232e533a05fc613133101d6287902f00f23f7441d8f7d0c8a0cd4a3b8553299e1304335822f280e1bb454a802109fa41348df8a73067201d2033c067044e02fc81780791fba211c3e8822f29aa0a64098838b075a0adc34f83a50b4904c67ee88450ede1bb411794d50bf603142058fcd0d6a1b0438e80212912046c098857b209a164418084a11e3a33c40d38156853340bc03c8fdd108e1f4411785fb0816008414c838b075a0adc34f84a106770e9405e42998dda08bc03c902f188a53542fd80c508163f3435a86c10e3a501c54a8021291204c42bd904d06021a7422b8f1d0c7e3c9c2328025135502fe8178079045e17ec20594070dda2a5422b80be844f40bc0338079045e501c322866b0cda073c19a82258aa61c74010873c839f4f1c05fd0ad1775019e03c86ed045e02fca6a85fb13b2019c062c55309ee4fba033d02f00f208bc2fd840b1f9a1ad436094070dda008427e8131209a03141c5833b1ee6019c12640c5a05e008403c822f0bf6102c7e686c1188a413437684fd02620d94180811b1fba211c3e8883d0f561e642e983231e3a11741d58ecb1dce296c79b8fd7075e018c14f81cf044a033423e819b1f6e1e1c14c8227018a24a44a043ab9fba21143b783ab02af10d40ab445d88ba1534a50445d8c26277a1d5c1a707563aa43868ef2817f40bc03c822f00421914335866d13b23cdc19a8fdd07160e541c9883d0f564344a4480bd209a473c05f85530cd6501c3768a950ba6362c8df845d0e65473e36084f3266d362e2f691ce8e6735346c581cf010a1cca8dfc4c1255a17b438487050d4a49fc29f50d1a05e01e432283350aa63f06117940700421b1453980750672476a4ecd1bf0a9a38d2180c05b25c901d6336866b004202f4826807511f504563098ae680f340bc18080791ff240bc180807913ce045411789d9045e154c19a86450bf612347e049d99fba20ec5da86ed13b253542fc85fb02d21b047d5853f299d2766817871d004219ac336873da1a216ce25080bc80f31bc439e8cf3205e0c0408a86f3045e1bb40108361025a51c41c589d90b66216c3e883ad056e23ec03b807906ca4d6499b85f9080e19b405e45b38e3a1c4438986450aa617e42fd85910b663e324ecc51f1c691cf68178301022a1c74376822f13b219ac24f85f90bf61a7c3608fab091a0adc29f8597034e1cf436886d527fe51324ecd02f0602045438e80211f821914336890913b240bc18081151f821914010866d12124a3471a52a18aee165a946d02f0e3a493c4ecc9d906693f0611786ed29aa17e42fd86b51f81493e3098fe2a1e34aec56b4c7b9fc6316a578d3730a12145c4e343a3986e15445f74301845e1bb4010835b05ca36c4a3288fb009a0e8c180904b179608621d1c35b05ca23eca32804d045e1bb4010812d28e201e41b283a3287e02f2426c35510992b2e3098af089df184c56641b38c262bf208ac1b309de045409a8aca89df06cc08a84ef026a2b1a277c4ef0366045409a8ad6976b184c5d0450f8c262ed2277c22f0a1e13ba0d9c1b321e2493c946861318f54a363099554a49f4b8411784ef0c26045462344ef9fba20ec3f48f7d0da242ec9608559071613ba8dfc613198543c608a8e358c26316a640c61313e113be322924f29aa100ca44811b09dd06ce0d986132841279e3098bc4822b08bc376902f004204544f3835b05ca36c4a3288fb009a0c0409a8218860300bc18090f093cf279c30992a493cf279c64083550c264a82640c22f109a184caba49e7822a4dac11786ed205e279c7ee88470fa23204790838b066e3cdc1d68645056e17e42fd869f0d6a52ca640c11526d6279c7ee88470fa220f43d5822f0ba60c8c7608063039e08943c3928d07163dcc79b8a5b075e0eb4901847d0336031471a49e7a37e4dac2a689e728ea320208ac22f0dda40bc0108361025a51c408a83a305ca23ec03c8077017a0d94a1f41158c260452a38c361045e1bb401087dd28e25354247866d017a413403c88fa822b04541b0822f2ae606ccaba411586c208bc376812d004204520d9c6f10a1a40bc0d983611ad608bc376812d00420e2c7b9807706ca4d6499b82ff214d06ce1b0822f0dda00843ee947129aa123c33681b3209a272aabbc7a505953dce11788fb04a20adc0f18f72aaeb2bf457887ef15b955ce5da8ba10fde2f12663c54d198d55c6626854f17b5553e2a48cb0822b1b3417b811506ca553aab7cad32adb154456054758962041c36a805d107a1f8ca3a556ba1964842a3ad56b0bfd40be309902e8fdf12c42ac850f0dda13a43618349069a0e2c08d947489d31b4437693370bf2100c32284e90fde3b32ab5c5bf09b155a62b492aca957157436a8f7d0fd23b342ec94aaaacf0d6c17183c0aacb) (ReplayFast.packedGroup 6 0x13ba3b3c05d004a3f7441d87b50716296c2a98f370c8a1bac50d939f05de086c8cd85f902363e9216bc2d70c26147c2928517988e2f542a58f7918750b5e09e80c50ba6009428b838b00ba1d9c2778a5b0a92154c16b47678ece280228bc615004a145ca218af88a2f1854012813d07161b4426d805d0de2510c5728b6718ae0bbc28b40c591f6136c2e9805d0c262edc7ee80c510763df453984ef12fa2afc54b88a311422aa47bf92631c064c14a934a7380ba1b4450d82ef1fda29cc3b39263072204fc8cd4bb78a56147c4de40c580ba184c30a86d1018a15ce57c8b6718ae15cc4f64aeba072005a418c1bd002d031638f82e5004240e41e380c50d3e20c423f90b117e1286e368898b166a041c2a4854d0bfe2d3c7bc8a1a91f723ec375805d0c26185428f8431087a149459a8c57188e512c09883f917aa0e4477b8de302ca152ca628c3a91f704f426d85d300ba184c7ee883b108e3df43e888fb14021d9c2778abf11462284554926324a2380c7fa819b260a152432b8659019a50023b3cfdd10761ed47be883d0f56136c177926d061a29cc9288e031dde3efc0d18e610ece4812539cb950e7b005c7bc873c94032cd400b8f790a922d3a47dc37321ca005a348cf79002d15ce17791ac8a2f3fb48cd8f3714b6068c2a685490cae1a4227fc66b081617ea274c5510a96291a159d057032505a605882ea825b014c02b819281ff16a490683d526a5019e30a860d15fd017630a805d188a019c7eb80670ae60174622956c80bb185402e40778aa22f9a02ec077188a019c365802115d603fc2d58639116651f498881e3041e01740968c6d1866145ca7385ff1076040417f816918be52ac9c38c4082d31bb41178e7b02d23102096c1070a4617fa02ec0ff188a04b427f851f0c1a381c07f812d00ce22cc0f18077188a2bac4fa8c8b2ac601742ff884702021f446228bc70a920ce4658412d80ce3f6c2d580770dda08bc90683d526b103fe1598c4501fe04b403b8c5f18da319490f8c331ef6145c41d8f3729560e2c9108c40856703fc0968c45056613a43f7c551184913a6291810726d23f74176883d1076154440a8f7d26c6307207fc12d027a01dc62280670d961bb42d4822f26be483424780fe825b3114096807709d213fe3068c5e89d33114274860d19d913a662284e90a1247ba274c4e9188a19cc2a889b1183a0d8478b44e9988a0ace2a88c1682c3389429f412d80ee311403386cb00421bb42d4822f26be483489b848f017a39ac15482b3025a03fe17f80fe825b4d7c376822f241a123c2d4802106c204b4126834711f63dcc0b083d50b92129c74442b380ce4d7c15486450b5201dc6228f7705663134636954918650ace11782b313a6278c50084b10ab213a2159c22f06c20d1c47d81612aca272c5d28bb70fde2f3203bc07700ce311415984ff1dce29cc3048ea880ef019c27f8ee700ee3edc2b992ce9faf2b4c2b9c355041a3ec203bc067188a0acc27f8a730c123b9c03b85730a463aa22b9c07714e61824773806709fe311415985731d533edc97a457380ce13fc62282b30aa2152460d81070da23f749b485ff107a1abc0f187e309b20fa42e885cd0e0e1b042d68ea917e901de0338c45056613fc539860900ee15cc4df4a739dce019c62282b30c1a29ca7e0c2ff26c53ede85692772ad13c9e4e18551136129ce7bc8a729dcf311403382b31c0e18241d5c3ab044d381e6228c05aae215346024a73aa9e317a27fc6ef0d96008431c88b31fb636c498882ff228101de033807703fe083c0978c4505661b2c01089d905fe144203bc12f06c2019c62282b30dde1b2c0108a7313b217349d68e0700ee13fc8514a7380ce3b9c320801689ff29cc1ea84fe9dcf04bc03385cb188a2764159c6ef0d9600842d4822f26be4834a03840b098a3b9c7938f730c720acc33b4f73841e07fc01a42b385524edc18082b29e4f0084779cf232622083c01a4ee78dde08bc906840b26be00841b092c7288239ac10788b29d9b11646cec5531b393b2e2a491f09d5342b494384569c0f06dc73b4cc7998e317a07fc6ed1cd603fca444de78a4a536a6d8c6cb0b5613126c5c26905464022333c66723fd08ce376866d046617e2678c6ef27153116852806698030c5c9d085d0957b4f0c80f49e78e3e0e2c1d9932d1e6d277e6f38021279e0c748018e0693b316b4a66440185ca10024e7c54b187526ee605936318192136845948d18591cf62a48baa8e67154460d450f8a1e30bc28b89be8de70c4408083388ae715444d6450f8a4614244e740678c1a019c27cc61309ef314c250c5511815117655e8551159d0eae2a69496869b0b7439c4339aad6488216bd16715cd0a664ef851b1379089e6008551189108961cf933083b306d41e441cf8c1a336208ad1e91935031638f86450cd619b479b82d7017a0e2c9b04079816215ca03ad45510e5019e376902f004208bc03c9407188a019c1ad82e5213e36c412688fb009a29cc1a691cf209653740ec4067909a019c03a8acb0a9a13ba03ac07500ce40bc42681b31fba20ec7be80c50c8a19ac33682251d99031603c902f0dda08bc54a94070bf6102c22b90ad109a019c2778549022901d6033884d0a3e13ba033c079188a019c03a80bf0a4604c203ad02f00f2311403a86ed045e2a54a0380c50bf6)) (q (ReplayFast.packedGroup 6 0x49b43d5852b0f9231b497493f70812472c15f82b90336195c80645f7817e0314335861500ba2cec5698c05276e3c8c3838a010a2614ac61989c30dd606dc34b859527420f542fb4a0197b60bbc36b8fed0a960404620818127391d9e062866b0c2a2b4c02e8b3b0dae02fc3b381e31b761ecc4238a1b140249b250dd0f718991d9e5698b3b05de1b5c9db8f230e0e30143b38a018a56448c1b989c28ecf3fb4080876693cf4eb46ca82f908824c940c0930d030a166480d85948cd719ac05f820d017e03143358615276e4eb42a8854917f2060417c932492fb0d9c891493f87223fd4909911490bf0e4488a4697836e217c34b48e3892643b2335c8e30a3e1854062805d155a154400b893f2642041c4d881b70cd524fe02e8b2891c7031430a956c8ecf3f243cf93468e7b1544594466b8a922ab42a88b2917f24c8416bc101242106ce3d487b51f7d031685280bf818a017437880bf15ca184c30a81b319c2321462b8b6712a2253c16b826b0cd62f04336c3911efe279c52d466b96ce0b642a68cbf0e42545c57c8e172a7a27b216bc05d017e184c30a8ce116ce315c06281b305ae2f041c88a5b0a92154c6548dab21be076c98d42d780ba02fc309861516ce315c0628c8503662d2c16b89ed1c2e2be42a6836714010b5e02e86150c262d9c6d78af9264204042a48ca9036a484205fc0c5017e06ce30981ad8a26147c61641318b3254c40c740bf8c2602fc31f80c500ba06b40d98b351c6a30b409882dd07223dfc85d86450cda311a0d9c6131fc6031405f8613035a1cf431f826b0cfa01745a582dd0df220ec7be854d0aa22e147bf8e030c8a1a7438e8cbd128224fc4f341ad835a1c7c50d951705ad02fe01280c50ba619ac0d988e3017e3f8c71a40bf817e24144de8c55185a04c40918f7524c60e447bf919b14b620ec0cd81ab08fa196417a87b5226102fe00b871d07f202fc1c8952c817f01745da80bf170a048c1f781391cfd06ce9f381b282f30db436693bd022605e2335c1b309df2f2c1b392308367017406286f10cd606cc1bd84ef07f23bfa277c435083610b46ef8f051e1a038486e807a8367009433580c500ba2d2c2f784ef1c6a06cc9908101002e15240db9211195913be00b81b709de1be441d8f7d26420404908955f25b604c49128c3a8cd70084172871f002e1d9c57545ef89f62cd216bc05d190e38d40d98c811c2e2daa062c0c505ae17bc3099445176d17be16b86cd018a1bac02e80210cd617bc10286130c2a338431f897c8bdf184c16b80c504d6017437886150bde2b945b38951129e3dd441d8f7d23822f047bf8e0313cf196428145ef8cd60b5c36680c50dd6017401085ee92fb0b741469203049e08a417c8d9500a203e42da8c928bdf18fc17c820505ba397c6ca828d04be014490180f9261a093c2f78c928d3300847dd466d8e3a1a72335c0c5288a0b5a281cf75108e1f447bf847d24c63fd40cd8e1c85af0b5c2818e3503663204309805d16d615ce36b82ef235d140e16b8b5f0da20b5c062805d0c26140c30a85728be70fbc60745038a0617cc7ee883d0f5620ec3da89bd159a06b42d981308be7140c16e863f0cfa06b42f98aa91efe191434e871d260a2b2a2f9cfdd108e1f4441d87b51efa20f43d5826b09b65574701940516b5140e02e82dd0c7e1b4437586f100422a5c4c58b35020e15242ff8b4f03c61304143828d04ba480c12a824f06f6279c9e7831d284a19ac2f980db0d32414428145b39fa23bbc09f926285af25f406282d70c2616cc30a851f18ad16ce309863f05ba008428f8525188e1c7434e86a50cd619b42d94a1b8042538a16bc13d018a09ac26d861305ae238c7ee883d1076211c3d58f7d0f6a1f4450d8615188a2f0250dc613018a238c7ee88470fa220ec3da8f7d107a1eac09e826b09b619f450d8c459c062d6e7bf847d24c63fd40cd80cd052e0b2c3d2876516b6228c45087a096b73f447308eee9437031430982d711f755745ca48e380ba2cd439ec05d09f7154459142d786e60b640d691bb2a961854aac41ad8c7e00849e7831d13be0b8438f866d13ce50aa062ca1b018a38d464081ad0a9a0b5a0d6c5230049031650d8b5f1436031426d805d0de200840128fbb11c60e2c53981ad15ca18545e08951129e315c47d89ec835b017453984db09f6241448189bd18aa04c47bf926314b6196432b819b035606b4976940089f71cf47bf8f750c8a211c2a8854909f61f441d682b70d3e005c24f8457215a2fca539cb350a9a15245ad8f79169d23ee7bf926314b6196432b88fa91c7017401280211f7629cc6fc81db280e095c43986eb09b631144718905120626f40988f7507223dfc931883d14b6191432c8657035206ac0d688150bf250042cd85310c3d31160108bbf1efe19142fc817d1f0a4c2c6ca48e380ba29cc6fc81db04ae1bac26d8bcd07223dfc7ba926314b6191432c8657107a211c98285510a92066c2fc88150fa2166c1d6861f019a02144719400979b1524a778baa94e72cd42a494ef169d08b6057822d061d286e062810d80420432500d123197d04361b686cd05f23ec472681fd041604341b2930c818b03144bed24f1c690b5e2a48cc31ef232b2062c2d716be03123b3c3a11f9242e47f940c585ae1d9c06248fb833606ac0d695248ecf00943b384efa57a) (q (ReplayFast.packedGroup 6 0x3aa258acbcd0046397c12b863f1eea20f440a8e070756168c30d865318a12c4e033866d0dea210c39885511652284ca7c8b249623192459f4ae58aa2260a4cdcbe729f228da4bbcc33185e168ca7c901729e2291412b82b7272a2f3c320845f23ba30b2463c551156916864df89c30b4653e480b94f112ca095c15b93951346190422f91dd13790b1e2a8897683eb4dc403386f10dea20f440081f5161e4a5c58982c716224dc437a884310162c5464590a5162d07d6378806703ea0b1e01185a083eb4dc403386f5107a210c398880b1002266c5c78ba3252e2e841638309041a231c0fa8ba4918f0834463863d15c92a96361821693374dc403386f510761fa4421880b132e26544cd84b1064f168c1af84050bd20c9c435499780ce39ba3d1cbb109b1085e10b92d283eb07d475842c7932e15cc55241f58b46379c80b864729e253ac0e494a501a20b1c3d181f49cdf048c70dc1391d21381e36690f292eb2e3c2a88b7e859325d44cc948112c107ce184867d04d6081416e8e5f1d623bc47b6804705923b643d2821d03e5379e2d1865527f52d7e2d190170c8e53c412b85e7056e0a1410d944e96872d9c5b18b6519162d0a4ecc6471e9240c21c4c38916bd0c0e2d489d882f3374c0bc42a5854a0c0a6c6ce292a050ee67149508832b1c740ca42a7854e0ee21a0c71b217905fe018817e81fb0d0407e47278db6386a078c0f10e4d32369c6937a8fdb4de4a1547758dc61fb20cfc19f0ee9143e2878c8c8e5b03943964cdba6f24e3a645c6df1cdd2f5661c93d1156516861bd8f1487d70fac2d085c0979b1bc41bd80671e292db624c8f6e96473c0478484171e21279e5608aa1151a3984562457b8a3e14ac4ca4023804651140118c2b040a365436690ff05f211040878f850af6512470880670de233cc748806707f21bc46798f4113560fcc1f889e7163515ee9868c8b0af5279e4d18123179d13be856927716d90bd6484818c8047008c1068f230e0e16a495f86cd21fe279c00b413599e63c52011c13527ce008c27782f493574e242a88b2317ca048c4d542f5802e008c17c86cd00ce0bd442c883d10022b44a8f89cf939e4e9496d49cf97aa4e944e74ad180ce45845db851f0a56167c6c642f5a74a2eea086c6f11bcd008e9f38023021a174c5e68ad100ce2ab40d086f5107a20546ef88470fa220ec3da802519c2336c5b38bc113da32147bf926307223fd4091865727e206ac7e782f5065933362cf916f099a1d5a5e6c10d002e3de453b802527e529de28f852b138504360868dd300460432539d13b21fe410250ec51f0a56271a011c2f70dda008a086d3e70219275e289851f186d043608686cd002e275c539953f00ce2d2c37a8a77143a00945b24a1d90861cc432493e916264f7450e4a7393ae25f470349d79696019c289852b13ae27344e893e910b124fea018ccc821b043487f8fbb127e381c53b802514e529de012806723a6211c3e88bcd14ee548c5df4e079c0e00945b54e07804a019c36b86f5108e1f447038a7a927f147c295916322c2271c4ca898505821b4449f4ee79dce2852782c20b00b20c82776c5990a092f3684a8e6107162f345ca4e0798b62f142a482c11c0e32b2773cb0f27822cfa754c12328c23f3a751cc3102462702342c6851dd9078611481e09d134aa488a4e7fa382005a735c26b002d39863248f7e9c6b4f146254e1782024e1a703d53b075933b62a884d909622f9a39ec73d16750bd617a920a96bb33843028cec8d2f1a5c5ae4df98ca63dfa5b6c56916d9377e4ac90c112a1376e9088c409b5f048c7774ce589b215442588bea83c3097c0f041a1834230cc29189d29313262428d85291309331e16c953c997b192466c4c9393e2262c1c889989917097c9044c81890a19da08ad26502293136a998bf0807314e401c47d781321f5a599d2db25dd19b6369866c931326242918b32988f316c29189f0988b0be49b142999d460a625e3c63d0d9643625dcd3d526912ed65968551167d2e16587855116192bde7c58b2085f70bec10581fd15ed2db6260928126652d7e8a288fc85f70c64190811705f52d6e7c0831e95ef3e0417d831a8cc711f43314af5874e2bae17c8fb121860e0205fc2a7225d019e05f80670c2a183427ccc170aa2317a033c067004213e431e820d15cb4b4c79f86c3042d13e605f860d09f12b2e31f8e5f040a0b747b6828d049e09341b692028cdb1b5436b8b4489431904565406780ce09ac05f805d0c26185430688e7094233545b68c5f19ca255436586410a3e331c8f28bc70cda33b2250c067017e2b94852860d0c2602fc2504ae58c7e18343098c5305ba0824565c28d14df02649a64067817e184c30a860d00ce147c629948b18bd019e3068613017e29bc57b902d00ce18f416f4a6f8c1a185405f805d14de2db462f86d705de005c2a48fed196204040839211036e27d2537c60d0c2602fc02e80170e3a46dc6298b630dae0bbc7f685490202041c652950f13d129461f78af4943715445924a0194de165a3b3c20d17711a5e2a78b288cd7376c6ee84291e0517de591854b169d03163688710817f02fc70880bf0cd6031430a85a90bee4afc1068f2317b61c1c36580210a9e279c62645f78cd6031430a8c6514a2017459d8911121e2b4c3b38b9b180a15e42fb81e31b76) (ReplayFast.packedGroup 6 0x2ffc03380d7027a2ee400ac6d71f0e507402386f7107a2054860859f10761ed43d582ef1fa207a486d81f50172005425b84b920dd04961c7812506610c9605580b305d5084e06b82130ece070406b81b700ce3fe41929211263d0c9636b86f502020c92109c21300ce1b5c7fc86f5107a20048ef88fa864b20f43d58fd12639084e03386d71ff24c4c1098b9483833d0c5c985511705035e06b8325038240d44c641c1864a117c06b89c10a361b5c033899d0dee211c3e8883b1efa21bc43889fd07224944701847d1fea0704066829703364032192c32509de17de572898489df035c29183250de22c3c4c3898900ce2cfc2fb8b370dd613bc97d45f790b220ec7be883d102a194c22c92d10f7a111c29890ad24e114de7bc931e87d71b5c37b883d0f563f4467d883b0f6a0bbc05c83ea864b1b5c06b8067064a1bdc41d8f7d08be17dc852851f0a6d17de36b80670dee20f44008ad101ad14de4e3885f1385117e29580d687d7010c37b883d102a167c860916f03d21e9c07683cf0ebe41c2193c9790a3625ea192c57b01ad085e1c7900c83e705fc0c08ab8823f05f4a4840d781ae2c9c06b811f00ce2f3401181f3042e0fac29b883d108620ec40a87311efa117c7bc8325144a15245aa832727b9117e7738b3a87d7085c08f8bcd03e6008c06b89ab00ce14dc5b78f7907d615245aa8b4f27d22d621f5cb3b166a4fa459f432587d62c3a10bc11f179a07cc22f80d7042e0c9222fc6cd0ce90c960128324864f2d543238b50864b3de42fb41f381ae2bda0f7c64922da42549b388290d0d035e06b8023064a07cc0f780670dae1bd441d8f7d064e154460e8c1506563082193cc65064e31721fece350aa209662a68c0281af019c36b81f30dea20f43d58abf1fa2040408f80d71ef22d8206bc0d71939085e1068f3f0b5a18f47cc93a11b2907be0f782590c7a085a12cc3fd03de009412c41ef87fa019c36b81f30dea20f43d58abf08be47eca4581ee88bf25b4a028a4e87fb07cc5e686cd0cea0ff4a9992d687fb312ca999344864b07cc5c48551173107ce0f986d7023e019c37a88430e620ff45e6802313560c94730845f0a92005c7bc8a6d29f232ca192c11f03e60c941fe8bcd004626ac22080171ef2152465c8df9196114ce7018f7f1bf2498c7fa86570cb2066c47389551c39145e81e8eee88bf2954a7c8c62888331b46fc8c5e87fb019c36b86f510763df441e881503e6047c5e680231356005c1f58b9f188a2e5a1f5c2f91ef215245d6936317650c960f9863d179a085e1068f3f0d86381c800821683e72f3401183eb064a07cc2a88c131bf2302a0facf7510761b5c0fa432583e60fac1fe8023177a019c36b86f510763df4421880b178a194ca17917b07160c94a77926f06bd0ff603386d70dea20f43d58999280a2aa21f5c1f30dae4f420fac2ef199907ce0fa81f304b30be44e741f383e60092109cc3916f907ce0fa802300ce07cc1098c531bf2316a109cf7510861cc4405883d10021b5ca0e8c3917ae27645ed82dd0c7e4f7c3298bde83e71b5c5ca8b970b3e1bd441e884310022054405873123ba379c5be81f308be2e6a0fac6d700ce1bd441e883b108e1eac3da87d103ea084c0128acd137a3f4462d8eef027e472a00ad1fb0029084e5ca8a2923f62a8a0fac067023e07d426d86d70dea20f440091a523ba09ac41d87b5102a1eac5ea8015808e43042cf86d705de3f440f490db01720f3c07680150e521e543958533097a42d414d825883eb4f9428b411f83ea047c59341f5823e07d41098c3083eb047c5e68067004619b437a883b03ea3df41f580670962083487f8d950882040408783fd13b90fae106890d173231746ca810f0882435c79f8c65064f0cac63441f5823e07d4193802519050c9e08f81f5132e00944f541f5979a008c08f832703ea32241f58c8283eb047c5e68023064e07d44f989eb07d70fcc2c441f5823e2f3401183270962019c33681f50de90c9e0338ea31c35084e2a88be883eb20ec3f4812309d6154c1dc92d683df3154a0289ea83cf15444d7411f83ea084c5e68023023e079c8528b130f45079e08f8067179a008c33686f51086202c41e88150426190456587a303de2d1c0f38b4483df154459285a32572322c3298b7883cf53c49c182b704ae4e5208fc067179a008c33686f51086202c41e88010426211456583270cda1bd441d87e91086202c41e8801130a22b44578b2f166a2cdc50a8f870b3e0fac95c840503de079c32a85e904421e1439284b9023e13b2422c66d16864f443d1cb2f166e3f1459d45a1a9022852193d29709f5084e0fa80671eea210c39885a112ee2f34011886b041a084c2a8832713362faa193cf75108a1dbc41d87e91086202c41e87e3064e1b5c2588d9502022a944d687a309d90c9e25886d7064d084e5e6886b041a008c4bb85a11eea210c405883d0fc61b5c32082130b961b0c2d68c0121f52a962a88aa4935708344d54aa5824626c464589ac842708340338321042604041f48ce516be33b24d5d1c30c822a942e54977a14a21ae5e680230b423dd441d87e90dae4f4427b855113562f94202886a8b4307d47ba88430e6220f440a880100ce2f340118b1512ee39bc2d04b15a14a2c545e680231eea20ec3f487b50dae00944de8c2d18a62ccc20294ef0716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d2159cc7717fa32ec2aa8c9883af26cc2a889c482272dbc37b40f992fa03e207ed17300f6012c19040f986ce03e407e81b50226511415940fda1fe0bec00f8031133603e407e920305fa01ec05782e307920f043838fb1031e081400b869906fe17c446340f986ce448c8e08f8301f21c7c4cb40f9933a43fc1b380fd05f24dfc18d8319021e045c00b85f10ebe045c36686e706d61b1c0c281d701f11d7e293875e933b0b9487f82f906ce0c6c08b810f26fe03f436682fb2a8e462429394ca8be717cc62b497b87e20fcc5e949558b6e1b0467885f08cd73d543358e08921b120c253486f9c9e052c0a28e48885f203c83b81cd839a10bc21e8431086e37aa435c5ab0c72335a3ebcc431da2367c3eb482992f636ca1a9c5b106a51d7e25183f9085d196631b86a486a73d64aa38034839b10bc0e68433085638020e6cdf108723cea09dca530a4225c207ec0fd06ce04ec32c82fd06d609140e642fda09621ba09dc36722461d7c1b380fd06a60c8418d82fd1052064c09d8173240520a60da904a8ebf0d9c07e8113021e045c0b38ed7240601ec5e582e307920f04383818f1f6208341fc836701fa01ec0558fb106fe08349b78505030239fc4aa85f1121903f63af80fd133a0d9c8918f05105103f607e87210a1a21aa07ec97d01fa33cc435c99d094610be43589a9085a10bc70249a99bfe10d47ae499d86ce266e891871f13be265e3669111002d03f60da811301f926266e08db28e833cb470f874092f73a342178e80868f51541a349778ae2125c4e48f5a892f125c4f18499135125b64ff861113dd125e24b849d1361255678986551e9a184430a8ce324ca33024a3cec10292399a42fc85f1b8e17646e7490f99e6532a486cfab0c65238e7b48c2318d641ec66748c79c1618ba03ad51900e922b64388f9b1c1616dc7d648718c5e18c404685f086d70dac38d83c890df059c190486b9e823ce421d8dec86d309f41c340fd86d203f41e2485f8bb637f2422ce0524463d3a414c3fb09460f54407416f881a37a207ec31b01fa05ba3ebced1245d1f1624185948cd7108c7b046578cd6195a3d1c64924bd1a163428f651de21a0c7ae46579bc23c442118f088cab195432b475f86d63e8a38ac8130b2d19b624b8c228cb30da47d1465798fa33442ae89d48cab4ff44f289d48c9b0fcc25881be8c971b941b786fe8b931bbc09794c489d31f1437b40738302251c0398e25071f242465b42598aa228a206bc4591b3a4b4200ac0d7002a2c9a06bc01504b2035c274838f088206dc2b490ad232e43b42ca8e450e0e172214dc569215a130414d453783c609e2274c38f04b2005406b8067170a13a485285370aa22c745948a130a120b048b68bb48a6f019c06b801504b20e3c5c284e9165e2cec50a86d505822c448ad44e98d9619d45a58bb50dee210c41d880b0e623df42748551163a2ca47088c8b164913a659d82178c92085c9b3438f871e00542f7438f802a09641c78f7908831c5497d438f802a019c1c78551163a1b549e8438f96362cbc36a83f122dd096657b8015802a110406b82590dae019c37b883d0f560e3c713818109a74b5c5ec44418dae019c37b883d01ae096400a87ab071e389c00a854b0aa2060461f43eb8302462a1c7c101022654d212cc38f002a09642a8838f802a38d2023c08b010e0a2a00ac3eb008e005436b80d7027a019c220838f0dee20ec7be85510a923de45dd93e317f11106023853700290fae023871d002a035c36b8067036e16542a9856907d61bdc41d8f7d1c062eea1c7c6d700ce1bdc42387d110763df42bc8f7917760e449288e0327c63fd481f86590cae066c488890f071d00b631f808b010e00b414443eb836e1c74a95429ba4ee493210bc55311c61a1a023c01701ae511406b8047027a019c14d86f1042d0a6e36b86f7107a1eac14d8bb907d635747e8429b97720fac9f24047802e035ca228bb9008e19b40338cfb03c619043af42178c821b2c38590a50e4507d662d8509190d005600a821701ae06dc089818d226a064c0fa905706da05ba10bc1f5002d084e86084bd216a0a6c9dc411f823e00d20fac0d7288a005600a8217019f195428488c6802b07d436b821300ce1bdc41e87ab1fa2040467d81e3042e005406b813d088215e427484d30a66033c80c45338a2630ca274c1b70c8229bc0c944418de214321c7c0cd2019085e1098015042e42941c742178f46035c0db8579002a1b5c10980670dee20f43d5813d1fa2040485284410a66398406784e90aa2290a067c6d70dee20ec3da82ef0172211c3e888430e6220f43cc90fd013e4f741608f6f019e1934325821725f113a636b86f7107a1eac7e88101146a484427445338a664844765453397b6152c6ed44418dae1bdc41e87ab1fa2040442387d110763df41358e271c2211047308c068883110429987ee8ebf384460283ab0ebe4a2485f47a383ea084c6028e6118a11e562a88a3a8ebf0eaca788c048cdb082431e87d7269907d6852801581ae019c00a81f50cda2b742848acc8cdb1b5c8b784d10cab144c56341f5827a0fac0d64015802a07d4277d2bd159907d600a81f488bf1544503438faade398456b855113cd07d636b80670dee20f44008bd4802b035c02386d700ce1bdc41e87ab1fa2040409e801501ae06dc9088b32808f) (ReplayFast.packedGroup 6 0x218c08f80150ce6339c17c80791b2a396c0f18247040a3ef40a281e11c1101e607c8075017e0dbc08f82f9002a339c339886300f215e41b68317022e225c8328eb31d5a3a4c91b8e092406092403d8e411dea450ca3c89c8823f01e405f807506da047c12382411b2a0c5408b81671dd601ec05580b1022e043c2f883f90d9a47147c089d90c4e104a08fc3f900f204ec8d380f9017e01d43668d9503fa082c189811f039a1f5c2db910f28ce12048b589a925b104ee1fc810f022e01d40b4863b01fa073409d87d682d301d40878117017e0c5418b836d01f243fc2f881cd02d2093c7b68235070251ec019883722d206048a941e19c8e0504749413ba21e120496c407580f202fc1b6836f01f201d41248247048204ec00a8d952406012c775807b015644dc7c285fb1f9a4c244248cf30d0a308c6cb8c6a8277480c09d8193063e469c0dd952129a904ee90186cd02ce0c54775810f031e164c2cc870707f2276435190b30bda0f7c98d84f1099501d61fc8075040a365405f8075062a081436690ff1f0a07847c081cd0fae120485385f506c901d603a813b234e03e400a80bf06de0db436682f91b2a07f41058fbd2366047c0be954719e600941b5413b80ea073424980bf062a03e41b6836f20ca225c09d816981ce42a489782ea827700541a98169027614844e78c6e82d300946d38cdf17860b0453c407580ea02fc3668317062a07340b489b10fae0f7c20385b52696093a0b4c1170d9a16c418a86eb0d8e130c87f81690452486a1f3c39119c50d9674f824e827704ec2908c5918d64fac5ce435392da0f9a03ac0bf06da0dbc07c86cd21fe0be46ca81cd03fa082c121823906a633cc03a87d709020d9482f87c312da1d020b4d0ff062e03e4127816905521f5c40981cc82d316c497f90c702d10f9e4fd89ff13de280c71c89ef07e627121b2d14322d2129a03cc0bf06da0dbc03c8863085e480c124824704820c242938eb11c7e3bc476c803f20ba09cc0e394ba80f302fc1b6836f01f210bc12482470482480c39186cd21fe0be46ca804b1dd6419403d914322260e0407a836529de0fe429380790e160f9c4ec80150a02471431183530d0a25dc23686551ec5155643789891b4510be05f836f06da1d7a1f3c8e307de3ce217ed17928ce1a6a11dc3ef13ba1834528422d809e01ea07ec5b901f905e6223910c81fb17c42aa808b10e102fe07c86cd13d602fc63c867515ea0be47d882d5015e07f40bc80fd0459074e8d98a628313258c2a88964828b26cc4c88a030722268205fc23b05f23ec4726911d20ca03e44f58897041a078c88d80bf002a2bd405780fd0f22218c67381450cdd02fe17c8e4d223a419407c89eb112e43fc17d857913ce0f9c05f864b0e320bf40c4914322d2129c95040bf87ce3ec417c911d01f227ac106823b1bb2218c05f80fd22863bea05fcfb105f207f411a820b04a602fc0e943e79c9a043c7d8820b21fe17c417d823b05f203e44f58897041a0e2c1c0842f0c961c6492c862507ce44cca33859687cf0fe438c83e68c970be488e8fb1041a08ec487442f85f20e2c1c082651c9a3ec410590ff05f608ec0fe8235223a03e44f58897041a1b346ec886307f2074c76b86271645074e88d80f903a60bac058842e8c4f45ac2c942fd81fa0bf476b8a0087cf46f41f3423b93d603e44f9864b05f23ec4726911b223a4334a2488970476005457a80af19e645cc0128db913dd08ee4f5864b21fe0bec11d86268cdf27fc4f789c512e21d844d0462793ce298a11dd0ff05f603e44f582f91c9a225c7d8820b223a27cc36688670cde08ec31383df080e16d4859842f0e0e3b5c2cc423b912e17ec11d94490af2505c0c4466f9f6207f417c90cd223a43fc17d8e4d13d6192c4f980f913ce33cc33741898706062439f466f8cde21148a1884a90cf43fc17d89e71f6207f417c90cd223a39344f5864b13e603e41c589870702099442283f910ce189c20390b3017a15dc383915890cf44943eb484587060614a24866f2a4215dc43385931dae26046dc83f91ca625b4422473f9bae3a84736873f1c6527de30791f48c971c6432549f38d9a43fc17c8fb11c9a0bec105810f2a8d27ae87f82f905f6446c00b8bf113cf060426384530a8917ce7f885f2933b0dfc0c74981a0ca0e0c0c28db9130124fe4ef854d199633244ce893e93bf277c90f922a8bb3176c2ec8ec88c4f02341ee82fa8c4302bc05886788aab19cc2f886270c4202cc2aa49e585520baa4f1c4b12a29278636e8711298221524efcc6d231a31a23b0c2c10ec12776306861318a510be217934b04a527664ee931913b23cec20f8f3493bb3d348ce8f3908423cca4ecc42b08323d2a4eac2c1286d273e5ce8391167927264318f2e87df27241f78c589397524c63543ef87de0fcc60849c987e20fcc5ee49b393fe27dca3489ee930f2e9c4c3839115e1266e4cd8cee9357180c4ff4115822a32b42a38cc292db26ac4b6446d8c2618546078b6708da3212116c253045a08d24d8cf8d0fad26ae30a861313d926a63838cea82d302ec0b44981939639c44c0499d8c9e33124cdcb5d0c12183c66c499782a23a924bed1b50a211a6602e93028aab16dc4388fad0cf10f263238cbc86d750446554367853240cc4f0432187ea31aa18dcbe118d505166f08ea5028a)) (q (ReplayFast.packedGroup 6 0x42606681088a5318dc8d843198c6e0ab418c451d8c6e43d2193c327264614a470c450f8a3e45fa27bc64f2571073e30981ce89e34eac43540f180c203c2265c2a10cc5130e714942c88bf02c431a442f9002117c627842e88bf2b14a318b02885f29fca318a4287f747747398ce887d3117c50242d18aa231a20bbc63b0e7224f48f5808701320b446d4873b0d8617c40be90e8821f00c4087817685a34c549e6848b05a10ec631d8263218e5484463436f8c8a4f321b2d481062d0d3e3278e7c868f46a473443179486154452a430383024a4438585530d72438c9194301996e45120d0c12f1c22043645981a1025e1bb49d8810d045e4edc9af80ff280e44dc1fd89e5060108ae3248c1482c336840b0412f821a1bc409790a50e4622cc6e58016825f08ac0868321025e21a437b883b1efa20f440a88b303420bfca478303068e3ff44eb9363062d0d1e115920f116608ac0d082ff021a523c18190a5064204bc43486f710761fa47be88430faa20f440a83e9062e2eec217936306dd0c0e0c0918b070e388c12f830327323892115c321021a22cc852812f10d21bdc4218731068e068401182ff045613c21a3c3651ff20d1c9ee903a84570bfc0bf9221030246cc1d29093003a4eb48a681db10a204641b081b7045504be0d086ef214a22cc086832105fe523c261864107620d1c1a78e230d8216b40978cf114ee287486b809920e64d5a1a7c641214a22cc08683210d961bc41ed90a327420264146834f056e458453b837714390ec67bc84c303421bbc907810d214a0c8437d88470fa222cc3208dcb03420bfc33986cb07b6428c9d0809927320a2c146819306fe0adc0d3858d259a0ec2261cf79021a068417f90a511660c8426184f1099604bc2e644f197761bec41d8f7d107a205418b936316c1130e85288b31ef2068417f86ef021a0c8436583db21464e8402a8193034e06dc26184cba2c215ec53b8a1d2782458a261c6fb107a20ec42388151efa1f448fa931f062e2eec04f9363147d10fe3e28598885f15442a59185087e30a21b7cc1517ee3f945f4435d8b5618e43198667281d0d4e1b08f14868f147c4ef42558dde0d1a086c25506de429420388b303420c84378810d2726149c2868ee306a60d740da823f258e0eeca134407aa02101c7f9436f84aa068419086f106de149c1cf942886df40e47f9836f0716154c9198a1c84ab42944598255056e06841908dd1085d11b60de909c88ab1fbc636442f980a0ff48b68c50880f039c48643d985fe0e7c89381db068d0c0e2a293850a81095645983d9214a0c0c190825518fe0e2c60283fd212a314212ac25507b30d6c0d0425584aa4d3402785d0860706841ad9024825f04bc181436f86ba46ea1a9c5270a1a06d41ae8e76834306841a98af686db095c80b4353834222cc00a8721037a53ec190873d176a509c59341a183422fc41a988b3002a19048f581812316388c9cc83fb07b232321a9c1a1068722cc00b41a1916653ec0d086d706420054a80849323ea3d9c15b9039071653f45dd41a186a653ec19088b3002a1c840de8ff30ad25504836834303410d9e5b68ac486a70d4c32086cb23ca009c00a4353916600540de872129f60c8436b86f500460d9c8fa8353107a1eac7e8810117760634a1392d7150d0d4e55f8353284e234a1b3c8b306ce00521b5d1e50302279c9cc949086cf005c0de8181031e32dc04d950086ab4514a3f435395da509c577434f8e16064c0db87228687509c57843219166019a18fd0d71cf50bee2d8951c85ef328c42842058a9e50f20fec6c10c59074e7ed8066817f1fac2764023840a02fc011820505f2446c7d881fd03a60814011835314c50a06055807a8457063c82b8281049502fe9f080be841b0c84611420b9d0a1a6a03ac62f0c6216dc22a4023804630ac03a40d78686392c6db81411cb9008e011820d282a008c10680f911660052011c20505f6035c01180bf026b1bb41178a9481af035c03a8205026a0bec3779327074a0bdc91880170e3a16942cc40d7826a01d417b82051f6207f47268fbd01ea082c0f182fb00ba1bc46e99231002e08ac38e83a50b4a3bb4434834f166621a437a883d107620547be834f09ee31ec18f8551120e035c62a434f8dea20f44008f87224230542a88c5c84b309645134347868e0e0a09ac34f00ea4f9c10581fd00ba0bdc10286f10d9a43fc09a895512f90c66148862e862b21c404585f12a5e00d217dc07505ee081436682fb0dda08bc01185b125be374c539954c85f701d407c8205062a4f9c1aa82fb05ee0c640f183671f6e2ccc819831686ab53b41aa43658a3e14ca17dc31500ea0bdc10280f90d9a43fc7d881e303fa082c9f3835512fa16dc17d43558de22bc44268ba714be06844ea850e86a743fc4f382fa869f505403a422b85ee2bac115834e81af389406b431f937631ea18bd2f50a92147218ac075040a017478a431389224b6211ac64f27b908161aa80748277051c1d7407581f20be49d280f900ea0054102407581f21b3403a863721e6313203ac07501f204ea03ad4f500e908a663085511831081605f836f14c507864da8551138d05a610282630e720b3c8ec414598b21544608413b802a02fc1b7953314c5047e2cf9412822f2fb42a88c3480f3068464a4075817e0db41b780f900ea) (ReplayFast.packedGroup 6 0x4a3c0dc8adb06b606d4011850510563f84112839d2aa23ea41cf861700ba07bc24986791f2a12046f282990df6210c398832706460adc3468f191df60a8478d432798fe491c31641ef80ba0d6c78881b506b60e74947818700ba07ba14cc327053252044b441ef88c607bc78a44639e16118c71b43c39832308c9168c2683bb22cc78c805d03b90e76415839d0e422fc21ced127044a4264312835b04ca4a3c1cf8617078a0f0c80982e3192e0d6c1cf83230e1635c46b68d691ac635bc33f82a1854211f41ce870d0cc1237e0dc80bc885f013479f4255873e0bfc12a842e915b019c3de48978c8a1e420abc1231f9e3f1c3dc85530f96055a438c3850706189446f486f8dba0cbc9548fd890d70bbc1c891288b6b194c2da486783c633ea419c4cb19f51f5e10481a08b77313ca86458f80ba2c12230c68b08c21862265c1e30341103636e8e89065d0dfe033837685031c34530401980320a0219bc33706f5082e10a8201006904b60d0930281eb0a4c2c7405b8326063c07a881c80af00b400a405380462ee2026c40d03aa078c419871d236e219c00f805b009a015c029812d194643e40db81bb06fe082c0ed90c3200a362c05d82af0b161a7438490f90e3a46dc33e87d70b76174c435886f00ce28747b28e3f1c0a3d8c796807f00be0304265486f8e3a46dc6718c6f1fd2547a435c86b07de3c74437843d1bde378c3868df290df3d1478f870d1e8d21ae033886b25991f5e97f87d690d721648b0883d10024694599420b8e3a022c31b8c7904160a448644833a14a20ca3ebc1cd21421f5a32ccca310cd082e31b8629041510369ae8867003e016c02686591066127c89f840d0fad20ce433805300ae43e45f846598e2e07546c58659048620ca433c1d500460862425c1ed109521360f690969097008c54e484580ce1bda3e1c7c314e221146de814d1b4921165388d991b35208e9d28576901b36d493f47ef8826104405894b88c4f189c12547d5a40620740b392a28d33514c0c94679890a19e2282c35b22460d6c7f085050d323c523e2c97f12e11e5640986008f2301743de478f8daa49aa3b0c6d924a50f7e899841508220f7c29f475f8c7247921a7c60b069d1d46406861a8e83193c3a846ff8dd21bfc38391d11e4616a4364822f241a4b7c1ea8f728e7f4bf445646ef8c6e0a4434d45b78b3e19248e443b185fe431487483a50b6e0ec416d95068b6f16dc0be85f12992026449e43d9a53a1bbc1ec445b9b6a116a1fdc99b07f51cf62ce8f071b3a48d2342c3f3156519c65838603160119be41193dc8cdb0bfc8624667984e0fd4637455987e60fc44bd8bdf179e12742ac8f068cc74f84981464b977207b410246218c42279231ac03326b118c67b4866d199d189e02b82188ba31b445d4459ba43a2afa292c26106dd0a2604580870511134e1f983f116f910be1cf891c880f05f41c34313862618b2016c02300590dbe94084c2805b184c016422782fa042c0c641ef8de24c8ca5641d986e607620cac465216900b60ca8c51080e00b40ca81ef0a4a4f64113851f17a5089e42c883d100215444808227189618ec0bb826303c649cc72a8c4906cb5484a05422790b2210c398883d102a1b44a1c41ef885e216441d8f7d107a200420382d904d600b40ca83a906ca0dcc0da83c1071648cc3de85530c8a089c81b85570ba207bc2a7836f0e720ff21b7c1e3040e170c6c6859b218e2fda1b2c85910763df4135802d0752089c313854f03de0dbc1c592330f7a41d481b85530aae19141b28be922ce134a1b2d40b06ca2fd21b7c85910763df431a863117a22f641b794768c6318c432541ef90b220ec7be88430e6220f440a86d106ee3e1c8608ed303d207bc04e878e8c9715245fb46358302502447e838529ca1b14a0d8c9721bd18c642c883d02ee098c0f18385127206042a38107134d189e0168c048ba317442a88beb22ce2fe22e8cc3322ce3102113c85910761ed47be883d10021b4413583a916420bbc05c93d90ba218eca51817704c6089c2fac1e3071643ac2e145d190b220ec7be88430e6217442a888e103de300a2e8c8ff03de312a113c859107a200431d817704c64f340f192731caa5484113442f832a2ee2203c195080d00160c090df196e0012203cbb929020816102879514910d960c092812a160ef455c43198bea4cd2181c30715710656016819505b240e41c58cc7037a0e847f9855324660c0c0f98bba8607468c31d928b04c61ad493983b085a3129ca804195805a101c81c838b29fa0d92016c3190b7a0654016863f05c21c7c217831d279e191416888590f7a210c1c5830327be5094a3592b5287645442e842d1976a1b5c16893df29050b461688c20885f510c0ca82e1207210bc50e951f07421ae42d2831c885f0b84aa243198b7a065401683190c7e0b8438f826324e64b2a18cd4430c7e0b8438f81bd207219d435a9283063247ac04b932886330c6405e4195832a005c0ca9443085e2874012442f85ca55121b2c36521e10656a2182e50a3a2dbc21781950c6e1c7c1818bf0832b40e49798194885f10bc50e902a832b18dc87986b5207218bc0ca837f08d9188e79285e31d9d17d61338cda8bdb098ca05867123b117466578547198916d68908e650ffd084e22382128b5b0e2c15b92f88af72a8c299d4811451))) (q (q (ReplayFast.packedGroup 6 0x445c2c58ec31d2e0d2c7168037018249846508eb9026e3a1475e401b83823a741708ebf04aa3b0409e8f911d7208041dc8e510286399c00c807b0036007c09983cd1f26120448482a5061d0f3676084191d750ee61708ebf027a3b5a12ac2e11d7e04f412a8ed71ca1095609e810103823a7476081431cce50641a5819104aa391a1a5c1c11d3a062c728834b027a480a1d5cec508423aea1a5c3ab1b8907061a581c11ca2053476041c18382371409e80f30046207208cc02302310eae0a78ec0873b107c75d4375830a3a721a5cec1028e399a1a1c4391d81080610083419d7e0b8676084371d89094e7608205887a3b12100c0e101ce094a0e0c1511d81047e3518ebc821b34ac385405380a6070408f80231772043457b8205180a0b04170820100460d02102c11f04d6005c0868af700462ee402981c10c6e0814981871718a20d0497494b108110d0608f826b03c6192c4598bfe840b08140118bb9021a2bdc08f948119f62ffc18cc1e3116508161028bff0632184c981431984020c64602863722110c660868af700462ee408f8053038208145ff826b0c960b04170d2e918a1081602981c1023e0b8410282c1214a3012170c02117e2047c135838b002e06044f388b319460c62102c0231772014c0e0810d15ee047c1358dbf03c60d0a097c6e10722193c90a410d821a0174331410d80462ee402981c117e2047c0869303253e3014160812f17fe313c3e49557075904be08f80530382008c5dc810d26064a7c60282c106c62fc41358ee526ea314437f83ab0c422a02086c05303822fc408f826b0de252041ce8bff107a211c08687ab0fa2078c3794053823e09ac09780231772014c602811f04d608140168af717fe04340f1861519f5014e102811f178e2ffc016805d2902014a126c35b1add0816029811f04d6081498191190c72005a102cbff040a44649814205a606047c0f68bf1040218dc602818110e20e2c6289029238e0eaa100ce6b023f047c1028c510402507c6028c9f07fa1c6c6e58bff0b3e471c1a0837505b20eac1c586030b6a1d840f1821b049908069818bf1105600b457b8bff0342008c01381e31772019c67d411f823e0814100930317e20d2c1ce883b1efa488418f8c5107160ff43689233222a154c60290df1b5a0ee4170439da6060d7642c8c5086972fc408f9303040a005418fc18126c908560118acc840f081c2c385830eb1081e44d85851059080698186130fae2ffa0fdc05d2465047e1028bf10696047a0bcc201042a0c7a08fcc05023e07ec339893f27c2008c1fe8af7177205fc62883ab09461b7417785a30c16081c260839d17fe0d7439e8553093a42bc4bd8178873b128c011864120860824250934d0e023d840278ca124ae04cc2aa8496840f0eac30583df040e19048218209269a013c33542078c162ffc1fc855923923cf424e8bd30c9a2f8a08fce1103f64f8408f820686d317e42fe848f1f71047e0c0953904ae154c1fe8bff180a2bdc08f8c50840f1b940fd93e1030236ac1c2918b22d215d49c0927720c107ee9f0863b004e081c37285b1240207ec131862f0c6620dc29e838483f74dd40fd8e9f0789081e0118369073a0f140fdc20703f60dba1e2c63b051a3ebc04c8524873b4dd401182b7073a12bc5ff8c0515ee2ee462883ab0dba0bbc327859d0c061f7a1cec53f08a23a7a1b4c55306bb2ffc6028af7177231441d586dd05de16743018f07245a214c42d88010f4e1f4473984cd08d62f4c5be858723950d2ea0f82048693078c190433f9d9a1c3a0adc4af0a8a056a193c35d1fb5043e10882f902fa3d5c1b4810e82c71c1c04b8163294d0b86a428daa85670b8418e93cf090a36a433d80db10810a8633487ec85331b2c3af42818db619249a741ef819240320eec6e10db22dea0dcc023157d06d67c8817300ab01540438f910f3e042c1fc90d728f904de1e6846719a61f4c0494031827a06d43f785c50822519c0188137105106d609e81391d0506be3388afa825b1bc402e802d06f5045617282e306e604540da81af048a3e8c89189d9025a0fe20dac1af06e60b941718657022b120c08a90e50955045684891a3022906be2469193209d067e846952083330084827412f8076005a08ac0b5095103ae0758539033d016670a84910b2d00ee1cf835b21ca4a3c0be882b05fe20647f08225073a0d6caa88023224e09941338fa9073e06d41e2956707821c1c38280bd056e01640ee812f007621a42b88efb1e32195456c811522b65204140403b844a3ea417f8819224e099c132955106b60e74415928f02fa0e7c0da956707820f14383870507523f8405e8059276a0d2c12a833f046e378477d8ea51d5e00ec0cc81b9035d04be278812f1bca091433c865683bb3f8417f839f224e4a3c7d4881904ce0994112955106b60e74415817d036a559c1e083c50e0e1c1405e805903ba379433c86311e2107767f082ff073e449c9478fa91032099c13282252aa20d6c1ce882b02fa06d4ab383c1078a1c1c38280bd00b2077415985711e3107761cf835b0782008c17f8fa91fc24ed41a58255067e08dc6f08eaf0f8a06e64cb8f1480b3017402c867920b612043168349046e077492382b280b301647ed886280b30174833819300b217c4189897d056618c478741b590563f845fd912704ca) (ReplayFast.packedGroup 6 0x242c0c083df080a191c3398e9a88ef01fc0418879117a23ac47482770f2e4e0a08cc0830a96246c4988935080a1b7c323860b023111c688f846688d3516477c941f08d2242c482891111aa43041f886110fb511a604280830aa22394475885d11d1119e48a855111d9118e94586b9218910e6042807f1c7638ba21bc023154505a617c8168884f45141c3408b8116023405980b5211d09867be87fd0e224b2467a4033806618ec2dc826107f90d561aa803487fb18bca698632868f0d1c8fd43dda35239ca1ecc80f0b8a0732142c99d05090bee37682fa8503008cab7421780ce085c4eb82810aa214245f4917517c90a0603389d710b220f440082170a2630c46168c39179d085e029915f036e0a0403387670342078c10b8f5f19f62ed40c082ff031e0e1c13e8fbc842f06840f1805322be1d9ca7d81b70502019c42c883d0f560f7410b83d92add0f7655f83d985ae0c4210bc05300ce216441d8f7d10861cc410b915e86e3488400a42819fde0f741b8854b0a92014c0338b3307b253ec36a8bdb0dee20ec7be828117750f761ee837118e6142461f43dd80a6019c1ee84d10a9251348b743dd8a260f667c48c28826704cc0118051020e272ca4a9498826704cc4fa89e907af183c11443d5861a2afa1e6c7170c7e49ea1e0c023159d0dee011837a87731aac1d5c05d0ded0e7636b834985d220fc6dd83490ded0dfe2bc805283bb18440ee907486eb0624364867481ff16a407f434ba5662132087c6d7276500a6014810e8687185c1bf434180760f62187c60f0d0d03ee36980fa85c318543c742c78c0645720b0ce2902c10a961c8921881fb16c407e41258dc60492147c799281e095c7b542558dae4ba41c881e306424be2129c4ad2459060e2d78182840b017442c41838b56384c0c194228403168c8d041ef8da624920eec59d0c9e214c42a885710021fec39894e9089a105c34341c58dc2193c0e240ff8dca03fc2e641c5872219ba0e0c6f7107a210c3cc8731036b3dac71093dc8063182c2028030830f0b64947839f06b631fc1e0818721cd06ce327860926ad06be6858d87083a35fa0cecf73034105ee4b88a0f020e294a06dc0db144505ce98b836e82e3069ca2b415d807600b20a7c5511371047e96e85ca8233168c3a885e481f71b6436f8c9881d71c2c35c838081b7212c5b440c3834a0e6a060c0231535012e0c78cb701b6012a02dd20300b502be12e83a1070902865798052810f0b1c4bc405f8da613a42f340558066007c10c4051950606ba020c391242900de36981dc803702bc1548cfc80073b14001811f1b89000e02094d91d82000c0438ebe80070104a6c8041006e3a741008003036e41e2001c0031ca23b0475c84d500aa3af400d92031c5a119c4d1404180823aea01bc0370681012e6ea809a806f3b0401b8050808b008405e40398af206c201bc0391cce000c728803700964f2c3b2877b0036017c05086930af2015475e8201008a38b43cf84a3094a0b7424280c080bf00dc01c8e670096000c72880e900aa3af423c819b034e021400d90110186032471681b51b89012e26d84e7029d00e60758dc500723a5c0448ec100be015475e803708f2066c042801b04021604025811903dd00e66e280031ca2015475e8039006d03ae02a8ebd006e11e40018e511d8216040ae80fb01d63a5a07dc04f011203ec0208ebb07aa4eb401a415d89b613740a7c2ab1d7501460288eb8806f3b041028dc51d86069c001814f006e3ae20a7c0511d8100de100804f00f605cc85580371d750156760814f0402351c02a815d068101561e680551d7105761ee8487094e129438e8e630e15053e6e2814f08723afa0a7cec11b8a053c2198eb8829f11fc1eb8e45029e398c88385ab07f1053e100817080971204025411f887a3b02077d0150c59021e2158eb8808b000c72893cb0ec61d14234804480ab0f5ca5b405188623b12020cec1006f109476240039d8200dc75c800308563afa001c0031c5a014402982011a8e010424090070cea129a020cebb006e3ae420c8ec0806f000c7168051040200dc020808700aa3712043cebb084e3b0201bcebf0756000c716818b00a2021c029820107aa00dc6e285990b2601ec3838eab02163bcc424404b884e3aea020c4811092429425340038006094c6e2403786863afa001c0031d7e010475c8ec11c1e0e72001c0411d72000c7078eba8007010475c80371cce006c02985790096059c74e86930ef61d943bb819700c208048918ec100fe138409480031ea609ac9d083f907ae53ec75e84a708ee02ec242874b05d6030676382971d6d012e06380c31d7e3a740db8f908083010406080c31b8a059c74e40419d820104733843300963712020c04100a615e400d814f09c2137c75d8ec301de061474e86930ef21d140498467023d03be74b80ef033a010423880930e861dcc0bd852d0a0214d475e414f8082053c3a484191d1e024c75d8ebf08ce3af493b848100a608046a38c79094d053e029857900363ecc3be8f310d260dd474b4119851e02f2025c0f30096057408c413785de06cc7e84133826652744f741338c0a26aa01bc15d1f21006e100813d03823a7400d8dc51d82251c0a78e51201600dc0e28fe10a4d00de01181c11d3a0b8475f801b1b8a251c760814f1ca247e409e80f3030a)) (q (ReplayFast.packedGroup 6 0x1bdc30787c905823fd44a9811903de01d43e4800d00160b047fa807f010609dc3cd839d08cd002e005800d91561544457400b80ea214c41e87c90f6e020408c81ef07521bc400580a701461b5c7ba86f700fa0e449288e030c8a154c00685d30bb6021419681d31bca503c26f8f6d00060dec09e81290ed61fdc8e581a70b021594029852d1f1e164a006c075107a07bc08c8f750f921edc0408617001a002c05380a3014a197c40d87650f0e088c19684df027604a2042c11900ea20f436b86f70f6e49f42ed939f08d101f608c8075107a01f4473927d12a6046403a883d0dae1bdc040832103a6060c233888f023201d441e86d70dee0c840f182e080fb257404085b106ae442c4478467093a10bc4a94075804601f408c817900ea081448b4075810205fc0f180850e7205e410181ef056e01d432288af0082245a0bfc17f0f56075444c8dbb115d080e08c86d7115d075603e87ab023208141d58f71115105fe042808103de0ea418f854900fa1eac08c84ad127636ec10288b482f31524042808103de0ea42a8817e810b1e640118179004602040f1808510fa22640f688b3120902160f1811903421544042417989c201f43d5811910ea36ec18583b910ed01f603e88d500fa05e42a4808103de0ea40bfc31f11b905e604284d502f215240f180230f56083c44988dd1c2e0c420bcc0850f3207bc03f808310fa09dc8528910810b23943cc807f010621e44948023112501f603e85510f32020408c89050342078c270802710f901f641d8f7d0f3207bc03f80830aa201f4457891724a2191403a887d1252124a03ac08103de0ea431d8263279a0c7c03a407d8aa2211c3e8808103de0ea403e807f01060bfc1ef831f13ce060419c887d070e040491482671f022262040c08111d21544485408180a6046403380812182205c0f783a9002a20fc37d8217040a3edc2384081823207bc1d48015010a020417f894d0d96019c03e81a103aa256431e94fb1286151c4988181244205fc16f8e99067a05e20eac119010a25340d081ef075200544ad8205107a1e6403f808304ee08244444085823207bc1d4801500ce021440b883f040a0eac37d86d3042e239c478854b1276153c14d8948810b04640f783a9002a08944738085094a434ca618952810b0894473840109ce04640f783a9002a1bb4033808500fe020c36585a9276208cc17f81d508b63b8471e827d2185075631e85a9023e4c3c9d886cb023207bc1d480150dda019c03e808501060bfc89c83db1cf6080c55e81d51dc1100608c81ef0752005411288e700ce01f4042808312a223ac36585a90342078c30f86ad0a9624d417f91e72272085c101923f1149089604280830b46187a0f7c4a3044a10040f78478844b089408c8463094610044a8802d040a2572200c22508020464231843910b2257221cc023114a046402e83211172078c10482e1111910060f784a302321004a2887d709aa125c033805d03a614747c78f970f3e239ca238438892f128c20081190fae1354a28808500fe020c8118e311bee38f2234c02311450b8603f8083092d089608c8463044a185437b422582321b4436b88bb02321b4c4739551094507be08c84a3095600b4112846303de254445c86cb0dae0b8408c863910890b868f289450df2146c48841ef8232118c17081ef11cd0b8608c84a3095600b4231807d05c2130437584691c2206842d4820f267e279c348446982324f244a942e18232128c255802d08c611a4170891e88d3128c255846302321b2c02991e5169618e403382170de908962348225094511a62518bc70232128c0168463116e1b5c23480670c1a18dc87a88e688d31bdc08c4463894620f440a846308d2137423c84e7023220ac01644e7920a15444724479823211e4112802c89bb04644a8815d1bbd11a6011883d102a1eac2348bc70232229427488b888d300ec11288a512b213540f18085010649a41854463894612ac41e84dd08d20464016883b1efa139c45b894d12a61b5c13184f10716118c4a0854f11c913c638890750c8a521c47344e9899636ea273c1190fae1372234c119005a205404280830c3a254c6e5872108d1137608c802d107a2054042808309ba18744a981190342078c40a8083010a1874447879909c301fc041827889bb046401684dd110e249c36588790a9e479444144dd89c2008c26e44e1823200b441e879900fe020c13c81e309c2139c3cc808300fe09e40f18119005a1eac0d088b711ca3f440c0854f020206340de894089cf04640d0892c89c304642a581a111c9137608c802d107a1e6403f8083114614dc26ac1a1023112b644c8549113912ae25184a99ba2014a252c119010a020c7fb8204894722f42a888c08943008c43a449d80fe020c9c844978f3a36ea03ad16900e9124e011889888cf008c454411988ce04640294483858204ba23fc10710d511c6238893a88f324b42a4890488d311a44a444718a92245a234c54f11e100ce04b8099063e05f4131873906ca00cc07e873e823311a42388023023111de0c589128233046446c43df8a9623e208cd13f24b204641ef892100fe020c47288d510f223ac1f9861110110f7e040807f0aa2152c1fc887d120a23e40f683f103023a546e18e2a8233496438c808129f618e483588e708ee154408c88f71222) (ReplayFast.packedGroup 6 0x13499d83fc875735141218d6e82a30d9c1b682e505ce0b5436681e304a24154191805d1a9e342c7f38d2f1b221a543968d931a720a7c06481510f050db6172836d07561a541b383b91a1614646bf84331b210ee636583c507f20ee21e2c6cb0d9208ea1dcc6b50d921c246818d811a9210a42ed8d790452443c316801487570b9c0108d2e873710ec6bd436d86ce1ae49dd4367847e08f46b58d01087a35ba1aec709008e0c921abc39105de0c343d5833d8f920cf41d7434fa98e0eba19ec3910f6e1f244298fbf1f9e04941d68e0324a20a7c06685610535071630181c48667193c2dd432782460c869f192a91ddd0c561c8815682fb025c04c866d05fe0cec874873b02fa17c217dc21700490bde32482c285e33eac66b85b1191d0b8619580a08587205c42a8b74857743cc029420f841e068210ccca304310a5618294e084f346447f34275819e299a12ccfeb1666313c51941d998ae314c9c18c54822b04540ec4225885e0c9a03ac85f00e905be05a857482c34a040b041138126044a050d2511c0611f41c882ef0fa21ecc39a83ad075e36ec7df80cd0336089203bc077185d023e2ec86228063023c5cb824b1c22014c5ca8b7d006202845ce809310861cc441e881500ba05bc5cd8259171e1b5413a8b9928722e7a13ac24b24aa0c7c5c842599ef24bda125c03127c2092c5ca816f173628a45ce94ff086d092e0478b970062230c36585a901422e7411c82ff040f1314604819c811f05bc5cd808f0c9e2e7a050d3e10061023e018808f014103d606884750305023e5cf8031064605bc5cd88bf01261e44421838b0e620bfc0478a29218a0e041b68b98811f49240d281b326aa0a541618475011e0e6a050d3e11739017e32786030b3a0c8c049805f249206cc8198791108603d440587310f0e11349aa847301a2081a018c05316fa02845cb816f17362e7c58784990c1652bc0d68b9d04960ca4a4d913f132a2e3c8f6803084972df40508b9702de2e6c5cf834f104e1fec3dc8b0f0dc212643a085530c9e182ca2e85e70bd62e3c356840324820cca0d6c16f173602845cb860b161e1b8437b883d10022df4a318b95004606844338aa2814305bc5cd80a1173a092c5ca84d3035a28a499c8436835b05bc5cd824b172a02845ce8615161e1b5c5be84991ece0adc269917103c62e7c00a81ad0aa60f1498f424b886e02845ce816f161e2e6c30a8832835b2314322940a82df014c0d68b9d29f62e540b78b9709a616220d6c6c90cea53ec5ca8a2900462a8c0d68b9d02de2e5c2ce929f161e44fc8fd8b8f0f524adc5c88fdf0d7e4e920d6c023172a05bc5cb86050af505be0119069173a014ca7d8b950c262a8c2999069173a014ca7d8b950c261c7416e8529173e2e642699472826b090407f40d9978a42545df40cf845e4a54a2a948881875544061813507d618d48d940c38472017406180cf207652040d640c3847208bc1fc8093108e1f4402e818124420e1c1c586590186096419c83ad23ee0adc0d3818f196e401c82b809b02dd030e910838b047208bc04988430e62017406c956f018642543de884f157e19142a982fb0e0e542a06cd221071606041fc8093108e1f4402e948104ea069c908818f196e401c82b809b01b205be058824b06c249840b74275875e23ea11cc2ff0d961bb4117935b214e4832110c6d1058207041bb8abe81870d9c558409380ba216404983ab0daa0e8a049c05d10b2024c02e835c81272eec02e86fb10b2172450e408f8f82060a01ec05d03c60ad43cd8827036a16ac9d586cb04d607fc107803b007a095c13a8279011e1a0c23780931ee60bfc5c68c09118a2dfc2a9855d09862e02049c03b03c601746d885d10dee20f43d583110202024a047c03b041e07fc31c81e3056a209c02e86870c8a023c18a931e811f023c02e8db10ba21bdc41e87ab06220404933409382fa0bda01ec05d03c60ad43cd8827036a00ec9d58323281e420432286890d0e0aec16182e11ee636c42e886f7107a1eac185831105e2030c13c846f007a024c3a3878704423b7c11c8eb48187078c02e82b50f36209c0da9081281e19141708689057609ac06142e18c72492a061c03b041e4eac30b81e3056a215402e83231ee636c42e886f7107a1eac185831105e2040412d87930f7e0b8406280c311890b869c38bba856b0ba441f83b90615002e00585028537002c806427d80160ad213bc00b280103c600580f084df002c807423380164f6a112c00b0e99082600591fc840f002c774420580161ca2101c00b0e4907be00587548153002c05441d580161d3a0c1c00b0ea505fe005881e82f3002c3d0417587e21a12094c1ed235636ea08ccaed14d6520465440a7a1364e7a042c2c1010a456a052c60f0eb9028e0d08a62810b081c0ba408380463faa040d49b00a501fe03f827104e6354a03fcd3b04de34f203ec6af253501d66e68dfb0bc6382201cc03900a5003631e94fb0302005c4f385ab023e10bc213400b823201d441e800b00ba1bec102851f122d002e005807f00fa0204013888e801704640f7800d00ea20f436b86f700fe0c840f1807d0016214c040839124a2191434094d71b7e128203fc07d001604640f7800d00ea20f436b86f70c12239c30788530102221ca05927512a501f6005811903de003403a883d0dae)))) (q (q (q (ReplayFast.packedGroup 6 0x26c00d8045048e03746c2828702da1b2c36680e1188e04b403689730a462952070c0030e12026c00d8045048e03746c2828702da1b2c3668d5f1a8635641368a7b025a364206dc97314aa041c508404581b601142a986450d96037c07083350c2a019c30981cf0cca3382070c0db1b22037e289806881b7026c00d87050e12031c0b58d290a3e0434365861500ce184c3068c570cca314a063c01b0d9a016a04dc09b00a502ee00d86cb2951026e04d802100361c1438485990b2203746c28fa701d5026e242801b01c2129c36586c91ade0fe46b2823b07de199403340918d92143426d806880ff141c034406d800635846a2826d1ab5015630183d6809b000c03f8d131a1e09b4688401b8a32006a022c705008901267d380458b2a014a00dc01b0092342a00dc01b086a10c4684401b9a0605446be4003800601b4026801b05520154048848f059a011468188130225011600d8091091e011434a93a6808b09246b4800300360244124848f059a011402a409186ce015400d86cb0d6a1acc36485fd10c61a54077801b0d961b2402a88630d2a013421080bb1a0d015602680da8037013400d823f047a340200dc09100061b2c38286c90e120154124801b05fa218c6b7401b8122006c36586c90136218c6a882dd0452184c53a409b818e015602686b50e12015404d862d1a1601340018fab1a0a1b2c1fc80e6813701340338d0a81231ad435985f901224b1202ac04d0d961b2402a40918e121ad40018fab0c5a013436586c9047e342c033805587f20fbc681404d8d960fe4024c1510255006e00186cb0d6a1acc366826b0036015412292d5046e4d4c2088090803709ac001801b009a012406f8f8d003e057c04d8cf882bf000c06f8f8d003e0aac0af84350136347a0afc09b1a2d054621e8f2a825735f421a8d9081bf012406f879f012306bc07380911a09039e20d84291a05037e68f8d19085233e2024c2491a2a012404d404d81be013405dc2491ad1013606f801b009a02ec6838d830852363a06fc01b009a09ac82b94310177527c0e6404d8d96346c02683f91a2d01362168d1e8037006c36580bb01be039c1fc804d02260e6c6814113886a10b4683404d8d96006c05d80df01ce0fe4124804c81df1b2c6c1842d1d4d039e36586b50d661b2407385191af210d4682823f0bfa08ea06fc0bb01be361c073c2a300da204a06fc6cb1b1e0fe46bf842b1b2102ee05d8429083a14646bf40bb8176036e68580c7849235ba05bc6cb1b1e105c05b40bb884a106c01fc5191af9006e36583f90036000c36586b50d921c241f780bb007e3eac31980671a8a09c46ad40bb883235641388d42807f35041388d56803734fc1388d548007006c001803f05a60b8c05d80c7047a340401090470d6a1acc384840b2402359c93c8423190235a2063c0030d6a1acc063801b0d72206482740bb8036000c35a86b3047e17f42058198809b35a4022c42d1ac900fe172801b80061ad400d82d505ce43bc022401b807e000c192801b1f3a02ec026401b8d6a1acc00d40bb864a1ad435980e71c2a4b8c175403f817600fc16783a6817702ec00186b50d6608f412185fd06ba102c74f40bb800600fc16d82cf0176358c06f80ef01b61b2c36483e7178503be3648b9d072231ba06dc6cb01b5037e35c90c50029036e1fc83f31ac902ee38480bb002a423499d844081771b2435c8b77167a2dec2f68b730c92014c6b88549247642b45ab403f80061ad4359803f0166006e05d801a807f00fc00186b90d9a08bc27f93bb1fce413201fc0030d6a1acc35c86cd007e038c11793bb1fce02f4063c40b0bf900fe001822f007e01368dc8052807f039c01f80b5094d00fe35a86b31c2a1e52001c00302a2013401f86cb0e0a1b2438486cd1ade0ecc1df8d771a720b641ad83ab047a09241b980db1a9e342c0eb8329029634cc08680f31c8e2ae2026c0030d961b2443184db0e0a1c246b783ab047a353c0e3804d027a0d846c8914700d235dc086812b02be34ca026c03f09b61c14384804d021a01a46c8404d8d961b2436683ff07de35fa01fc00301de13e4001804d01de094408988430e621ad438492fd118e09ec06f8d1f049a353c15b923d0d1a0c4c06383ab007e48143c2855122950c4e3668c63159e4d0c1318a4c84f703bc12886cb18a6147c6c842518006054636586c910c503be30686b50006013438492fd118e054484c8d9301de093611e8d6e82a3000c35a8709009a1acc35b831325b21da431640df84f6037a077cd4f0bc6443c6c340df8d6a1c24a88824d0059013600180670ce6364c4ef82b7009a037c2a88c1481bf1b2c06f83c919a9037e4ef806700ae024c41e8801230e306c1a18c16809b019c365804d0ca6191c6708057012620f44009187184901362a88c1d0c9e3082001c021009a037c1b386b50e0a1b2438482d5049209446b78d67000617741148067052203bc377404d86ce1b24172804d004208a40a88d4f05aa0b7482683b91b0e178c6c98e0d208905461b3802105aa054467f836d209a0ee6409848f19b90db62148d4a82a30b94364804d004208a417382d505ba17742ed904d02a209446c48e0d0876360a128c8131a5d0546682848f1a1901361b3836d05ca054417382d50d920b7436586b50e121b341d5802100ba019c1bd825100aa) (ReplayFast.packedGroup 6 0x220453482bd058a44549d7936705fe0e2c1ca84750afa09dc9b1838309b609d2042c4cb14c501fe0228a63007600840118aa7157e282c023c2c106862eea022c04500462bb2022ca630042019c1848119099600ec5318021196a0054049883b1efa20f440a87ab06160bb40228cb126c62eea022c00314c600ec0108015012620f43d5830b05da019c1848119126e16a41038238807f078c0224021a3ea00ec98f8a63007e008403f94811776216441d8f7d10861cc442382e1008e2864440805f14ce0bfc04287bd061e231491e838b07260e5406884750afa0e0c13b84db019d011e051863b008e0ec40108a631776028c31d80470da200ec022c7390b5a011203fc02114c62eec42c883b1efa00fc011803b154e01fc04d8a93232a0cac32280908137008401f8bbb00fe008c44f83b0810b08bc322943280ff000c01d8023154e298c42c88470fa2210c39886d114160b0411a940d27ba3fd4574838b0c8a2a4c2d8822f05fe1bb436386010fba0d442798f20807f2eec04d892f0042298c42c883b108e3df401f83b100fd00fe5318859108e1f44421873100762eac53282c1010a08d47fa8645194a50d45a7402194c6026c011803b00ba183c3048bab169e2b9c5dd8ca50dae0bbc1c885b100422994160936d014e01043e587c70436191441f87b91efa3f3437c872718e100860018a6300ba026c3078b4f00462b9c01d8bab17761b5c1c8803f1fa204043048ca50042028ca82816306c9028e0f1809b0046298c5dd86d10146029405b8ae715924df455b40b78eba2cca052ca630da201743078b4f15ce0e4401f8dba8147298c04d802300762eac0528aa6813700ec98f91f3014607fc0f18a63013602dc5dd86d10176031e30a81c08177000c53185ab041e4eac3eb8a19012620f43d5830b05fe1ab4288823914ae13dc53340b78fae008c5498a0b0126017441e88430f321cc426581b481372eec53187d700460e4404d893315da29ac1ce82550f96215415f83af24a2380c0cd847d04661df4265883524da051c2c0869281370e4453186d70fae008c04d825514164db402081a10f9219140f1828e8137298c3eb80230582282c1ce81a110aa078c928868119f50246a058ae880ff2d3c01d8bab177605a419580a115cd00ee01d91a300a500ee5318bbb016e024401d806710b220f4400807f005a061c0f191a506b101fe5318bbb0076019c05b809105b201fc40387bd071640e4029403b800602dc04882d900fe008c5318bbb02ba00ec9458177169e2b9c6528c9b03c62fcc04d8859107a210c3d5873124ba02ec24d8ca88177008c05d8ae681370574652863b0c1232a438f869d063a0acc1504091812200ec04d409180fe008c5318bbb0da2019c048885905da0bfc41e8843107600b43d5881510163df44958b4f15ce32944038ca70b464e8c22c92d106be3f4467d85e50392133c07683d30086138c39582048177510c4ed8107187502deaa8809b94c600b403f8b32812301fc5318bbb00ce005c41888590e4220f441d8a9f102a3df40168ca526c6329a03fc07f0532014a03fc09114c6019c011807f29f61c840de8aed153e20cc5aa409180a6298c0338bbb0e4206f4a138023157e019c54f883316a501fe53187d7002d01be2d5822480db0e443d487ab1efa1f241a78e0280d32d3c8528b54809f03340bc404d8e3a014a024c7f90fea07bc10480630659011600a82630c760e14019893c807f1ea43d58f7d0f92554c388401b8c1252fa00cc0cd033605e2001c6cb008a0fe4026801900361b2c35a86b30d92000c02788628007013400d80031dd6012400c86b50d661c143848d7f021a10640348d8709b6013ca334003809a006400d86b50d66000c01f804f848217e2001c01900061c1438486a100921b2c36492c510c6361c20f8d8e809b0124365804d1ace10646b9404d809202ec6b284311add012600c801b0d961ad435986c9008a364443185f9048235aa022c019000634d201fc0bb0032000c38287090d421b2c36488631b2635846c78d7f0d0617ca00cc09b00361c14384804d02d60064694810d084a10c469380bb1a49006604d801b00da1c24001804f051a0a1c06a8019008a1c14024803f012236142ca403f8d921b2c62c8d431b2216fc01f4049809a026c00d806d0e12000c027828d04820354144826b02ca04f400c870500fe34dc6af8d311a9a049c0248d7480db091c00d404f8036415c00d809b009a05ac00c8192809b031c00cc0450136006c00186cb0d6a1b2438486cd01ba05b4123816700f60064901801d009e0a34036817b009a0abc134862919ae0a440cf939b07de218c05b8d7880db1c24001828d0d961c14364810d1a42348c69280cb0b7e09cc53c40458136006c00187050e121b3402281a702da091c036806f02ce480c1468d1f1ac23514086827301b501be00d806f0d961b3402e812d01c2316c4f88afd16d6041c0ac8771265d01b60368d91013601b43228f37003601140b680dd0d961b24384802100ce017482a80df01ce062c6948291033e04ca073c3a90006357c4108d1c81bf006c1238d4280db01b404d801b008a05b4382870901c2014ca6f8eeb01be0432070c6cb0d9a04b45db406d8036011406e864500061b2c38286c90e12154c03688c500a6019c2c586a5033e218a036c0030e12)) (q (ReplayFast.packedGroup 6 0x216441d87b5107a1eac1fc803b06f60284029857907220294287817515663bdc8b491432a3e55bc25384991df902961c886d11b763f440f88eef25f2042486740838016010c01d8613002a287437d883d01062b5c5ef94810a96037452a40838f56154459689b5280a2b12021c0a10016184c01d813d010604040688043016e033a021c0530af2184c42c883b108e3df43e8804301963fd491382a50722494414b8a07112a0ebc23e82bf03360a6a021c0530af2184c28f8551014a3dfc152847d00850346001803b002a002c0508083022218ec08580530cea03f4080861301b6216441d8f7d01a2494432290c681b7002c01d80d1016f184c36b86f7107a1eac7e890f08107014c0db8015016e064c04c80d10106036a06ec31f0041036e00186d700a609e400a86750c26036c56b803f807e1d7206dc6130dae1bdc41d8f7d108e0a9492880db0aa619140b940db9fd60b848fa40d1802a0c7c22040b78c2602dc067c0cb014b147c3098551014a48e2065c5a1151d02de02981b7016e152c05d40b78c261b5c37b883d010a02da05dd211004102de5598c4f1469010e1c886d70dee211c3e8883b0f6a3df40218a051122472c1d693f1019a0ae414d40a5951a313c50940a1801600ec01883f30a3e014c05080a50c261bc41fc86f50aa220f43f180ad036e3de45bf84b105ae1362056c37b1dfd029636886d71631028601d931e81030bbc1c8883d1076211c3d58f7d0f6a1f4405092511c06043c7fa83af0cb6197481e81a3057e0a6a005c03b0016008c04088fa810b48440344081827a02044508a9715fa2b341c8851f2532455c52d8f371076211c2a9819b08fa3df43e88ff5019a0a5c14d932b0aae2b748b38020810304f400a8085014a020441d88471efa1ed42f78c7b00874214936804305de1b5c05c87d124c63dfc1c88a5b233202847fa8fbf08fa0a5c0cd85df043a03340ea80f121b50296001851f00a62cd462d8a4b18f21b5c1c88c570c2a4ea2051c47d053502160018015291e021428f8053166a19d436b8c570c2a00fc67d408584d6020441d88471efa1ed43e88085166a240c62d82ef1dde02847fa925124c6380c1708fbf0346087c32d804e810b0054041c31f00d1002e01d8bb70016012e01184ee8017020441d87b5107a1eac051804b04d6002c0418b350b6600c2005c081108e1f4441d87b51efa262c4368c931332380c170939f1fea0a4c005404b8146020442387d110763df4025898b10da324c4de896b1332380c1d68f3722ae066c15f82b908fa153414d404b8102211c3e8883b0f6a20f43d5808304962cd477791cb027e3f4201dc03b00960212051cb6b13e215cc62d4085805a0214048d561137902160168bb7010a00b45994085805a014c0de8085166a0b5c8424085805a020e040883d0f56501427d40819fba390a034c549004100ee02980f9007600b454b86d715f201a492288430e62185457e8721037a2aec24c868d056e550c1e340698a56021c025d54100a500ee001802d00a600ec31b91e48077000c172871f01f22bf403390f3037a40e41c583a12466154c2cb85a5093e0df402540218042447c01d931e808f18ec131866d02fa17d4145403b80463fac01d8081004100ee041804700a600ec33e90a500d2021461d403b807602b4029403b80a6011c01d8bbb0122310461e8483166102460238441010b008438c808501222eea041c03b177600840298719014a02b404193e1014502b65798020814b2eec01d80210e32020c94f8440814716f401d8bbb16aa41641998b5081370bbc1c887ac8077014c5dd809b007628641c882ef00421c6404286fd02ae295a04dc09b0076000c05180210e325414a0f8bbb014a0e445aa8b1f0b6e2d4a052cbbb014a02b45aa8b1f16a62d0430884990db61e8a056c0210e322eec04282ef015a055c63a40ad85de2eec042802103ba1c640ab80a795e601da052d13f0041028e00180210e3254145dd8085194e2d3c051863f19520c9c89f8c7081474964010409b8042014c38c8dcb0042014c38c8085008e2eec50c8a47012301b4a024085829e269a03fc0cd04ed011e9f0802080771d6c010cbbb00060084531803b008e01fc00a408380da47ea023ca63008e02142c78082810b0214023826b0c2e008400b94fb1665011e0238003010a185c5318093107a200402e802105be18f451c8a65230e291a042c3590006008403fc6370575011e00180210cea014a022c38b112d008653180450fae011c010802315cd00865318bbb0da200ec0238021002a024c4218731107a2054033807f00462bb4a1c8ab680ff011c01081b8808f47d40108359007600845318015012620fc5dd86d1008e019c1bb82c516660114531802100ce2eec1bb86d100760054049883b1efa44544218731275e4d9c0d2847504d620f440a875d03d250e476988db0159011e5d58baf0c920bfc161404594c60084033804500fe02140238a69177602441bb404794c600eca7f8bab008e329a042c085177600840228a630146019c04d83768147298c01d80150126211c3e8883d0f322ebc534936d1ed60bfc896409b94c61b4401d8021002a024c41e87ab00fe011441d8f7d102a02441608baf0616445417f86ad071651bc1c0409194c61b4401d8015012620ec7be88430e6220f440a80671456) (ReplayFast.packedGroup 6 0x277c007803f915a0e541c9811900ce21644218731101620f440a83a9002a0c8c36893dd22b61a1c43d8a4d149e03d42d1942f1ffe186a012c8150a62003c9ee8a4d239a293a007cc5f1f823192003c0050da253ec00381a103c6003c59d80c71429003e00281a103c600b4368805d01260ad401f883d0f96152c3d586f30041001e107802d0da20d241c887cb10aa0ebc9288e03034e19142a98de50b2606840f181ff19f6074c0b08f8e800b00b400880051496316c48186d1001e2e540128b35002a0bbc1c880530af2020437b80eb18ae0b049b68609242e001c3e5402580a615e404988470fa220f402e80050022003c5ca8a4b1206316c01180250f2207ec1d6903f26da11f415f82b9034e066c62b829b01d604f40f9810a804b0014049883d004601741c5922104b1003e007805280270d6c012400f9ba200ea002c03b005a014c00281070202024c42387d100ba008c6e8800f036e0b2419c8068801f00140808084800b024c41e87ab005a2054029802300220c34176854900421544975882b11fa003c0c08005074a424c12b801318164e8c606402d804643c4029802300861f5c0228a07005a55bc0238abf0c920d0c45682b705820e2c81c8030808f008c016956f00861f5c0228a070c720a6412582c103660f0479181e30442017454781271fd5011603480530086008c016956f008a154c2b4924927a62afc023823908b9011e02193ab0c7204247ed4045804655bc0238abf008a085c2918ff30982021c8708014808f083c1b781ff034101167ee883b1efa1b4430b8343222a0adc1c5903906e1010e011801109dd00b6008805329f6012a009cc7b002300b4009801100ae014c07b863b0116010a016c04500260044029805701ee00b40d68b1b17b62f7c8ca864f0c8a502c5eb40458026004402b805301ee18ec045812d0225004e0238012808704b403440138046010c2a48021012620f4400805d002601142e084cd09ae014c00885c307da0fdc2a8883b102a1eac13c80490da21d5c17680110126211c3e8883d102a0604910838707160e9412b825f03f601cc2a984471b1a42d465b925b171101261358c2111de2b1417f818124420c341c383a505e6097c1098072808b154404988470fa220f43d586ad0b3e2e2496b8339004604041ea4043808601245ed8bdf00be2f5c3688093107e004417f82f717b219b4022940a8093011c0088093108e1f442a580211056060491080310716012463481fb0aa60ebc6c681a7196d012617f8181070e095c049883d102a200402e819523b9011e00892eb012620ec7be883d10020174023812d1775010e00880418c7e036c02940398a7e0082012c39f03860d02008c011002712a4016401180a616f40088f79004a019c00a8093002620f2012c0111ef203ac4fb80111ef2010422086d70049004617d80eb0de2004401c805d0046183cab7807908aa010c0f691f51462055c5104039a91e0bec01c85bd000a01060118093107a16f4085400585fe0604910800513ce2d2414a8387074a242417a8073196e063c7c0853b0c5645f482b80a101de0d1431340398b7a00ea012c6f7107a16f4009c023021500462de80530022019c00a80250126374c10b883d0b92042a008c01300a606dc113948f01d600440118021145e3faca7f91f48027004c28f80248027014c0db8227291e01a4008c18113ce0a54099400f85fe3de4061400d801a01ba003c6d7107e1bdc7ee87b905d20e4498383230752005430b8fbf0662068c26f800f075e1f243e387cf0f323df4062847d0022148c0a18149023a3f44003801303a214bc25f87f30ac9001e23e829f02fe088c3c287890f1a409c3a2877f0fc21fe412d85650cbe420c2a5852f0c1e19fc40180d30b4e001c04a81f91ed5004623e829f09be068c008400f907e3f7436b83910f720cc40d18fbf028e012402080cd001e3b543c4877d0071003e0078df4809320fc7ee86d707221ee4198814709be068c7df86f7260e0c8c1d480150c2e0a7c23e80491fea1f1c008c0110aca1fcc3b287872969004623e829f09be068c41f86f70a5e200c0e890890c1e004411185a70f19012623e829f019a0124841412786460054029812702af0c8ca47818113ce00142a9945f274a069c180400583022d246d5800504ca2422093c0530646005436b8023063e3de44f38317024e1f2c41f86f70df2183c0fa839d1ebd042e010854904b102b666381bd05b240e43908023021602b4142809705a206f4390843e82a3072c137414f8302556a099ccb7006904b60c08263063e0e14a72845f1b5104ae32483ad242a1f243e686a7102a1cc423041278582060404f83ad034e0e2c65b83888233019c46241138a960082056c0ad2651043e0f6834a8007000ca82410d80062032085c00320390426001836a81fb000c8f240f98006547a07bc0030ce903be001937681d7000c63c40e780061a3a070c0030461037e001921a81bb000c16f40db800643ca067c0030989032e00180f6816f000c8c140ad80060a0a052c0030e15028600186c681071b8c8f04043aade2ab493685ff1676041c4c7403f97b6070451a403b8046002c01d86f100860fe401f851f07e602b201fc0030016184c04186d1007602840298015014a032c54788b10cea00fa052c0030de2002c30980430106))) (q (q (ReplayFast.packedGroup 6 0xedc6dc404391be1c8c02190630041010e46f80bd01c603940038017008a010c8494045870a010e314869e807705140ad815e8053192488a8ffb0979001e0038069028d009619b872e8023015c08980d9014603ec07a907d0ffe033c1fd400780d2014c056948f005200440c78191036e00940108007001e3284417881d0d7a1b1449e810d24ee37a2012c053015a523c008818f004a06ec0ab803b067654dc0af4025870a0e0c12e86c51212055c007401180a602b4a478099012e010c0ab801100a602b4a4780990086055c04b803b06760094a484043800e003c0a283548077111c02980ad291e00ec07b811326ca055c9e1946d00ae49dc19d914907ca02f42cf9113008a0ac435f8043007e180402a80a3246a11ac886402985f221cc1088029070e0d5412e814502be0564484904922c901161c58057028e0e1c36286bf0d860bfc0af844724ee00f441b93010562180406c403b80d200ea01ec38722560e1201dd0a5007a523c0a3803b1b961c8c0ab858d196e063c04b80bd04ba04641c390d70d8a0c140af8da128b500f6056803d028e00ec05794e51b9601140b780490912057c362814502860e0c1058355077a0eec04c8284809300ec0568147015e5394022816f017901160a78f9e807b02b4050403b828e0084003800f011a1b041f1864106aa082c9cc85ce8043051c0104013aa82004a012c14502bd004e7f980ad0046447c01d835b0aa60424009838b007a01bc012805f0a96052404981230a2a01f201ec03b00260ed41c5911f06b6154c0b3803d00f200fc36e87371fa100f6390854b028e04c2009c013207100ee8128013a23e3fcc009802300de0254827854b02ad004e88f8ff300260b8c084816700760bbc7e887a91efa1ed42a991a321ca0e2c8278fd91f9e15b401e403b825a04540238078806f00fc2a8802c8027004c11e83bf233e0b4c390904f00b217ec24687148027004c093401b809215440394013a23e008c022805d01b20b6400980370036012c01cc55100f1006e06c863900ae168c17280a302ce3f4417787af0f521d5c4088f7d095e1864223801b007212cc1008080803718e42a980d900ae168c17280a305b2059c009803701a6006c7e882ef0f5e1ea43ab88110c320804223814902ae0344044904e8037006c916803a808f152c0a34045a23e0b6417282b70046044c06c8167008a042c0288055018a043a022c11302ce01140638113008e01241fa8072808f16748ea4045822639cc400882502d2490c02293d7008d05a601293d72add01f603e8fc682cf3fcc0b381158e4204548d1835b204a413c2b6850482cf1c8408a8101037a063405693471c8e447c08490570f8505963ba885482c7008c55541618a5a15da010c5430041057e2a2802082bb1144010415b88a600820acc44f0041055e2b58020829f15bc01041498ad200820a3c18100410516263802082871324010413389820082096c0ad08d9016605a8058824f03f4029405d80ba1544037411d87220cf2042c0670aa2021208cc307080d028629680a080d3152c2a4808080af015c2a88068800b00149734117800a0c6a089c0050289042e0028a7c821300140eb40f5800a098206cc0050451034e00283c281a300140ad40cf800a199a063c0051a590316002820c8187001408b40a3800a339a050c00517f5025600288a6812700145704085800a2e72040c00517b901e60028b2a80e70014520406f800a2b0a034c005183d019e0028b8a80bf001454e405d800a2b5202bc00518cd012e0028b3c809300145294047800a2a12022c0051511010e0028cf6807f0014613403d800a326201dc00516f500b60028c6e804b0014585401b800a2dda00ac00518d500469cb80bc801f15040104007a5020082002c0070fae0012003c007002202440088c7b005a003c2a480210a46041c029801b000e0014011801104f203dc096818100ce0054903838b14b6154c0a781a721aa03645e0400f80a6001407b800f012600ea007c02d0022315c00d80311076211c7be82e1166a003c1c592211665006e02980ad0009001e00287d70036001c28f805d06a5006e002802301a1002e06682970145001e00287d7000a004400580410022315c00782ff000d003e049883b1efa004462d86d1000a44543c8801b18aa1914a058c52800f024c41e8815002200141c590c5252a0e0412b81d8800b014c00284cb000a001c007802510b220f43d5820f005a0c440808549270e0082012c005004a4eac31c800700ba074c2a4810900410096007806710b220f43d58007000a00b40d081e303fe1524010830b05da46ca007c005034200140078025176a001c2a4802105fe07fc8d94025800a003c03388330059003e00281a103c600b4002800f24da53ec0d08455176a00f418b400f8a3e001e016800714aa0014a7d8c6d034207fc007803d05fe46cc5dd400f800a06840f1800717be00b448c8b3f19f6152c03381d3004218e40844007800a001c018829900ce003c1c592330aa6001c7f98030801f001c01890e5000a06841219038800f0014a7d83a9000e019c00a8859107a210c41d88150e623df400786c10b52277c08c803f004a317c632833f0041003e1d48015000a003c11c935f045e4cdca03840b019e19dc059819c801f019c42c883b1efa20f440a83a9002a) (ReplayFast.packedGroup 6 0x181c2f440a9819a03cc0cd82ef02f202a4195877d0afe214c42a81b10f561ee428b40f583360bbc36e847d0ab6494442988550f561e9c3dc8fd11dde04fc078877b0d2503ce2ce839105de1b749fb8e0310de3f1c85b945f03d207b40f8885300c6087c0cb80cd0f563f4481e80f10ef61e940ea81b105961254783400b81364fdc41a840925d2066c030800a81df306c612864718410396072864f045502c620980b105e103ae59b81071531039ea5e85cc81a7034c20940e5983a30943298c1681c7154c059c0ad0b2900be0698fb4805702cc029401d805e00ac00e85f104ce18ba070c0a5015e03760568052801b00340b14005a4b2001206dc37500090366006914681ab003464940d3801a45a2068cef90009033e7e98004819713d400240c7a8b20012062d13d0009030e5798004817b4abc00240b7801a444a05acfdf000902ce3818004815f3f2c00240ad8e320012055c6e90009029e3738004814b1b9400240a3801a2efa050c00d161902660068974806300340184097801a232a04ac00d1191024e00688cc811b0034467408b801a2a82044c00d170d02160068bc0810300341d3407b801a264a03cc00d133101ce006899e80df00345554069801a2aba033c00d1551017e0068bc880bb00345454059801a28b202bc00d12c101560068a3080a300344684033800a44fc0534011800a014c019837906c6014401e8011214a270c59d8055186500460028053002200cc1bc8363007a2cd44de805518590146002805300660d8c1bc801100a22cd44de8055227e30b2028c00d000a00cc1b180530e3200c489f906b1f96014435d864f28fa015c50a82c10b221a2c2a9825280af00141c8817110710146002803306c60de40288b36809300141238134803f001411e824301fd004600680050092014c008803100660d8c00f804a80a326fc02a807680970034002871900622cec021804b142a546c7b7404b8006012c59c4043800a180c021404b8c92005458d4049800a014c38c803306c60f3402580eb16363f7c35f854b0091012e006800506fe0f3401983790096004401882ef00aa2194028896480ab0014006803100220bbc029871906290146a94811c8097014c0088033009600141b1913f165d012e006800500620e441e6913f148a07b46df92930811011e1bc800480872bcc59b403f828e0e1a01bc14707090046011801100a5007e002871929a10046002913f000a00cc1b1803706f2021c01c85210e3204e474594570b2206ec0088e57028237fc03d822d003e41fc4ec4011800a0de49df8010807b44fc0024039801a00c41c88a8e806f001489f800500660de404380370a42001401983630e323ca42c8914f001a45a44114037800a00cc1bc808706c62a3c56381230e3214548eb807c806700147d080371e1a00cc2e28efd08623c42019c0050e0200ca01bc0371e1900ce7868033006f3c0c2128f10806700140068033004600dc6ee92030fde37643ea8698806f3c3421e8f1080673e84002402da7c2001200dc215214a008c5694017828e0e0a009d3790c76098c49e93cd0e7205dc1c280e7006500460028fcb0dca0f62002c005001b004c029400789621b6c3ab4005806e006c042826b000e0044160800d05fe001402b80450186192404086db0a9248540a390e2800f001c08b4011800e045c00680570036004401f800d00ae006c02181df00710046016803103be012a003c00700221c1c8db40158b3e00543439235104a11948c0401588d653ca002c005001a004c00b40058022001431e800d00ae006c01e8037008e0054018804b01020b0417f8044808f003400b854902660524007c147001d00f601e8036807f154401f403d8022001431e801b001a00f404240438aa2019a01ec05703be045a01dc2ef0dba3f52006c0110c720012003c007007a0034008c01100a500d6083810e802301440348010804b011c2ca400580860012008c007028e004401d8295004a20641c18387055a189432c802102be2d6c0ab814305ea242401a8111157100960a382950076004407580070d8a0be4183800f02be08640ab808d0c4a00d41c28cb7204206f40db8909054e0092028c00700d2051c00887070c86012436282f9001e057c9e1801f10a211dc8c792608093051c40c8383070e4c94156801d10a211dc0c789090b4a055c2c84047887e058200dc00700350116095838b008e0e0a021c5490021003600680dc800b0014008c147002100f6a4780fd11ae022c00b40118022023405580b3016a523c01080fd1f3d0046052804301fa01140088295007600f4362814307060e1c01a82ad071d00f601e803b052a001c007858d031e063465b9057200e4cd401a914301e6089c0778db9021100f636086c32a26057a008c00700221b0436186bb016d00460218007007a00840af86c507060e1c7de800703b6095c1c586bd0292036c2e58369002100f602180fd014a001c024800f0b1a063c65b8dc9220a00f2024c043008a051422b404581fa036c0038157001e008436086c502660574243848b07060e1c8898fbd264a0e2c12b80e10b960042021c0a5000e005c022804302ba00840af849103f90116a0d8387070a1b0c8bb4043800e005c01d82950086063c0c68cb7266a451401a8387028603cc113914902be042406a862b0196)) (q (ReplayFast.packedGroup 6 0xe4409d401d803a3f443d8876f0f521ed41778309027a014c01e803b02463f3c0a9838b034e013425a81470606005a026cfd10f621dbc091815303560bbc3d487b51f9e0e3409280830dc61fa43d981d10d624d04276847b0bc205fa01dc0530af23f443d587c90f521ed47be8c37186623cc77781370dba380c92883911f8641d401081210abe14bc14f81d102fd00767e887b10fca1ea43da82ef0a92014c2a6803d003a136435484b101720e8c010cfd10f561f243d487b51efa3bbc09b8e0324a20e44090847d053e0eb403f83ae803b1334029803d015a3f443d8876f0f521fa4191813d00da04e405786cf003a048c74884ed0852055200ec053007a0e8a004c6bf015d000601680010c9e00240108b670c0e0072010c02d00120004329864f16e218e40028696803b0004016864f0012194c5b88b67003a28840638696803b00042ce802d0c9e00240608047131e47540838b3a8013008c01686530ba61914026801d00122afa00ec645019e429401680470002194c00e898d16ca455450f860723aa041c59c401d805a191402685d3001318dc004400180460074000864f00d2194c55f8637009a0c8c2e986450013032c34d869d00120b5407a80591db9007603980010046011c04383910c9e007456f805302461454202807d0eea154c3e583af034e02ca00ec0010046194c55f83910646174c322804d0c6e1a7417e80f501b2023a007c08715be142c25893f90aa615740074019899e13341ee830c8003000401085db003201542ce82ef0db21e2c0df87a91fa2135c01840198042018c00e80010b3a0bbc32d864f0cba1b641c880191dde042402787c90f4e139403980ee80430004177865d00420e447df803b0f6e1ee43d587cb1b7602a41d6405787e6181c4f140218002167417786d900420cbc3db87a700ab00c425880748043000400e859d05de194c32786d90c8a008401880bd013212c43d387b70106033c023805680430e2c02f93cd00a9007600082ef23f607b43d787a9100a1ed43c5884d2242176c7df84cd0061000619186530c9e174c3228021003a0214051804d0c6e1a7434d82d501ea00042ed85e3019600247a880598e1a020404740098902443c20783e10c59000600e80210c8a193c04286530146013431b869d01ea0b5434d80970002002438690531db5002619180811d9d000600e80210c8a000432780850ca6028c0238079009a18dc34e80f501f6025c004865b0cba175402c81eb03ca032c0388075813201ce01e805280e30bbc36c85d309b6020c05887b700ea3b743d380710ac612dc25c826e80b30bbc18587a90f6a020c05e8098803b00843278653214a017c322863900b21ea400e87b50b56379404682ef2496047c02380730126026405380de81270c8c2e984db0246020c20a85db0bc604e47434059863236ea010c6530c9e174c010804700b20bbc3d482e90f6a024c7df4059a14a36ec0f188b313f250144ef402185de194c32786d90c8a00842ef80931006016490b8553095e027202cc0010c8a1b6432e864f0cb6194c010809305d236ec0f580630bbe087402c8eef05de200c2578fd1012a517c2a9809d8a5e003a04ac197207a03c413e40938db2197432d800100c6177c10e80591dde0e443e58855075e0eb470182bf03360bbc2bf80931fa21ea43ab84e50a5e09da049c13f053501661c882ef0f6e1cd43dc87ab0f4e216c3e58dbb1fa203b470183af075a07ac0cd82bf046609bc3f084b7097615fc2b2402187220bbc7df803b10de1ee40d385530f960eb415b857f004202cc65f40218612013434e8637203e30342a58020804f1ce406c93cc8003194c32786450002009c04280cf00b1009e852805f004e0152004c093214a0252000c2ef0c9e197436c839101e601840008009013a02e441a87b903ee1f2c3c09577075903ce322864f0ca603f407980a707220bbc32d865d0db200647df8eef0bbe046c0848553009e1f243d384af09f9013e1d7804f075903f617786530cb6193c32e86d90c8a03f407f4109a8be013c90b40fda14a0e4402380cf12d6221407e40ff8722011c07f8109004e25bc44580fc8213011c1c8894f01fa27b207fc047072227e44ab80fd80323f3a079c0f3192229740138c8481e742940678a5881df0bbc04c83910cb6193c32e86d90c8a03f407785db065e006449180cf10fd03be04c86d9072203f417786530c9e191407983ad0f921eac18680ff01de041c0678a4481ff011c4e98107186503ce04c86d90cba193c32d839101fa03fc03180191dde194c15b804f0136078c0798c910e722972079c65b01321b641c880fd0cba193c07f806300323bbc027945f05de0ebc3e487ab061a16743d3809b0c8a03cc067854f146d013e0cb804e80331cd43dc885b0f961c4c1d78019075903fe2ce82ef07221b6401d832f10de066c3dd87b910161f2c2f483ad00ca013a07ec59d05de47ec09487a90bb64a12077d0a5009a02640238023019e021c4e889cd12ce18dc0f6869d056e4ba2072c2ef10a6215442d87ab0f721f4418693ed1ddd012607280ee80570124015401f803e00aa07dc249005503d611e802a808f011c01540f388fa13940d180ed100207c40f4852f1ce615941e782030fe102a62ce80f303d207c406680f503da0bbc36e80a900c6019405c87bb1016) (q (ReplayFast.packedGroup 6 0x36000873280070374001400b86ae0082002c05300620004061855101110006004800f05de1b8400886070016015c2ce8005008e0004094804114a9002e00886070b3a003c00280470012003409480150062002c0398c36801b00440078009001a00443038009001e0fcc1a38005008e005606d8052801b041c290860705de0032000c0310002002c20481ed00822592008c007002a004429080530a2a00f461640158012003c1778007005a011c4f8807901aa0004204935124a227840f182b710a6216c10d87ab0fa2093c7e883af240604040d381928023003c0038009002200c40058c5a802300240078007002200540398c86802b00240078011001601d2008c6e105de12c40918405220602fa007c02d000e17bc002800f002200b40028047130a02d40538515165d003e00a84d1002a0014023800f04d6014c29080da801f001400a80b5014e00b40238009001e00b4023895f0a16285a00ac005002303e4029400f806a2b92006d4050fce0fcc00c84d880170004a7b400980a6011c043803d001e001485280f909dd001e8528005808e001c0f0800900a600340058007002200b400a86390009005600a818903be17da00ac1e71381004600580d100a50036003800c801700240038023010e00b40068053007a078404885790016268c4c189a510c20bbc1c886dd0962047499e87a712c6167c06389ae801715e42a8898510ca26dc17783910dba002c08e933d03e21eac40a89651fa2031c4e08321058e10340148ed3089203a4035400d8062154403d40099e4e001e011802d0012003400a8053000e041c08087b90f9600c400292f10176432c0084015800e0024083800d167e01cc61b82ef02023f3c1c58053000a4bc4008c017006e051c362819104fe057a006c009000e041c00680111676001c004810700620394928800101c2317a008c00d0012001c08380310206041409e8053007a00540d3813f029606a40a681ab00220bbc07293e324a21b747778fd9106a0b84328847d0f721f643e583ad0d020b043418443088a006c03284e3079605443584011802200c200ac0070012041c018800d00a600f41d788390f961ee40708014803730c40638a44802b041c01880eb1b5e01da006c009000e041c018810107160e4459d80531636152c00681a701750036018803d002a030c0628b2f142a03ac35f809f0002005c3e38f7d11e900260298009001a00b402e8033151d0036004832300720e2c06286bf0a92005a004c053007a003c00680070012234c08080ba8013002400d812300a600f4007800d01c601f200dc053007a003c006813d00120c8c003810115be006c09c8077013200743088add0056384400f80d70582282200ec13d00b6155200dc323027a182c02d81390aa9003e2908515158d003609e8053007a0024191813901c2006c0068b0315c6182c09184051cf2034c741400d8012014c01e80e10036003c000859b001a031c01d400f81c2069c0078b4d0019003e09e83230272069c00788390131003e091800e80372c2457f8adf00021014091816522f50026004802d151d002601692c2800f001c0168023004a014c01e8023005a001c00e8abf003643c49fa800915a62b1c324911510a6215440a87b91f9e1ab417686190c362acc2258257007d0026029803d004600b40038009003a2afc00d90f1004600b49fa8551156a15242a8850b0962048c94d85610ac62b04045889101a244549588abb10aa0b1415e802907a21dd200dc039003600e4019c551006500e601c8ad680674a9c562401d80a6031c004c0070502008c0048007008600740298ad7140e00c4062803301560714547404380ce283457e82c100a6031401980ab025e2a5a00ec007003a180c0298033818a030c0558b0300de00ec54c401d800e014c01e80c5015600742858ae3006602640218a90803b0314055803d1cb2421c748801d0aa22a340918ae30066010e0e28a08803b008c016805d02460262004c023000e0074003802d001200969618a8e80130094003800900a6030c01dc03b05820fa201dc12f08b9009600390f0803b00c400dc5510115003e2e980010c16101474991791d050026029802d000e16f401e813d018a1af4011801b01822c240078068800f00b4004800700621544050400980a600b400e80ad0a92051c00480b6803b00740038053005a2cec0028015142a009459c8639166a2c6c021804b08d6490a012cb3b002a285416080ad16360024022401581a2031c58d8b351672010c324801480232cec002804d004a285416083090c722c6c59c8499008a152c00886c300761e7c073404d96760344012cb1b166a1264025401d800e00b45da400785de0074018800700a201cc04c81230dc612c428591030eda1edc3f5815302aa3f3c04184eb09da066c064829d08f607bc3fb85490a9a159a003c01d0062001c3d49404800f1b7400e803105de1ed43f4802500a600f404c800702463f3c04184b1220613ac1cc839703a213b43b685610bc2054c0aa80c902fd00ee0a3818e804b0074018850b00e900767e887a90f561ed43e4801d009a0074012850b00a6154401e8bee804b00747e887ab0f921ea43da82ef064604f40268053015a00f4057803b0272029435f81231f9e020c631838b0706005c95b80250bae0614724404d9dde) (ReplayFast.packedGroup 3 0x23000e0384000800b0006011c4df4003801600046318c53000a00240168b3729ee191400180cf149a07b441a8053024600f403b4003800a00046318b370722314c0048c5f13be4cf40018a4c801700b40238009000a0004006800f129627a40058b62801f000450d83f3001a002400282ef001e4fdc974840901364aac41a8dbb033611f414b80cd00c21ebc3d48183100a1ed43fa8fbf2106171a007c009000207b400785511479003e0f1800d008e0014007834d002600bc013400f80020024029855101ee26b402494f68017041c23f85490015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31024 : (runProg 6 (evenMask 217) (s31024,get4 s31024 0) p31024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h64 h78 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u100 := (R u36 Z1818 36)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R Z4902 u127 127),Z897,Z897⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5733 u102 102),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨Z2665,(R Z6876 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4221,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z5307,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5801 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,(R Z7270 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z440,(R Z4564 u106 106),Z440,Z440⟩,⟨(R u121 Z1276 121),Z5410,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2240 u108 108),(R Z5990 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7746 u28 28) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4800,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5600 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2461,Z6626,Z2461,Z2461⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z5219,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1824 36),(R (R Z5749 u102 102) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2746,(R Z6899 u116 116),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z305 7),Z4289,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R Z5341 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5821,Z2076,Z2076⟩,⟨Z2928,(R Z7444 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z499,Z4602,Z499,Z499⟩,⟨(R Z1340 u94 94),(R Z5457 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2257 36),Z6114,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u126 Z3306 126),(R Z7778 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4836,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),Z5619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2515 57),(R Z6744 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z5266 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1842 36),(R Z5765 u106 106),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u126 Z2816 126),(R Z7036 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5370 u102 102),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,Z4651,Z548,Z548⟩,⟨Z1379,Z5473,Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),Z6374,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,(R (R Z7813 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z802,(R Z4864 u106 106),Z802,Z802⟩,⟨(R Z1653 u94 94),Z5640,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6791 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4005 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R Z5284 u127 127),Z1056,Z1056⟩,⟨(R u46 Z1926 46),(R Z5781 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2849,(R Z7198 u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z367 71),(R Z4527 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1223,Z5388,Z1223,Z1223⟩,⟨Z2198,(R Z5861 u127 127),Z2198,Z2198⟩,⟨(R u57 Z3033 57),(R Z7676 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,Z4771,Z577,Z577⟩,⟨(R u84 Z1428 84),(R Z5493 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2418,(R Z6526 u116 116),Z2418,Z2418⟩,⟨Z3422,(R Z7848 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z859,Z4884,Z859,Z859⟩,⟨(R u65 Z1701 65),(R Z5717 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R (R Z6846 u28 28) u116 116),Z2629,Z2629⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3783,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z5199,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1805,(R (R Z5737 u102 102) u127 127),Z1805,Z1805⟩,⟨Z2671,(R Z6883 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4239,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5312 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z5807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7278,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4571 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1288,(R Z5416 u127 127),Z1288,Z1288⟩,⟨Z2245,(R Z6014 u108 108),Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4806,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5604 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2488,Z6650,Z2488,Z2488⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z947 84),(R Z5237 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1828 36),(R Z5753 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2761,Z6912,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5346,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u102 102),Z5825,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2940 57),(R Z7483 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,(R Z4618 u127 127),Z515,Z515⟩,⟨Z1358,(R Z5461 u102 102),Z1358,Z1358⟩,⟨Z2261,(R Z6154 u108 108),Z2261,Z2261⟩,⟨Z3323,(R Z7787 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z764,(R Z4852 u102 102),Z764,Z764⟩,⟨Z1606,(R Z5624 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z5270 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1877,(R Z5769 u106 106),Z1877,Z1877⟩,⟨Z2827,(R Z7051 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),Z4445,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1204 u20 20),(R Z5374 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5846 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7598,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z555,(R Z4671 u127 127),Z555,Z555⟩,⟨Z1389,Z5479,Z1389,Z1389⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6418,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3376,(R Z7823 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4868,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u94 94),Z5647,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2607 u116 116),(R Z6814 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5288,Z1072,Z1072⟩,⟨(R u46 Z1933 46),(R (R Z5785 u106 106) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2855,Z7224,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),(R Z4539 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,Z5392,Z1228,Z1228⟩,⟨Z2210,(R Z5865 u127 127),Z2210,Z2210⟩,⟨(R u121 Z3048 121),(R Z7714 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z584,Z4777,Z584,Z584⟩,⟨Z1432,Z5497,Z1432,Z1432⟩,⟨Z2428,(R Z6550 u28 28),Z2428,Z2428⟩,Z3428⟩,⟨⟨Z873,Z4889,Z873,Z873⟩,⟨Z1712,(R Z5721 u102 102),Z1712,Z1712⟩,⟨Z2637,Z6856,Z2637,Z2637⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5207 u127 127),Z907,Z907⟩,⟨(R Z1815 u100 100),(R Z5741 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2678 36),Z6889,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4269 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),Z5318,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2912,(R (R Z7288 u108 108) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u78 Z477 78),(R Z4579 u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2249,Z6054,Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7761 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4811,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1560,(R Z5609 u106 106),Z1560,Z1560⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z6694 u108 108) u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5244,Z958,Z958⟩,⟨(R u36 Z1832 36),(R Z5757 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2769 u125 125),(R Z6980 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4332 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5351 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z5829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7562 u108 108) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4635,Z535,Z535⟩,⟨(R Z1364 u28 28),(R Z5465 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2297 46),(R Z6218 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u14 14),(R Z4856 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5629,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5274 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1911,(R (R Z5773 u106 106) u127 127),Z1911,Z1911⟩,⟨Z2834,(R Z7097 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z344 7),(R Z4465 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5378 u106 106),Z1210,Z1210⟩,⟨(R u46 Z2147 46),(R Z5851 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3019 57),(R Z7614 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z564,Z4683,Z564,Z564⟩,⟨Z1393,Z5483,Z1393,Z1393⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6446,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3386,(R Z7830 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z827 1),Z4872,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R (R Z5709 u102 102) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),Z6822,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4035,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u46 Z1942 46),Z5790,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2864,(R (R Z7253 u28 28) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4551 u102 102) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1244 57),Z5397,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2226,Z5869,Z2226,Z2226⟩,⟨Z3071,(R (R Z7728 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z594 u108 108),Z4782,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1436,Z5503,Z1436,Z1436⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6566 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3439⟩,⟨⟨Z884,(R Z4893 u127 127),Z884,Z884⟩,⟨(R u36 Z1724 36),(R Z5725 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2656,(R Z6861 u116 116),Z2656,Z2656⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z5214,Z915,Z915⟩,⟨(R u36 Z1820 36),(R Z5745 u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6893,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4275 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1141 7),Z5322,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2042 36),(R Z5816 u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2924,(R (R Z7360 u28 28) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4588 u106 106) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1336 u94 94),(R Z5442 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2253 36),Z6074,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 Z3302 126),(R (R Z7766 u28 28) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4832,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,(R Z5613 u106 106),Z1572,Z1572⟩,⟨(R (R Z2506 u108 108) u110 110),Z6731,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5260 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1836 36),(R Z5761 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2803 126),(R Z7012 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R Z5366 u102 102),Z1184,Z1184⟩,⟨(R u57 Z2099 57),(R Z5836 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),(R Z7589 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4646 u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1370,(R Z5469 u106 106),Z1370,Z1370⟩,⟨Z2310,(R Z6342 u116 116),Z2310,Z2310⟩,⟨Z3351,(R Z7808 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z798 78),(R Z4860 u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1640,Z5636,Z1640,Z1640⟩,⟨(R u121 Z2551 121),(R Z6783 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),Z5279,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1921 u102 102),(R Z5777 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2840,(R (R Z7168 u108 108) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z363 71),(R Z4518 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5382,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2160 u58 58),(R Z5856 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3029 57),(R (R Z7628 u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4711,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1424,(R Z5487 u127 127),Z1424,Z1424⟩,⟨Z2407,(R Z6478 u108 108),Z2407,Z2407⟩,⟨Z3412,(R Z7839 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z847 65),Z4876,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R (R Z5713 u102 102) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6840 u28 28),Z2619,Z2619⟩,Z3660⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4211 u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5301,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5795 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u127 127),(R Z7263 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4559 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5405,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2236 u108 108),Z5954,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7737 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4789 u106 106),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5507 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,Z3470⟩,⟨⟨(R Z888 u20 20),Z4898,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5729 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2661 u116 116),Z6866,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z4903 u127 127),Z899,Z899⟩,⟨Z1765,(R Z5734 u102 102),Z1765,Z1765⟩,⟨Z2667,(R Z6878 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5309 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z5803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z7274 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z443,(R Z4565 u106 106),Z443,Z443⟩,⟨(R u121 Z1277 121),(R Z5411 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7749 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4802 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5601 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u46 Z2465 46),Z6634,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5220,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1825 36),(R Z5750 u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2749,Z6900,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z308 7),Z4291,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),(R Z5342 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5822 u127 127),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2929 u116 116),(R (R Z7449 u28 28) u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z503,Z4609,Z503,Z503⟩,⟨Z1341,(R Z5458 u102 102),Z1341,Z1341⟩,⟨Z2258,Z6126,Z2258,Z2258⟩,⟨(R Z3315 u127 127),Z7779,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4849 u102 102) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5620,Z1584,Z1584⟩,⟨(R u57 Z2518 57),(R Z6746 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R (R Z5267 u102 102) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1843 36),(R Z5766 u106 106),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2821 u102 102),Z7038,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4432 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R Z5371 u102 102),Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R Z5842 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R Z7594 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z550,Z4659,Z550,Z550⟩,⟨Z1384,Z5475,Z1384,Z1384⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6386 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,(R Z7814 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z803,(R Z4865 u106 106),Z803,Z803⟩,⟨(R Z1654 u94 94),Z5641,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6799,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3612⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),Z5285,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1928,(R (R Z5782 u106 106) u127 127),Z1928,Z1928⟩,⟨Z2850,Z7199,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4529 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z5389 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2200,(R Z5862 u127 127),Z2200,Z2200⟩,⟨(R u57 Z3034 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z578,(R Z4773 u102 102),Z578,Z578⟩,⟨(R u84 Z1429 84),Z5494,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2420,(R Z6534 u28 28),Z2420,Z2420⟩,⟨Z3424,(R (R Z7849 u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z864,Z4886,Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5718 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6848,Z2632,Z2632⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z5200,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1808,(R Z5738 u102 102),Z1808,Z1808⟩,⟨(R u36 Z2672 36),Z6886,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4241,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),Z5314,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z5808,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7283 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4575 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5417 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2246,(R Z6022 u116 116),Z2246,Z2246⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4807,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R Z5606 u102 102),Z1553,Z1553⟩,⟨Z2489,(R Z6658 u108 108),Z2489,Z2489⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z5239,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1829 36),(R Z5754 u106 106),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2764,Z6924,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),(R Z4327 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5347,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z5826,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2941 57),(R (R Z7484 u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z518,Z4625,Z518,Z518⟩,⟨Z1361,(R Z5462 u102 102),Z1361,Z1361⟩,⟨(R u36 Z2262 36),(R Z6162 u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3325,(R Z7791 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z775,(R Z4853 u102 102),Z775,Z775⟩,⟨Z1614,Z5626,Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z6756,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z5271 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,(R Z5770 u106 106),Z1879,Z1879⟩,⟨Z2828,Z7071,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z340 7),Z4448,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5375 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u106 106),Z5847,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7601 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,Z4673,Z557,Z557⟩,⟨Z1390,(R Z5480 u127 127),Z1390,Z1390⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6422,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3382,(R Z7825 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z821 1),Z4869,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1663 1),(R Z5649 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z6815,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4022,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5289,Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R Z5786 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2857,(R Z7244 u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),(R Z4543 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1232,Z5393,Z1232,Z1232⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨(R u121 Z3058 121),(R Z7716 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z586,Z4778,Z586,Z586⟩,⟨Z1433,(R Z5498 u127 127),Z1433,Z1433⟩,⟨Z2429,(R (R Z6554 u28 28) u108 108),Z2429,Z2429⟩,Z3430⟩,⟨⟨Z881,Z4890,Z881,Z881⟩,⟨(R u36 Z1715 36),(R Z5722 u102 102),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2638,Z6858,Z2638,Z2638⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5211 u102 102),Z908,Z908⟩,⟨(R Z1816 u100 100),(R (R Z5742 u102 102) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2680 36),Z6890,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4271 u102 102),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1135 7),Z5319,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5813 u127 127),Z2030,Z2030⟩,⟨Z2913,(R Z7292 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u78 Z478 78),(R Z4582 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1316,Z5437,Z1316,Z1316⟩,⟨(R u36 Z2250 36),Z6058,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7763 u28 28) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4827 u102 102),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1562,(R Z5610 u106 106),Z1562,Z1562⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6710 u116 116),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5246 u127 127),Z961,Z961⟩,⟨(R u36 Z1833 36),(R Z5758 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2770 u125 125),(R Z6992 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4334,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5363 u102 102) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5831 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),(R Z7566 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4637,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1365 u28 28),(R Z5466 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),(R Z6226 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3337,(R Z7799 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z795 78),(R Z4857 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1637,(R Z5631 u127 127),Z1637,Z1637⟩,⟨(R u121 Z2547 121),(R Z6762 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5275 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,(R Z5774 u106 106),Z1914,Z1914⟩,⟨Z2836,(R Z7154 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z360,(R (R Z4514 u102 102) u106 106),Z360,Z360⟩,⟨(R u84 Z1213 84),(R Z5379 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2149 46),(R Z5852 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3020 57),Z7615,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4691 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1421,Z5484,Z1421,Z1421⟩,⟨Z2401,Z6450,Z2401,Z2401⟩,⟨Z3388,Z7831,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4873,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R (R Z5710 u102 102) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,Z6832,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R Z5297 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5792,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2872 u127 127),(R Z7254 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4553 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),Z5398,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,(R Z5870 u127 127),Z2230,Z2230⟩,⟨Z3079,(R Z7729 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z595 u108 108),(R Z4783 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1437 84),Z5504,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6570,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3441⟩,⟨⟨(R Z885 u20 20),Z4894,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1726 36),(R Z5726 u102 102),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2658,Z6862,Z2658,Z2658⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨(R u36 Z1821 36),(R (R Z5746 u102 102) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6894,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4278,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),Z5324,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5817,Z2044,Z2044⟩,⟨(R Z2925 u116 116),Z7382,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z493,Z4591,Z493,Z493⟩,⟨(R Z1337 u94 94),(R (R Z5454 u102 102) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨(R u126 Z3303 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4833,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),(R Z5614 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5261 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1837 36),(R Z5762 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2807 126),Z7016,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4367 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1186,(R Z5367 u102 102),Z1186,Z1186⟩,⟨(R u57 Z2100 57),(R Z5837 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),(R Z7590 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4647 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1373,(R Z5470 u106 106),Z1373,Z1373⟩,⟨Z2332,Z6354,Z2332,Z2332⟩,⟨Z3352,(R Z7810 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z799 78),(R Z4861 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1641,(R Z5637 u127 127),Z1641,Z1641⟩,⟨Z2556,Z6786,Z2556,Z2556⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),Z5281,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1922 u102 102),(R (R Z5778 u106 106) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2842,(R Z7172 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R Z4521 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),Z5383,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,Z5857,Z2189,Z2189⟩,⟨(R u57 Z3030 57),(R Z7630 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,(R Z4719 u127 127),Z573,Z573⟩,⟨(R u84 Z1425 84),Z5488,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2409,(R Z6486 u116 116),Z2409,Z2409⟩,⟨Z3413,(R Z7843 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),Z4877,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R Z5714 u102 102) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z6841 u28 28),Z2620,Z2620⟩,Z3661⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4213 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1105,(R Z5302 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5796,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),Z7266,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4560 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u108 108),Z5962,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7739 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4792,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1443,(R Z5508 u127 127),Z1443,Z1443⟩,⟨(R u46 Z2455 46),Z6610,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3471⟩,⟨⟨(R u84 Z891 84),Z4899,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5730 u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2662 u116 116),(R Z6867 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5197 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1773 36),(R Z5735 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2668,(R (R Z6879 u108 108) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4229,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z5310,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),Z5804,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,Z7275,Z2897,Z2897⟩⟩,⟨⟨Z454,(R Z4567 u106 106),Z454,Z454⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5412,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2243,Z6002,Z2243,Z2243⟩,⟨(R u126 Z3200 126),(R (R Z7750 u28 28) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4803 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5602 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u46 Z2467 46),(R Z6638 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5221 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z1826 36),(R (R Z5751 u102 102) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,Z6909,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z309 7),Z4303,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5343,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5823,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2930 u116 116),(R (R Z7451 u28 28) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z512,Z4610,Z512,Z512⟩,⟨Z1352,(R Z5459 u102 102),Z1352,Z1352⟩,⟨(R u36 Z2259 36),Z6138,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3319,(R Z7780 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4850 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),Z5622,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2525 57),Z6749,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R Z5268 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1844 36),(R (R Z5767 u106 106) u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2825,Z7042,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4434,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R (R Z5372 u102 102) u127 127),Z1202,Z1202⟩,⟨(R u121 Z2125 121),Z5843,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4663,Z551,Z551⟩,⟨Z1385,Z5476,Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6394 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,(R Z7815 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z809 u79 79),(R Z4866 u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1655 u94 94),(R Z5642 u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6808 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4009 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),Z5286,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u46 Z1929 46),(R Z5783 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2852,(R Z7200 u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),(R Z4531 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),Z5390,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,Z5863,Z2202,Z2202⟩,⟨(R u121 Z3046 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z580,(R Z4774 u106 106),Z580,Z580⟩,⟨Z1430,Z5495,Z1430,Z1430⟩,⟨Z2423,(R Z6538 u28 28),Z2423,Z2423⟩,⟨Z3425,(R (R Z7851 u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z869,Z4887,Z869,Z869⟩,⟨(R u65 Z1704 65),(R Z5719 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z6849,Z2634,Z2634⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5202,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1813 u100 100),(R Z5739 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2674 36),Z6887,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4243,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5316 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z5809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7285 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z469,(R Z4576 u106 106),Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5432 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u36 Z2247 36),Z6026,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3231,(R (R Z7759 u28 28) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4809,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1558,(R (R Z5607 u102 102) u127 127),Z1558,Z1558⟩,⟨Z2490,(R Z6666 u116 116),Z2490,Z2490⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5241,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1830 36),(R Z5755 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2766 u125 125),(R Z6961 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4329 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5348,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5827 u127 127),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),(R Z7488 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z522,Z4627,Z522,Z522⟩,⟨(R Z1362 u28 28),(R (R Z5463 u102 102) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R Z6194 u28 28),Z2295,Z2295⟩,⟨Z3326,(R (R Z7792 u108 108) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z777,(R Z4854 u102 102),Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5272 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1893,(R Z5771 u106 106),Z1893,Z1893⟩,⟨Z2829,(R Z7078 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),Z4457,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R Z5376 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2141 46),(R Z5849 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7602,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z559,Z4679,Z559,Z559⟩,⟨Z1391,Z5481,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6434 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3384,(R Z7827 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),Z4870,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5651 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z6816 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4025,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5291 u127 127),Z1077,Z1077⟩,⟨Z1937,(R (R Z5787 u106 106) u127 127),Z1937,Z1937⟩,⟨Z2858,(R Z7248 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z396 1),(R Z4547 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨Z2213,(R Z5867 u127 127),Z2213,Z2213⟩,⟨(R u121 Z3059 121),(R Z7723 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z589,Z4780,Z589,Z589⟩,⟨(R u84 Z1434 84),Z5500,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2432,(R Z6558 u28 28),Z2432,Z2432⟩,Z3433⟩,⟨⟨Z882,Z4891,Z882,Z882⟩,⟨Z1720,(R Z5723 u102 102),Z1720,Z1720⟩,⟨Z2651,(R Z6859 u108 108),Z2651,Z2651⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5212 u106 106),Z909,Z909⟩,⟨Z1817,(R Z5743 u102 102),Z1817,Z1817⟩,⟨(R u36 Z2683 36),(R Z6891 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4273 u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u7 Z1137 7),Z5320,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z5814,Z2038,Z2038⟩,⟨Z2914,Z7312,Z2914,Z2914⟩⟩,⟨⟨Z480,(R Z4583 u106 106),Z480,Z480⟩,⟨Z1317,Z5438,Z1317,Z1317⟩,⟨(R u36 Z2251 36),(R Z6062 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4828 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,(R Z5611 u106 106),Z1563,Z1563⟩,⟨(R (R Z2503 u108 108) u110 110),Z6713,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5258 u102 102) u106 106),Z969,Z969⟩,⟨(R u36 Z1834 36),(R Z5759 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2771 u125 125),(R (R Z6997 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4339,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5364 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),(R Z7576 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4639,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1366 u28 28),(R Z5467 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2304 46),Z6318,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3339,(R Z7801 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4858 u102 102) u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1638,Z5632,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6772,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5276 u106 106) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1919 u102 102),(R Z5775 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2838,(R Z7156 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4515 u102 102) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R Z5380 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2151,Z5854,Z2151,Z2151⟩,⟨(R u57 Z3021 57),(R Z7616 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4697,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1422 84),Z5485,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z6462,Z2402,Z2402⟩,⟨Z3390,(R Z7832 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4874,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5711 u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2614,(R Z6835 u108 108),Z2614,Z2614⟩,Z3656⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4191,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5298,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2873 u127 127),(R (R Z7255 u28 28) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4554 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R Z5402 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2232,(R Z5871 u127 127),Z2232,Z2232⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7732 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),Z4786,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5505 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6586 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3443⟩,⟨⟨(R Z886 u20 20),Z4895,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1729,(R Z5727 u102 102),Z1729,Z1729⟩,⟨Z2659,Z6864,Z2659,Z2659⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5216,Z932,Z932⟩,⟨(R u36 Z1822 36),(R Z5747 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6896,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4283,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1146 7),Z5325,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2047 36),Z5819,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2926 u116 116),(R Z7413 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z496,Z4594,Z496,Z496⟩,⟨Z1338,(R Z5455 u102 102),Z1338,Z1338⟩,⟨Z2255,(R Z6086 u108 108),Z2255,Z2255⟩,⟨(R u126 Z3304 126),(R Z7772 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4834,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),(R Z5615 u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2509 57),Z6737,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z5263 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1838 36),(R Z5763 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u126 Z2809 126),(R Z7025 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4427 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1191,(R Z5368 u102 102),Z1191,Z1191⟩,⟨(R u57 Z2102 57),Z5839,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),(R Z7591 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R Z4648 u127 127),Z546,Z546⟩,⟨Z1374,(R Z5471 u106 106),Z1374,Z1374⟩,⟨Z2336,Z6358,Z2336,Z2336⟩,⟨Z3353,Z7811,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z800 78),(R Z4862 u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1642,Z5638,Z1642,Z1642⟩,⟨Z2560,(R Z6789 u108 108),Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,⟨(R u93 Z1051 93),Z5282,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1923,(R Z5779 u106 106),Z1923,Z1923⟩,⟨Z2843,Z7191,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z365 71),(R Z4523 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1221 84),Z5384,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,Z5858,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z7631,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R Z4727 u127 127),Z574,Z574⟩,⟨Z1426,Z5491,Z1426,Z1426⟩,⟨Z2413,Z6502,Z2413,Z2413⟩,⟨Z3415,(R (R Z7844 u108 108) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R Z4882 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R Z5715 u102 102) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6843 u28 28),Z2623,Z2623⟩,Z3663⟩⟩,⟨⟨⟨Z194,(R Z4215 u106 106),Z194,Z194⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z5799,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7267,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R Z4562 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5407 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u108 108),Z5970,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7743 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4793,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1485 93),(R (R Z5598 u102 102) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u46 Z2456 46),(R Z6614 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3472⟩,⟨⟨(R u84 Z892 84),(R Z4900 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5731 u102 102) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2663 u116 116),Z6868,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R Z5198 u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,(R Z5736 u102 102),Z1803,Z1803⟩,⟨(R u36 Z2669 36),(R Z6881 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4231,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5311 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5806 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7276 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z456,(R Z4568 u106 106),Z456,Z456⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5415,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2244 36),Z6010,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z3201 126),(R Z7751 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4804,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5603 u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u46 Z2469 46),(R Z6646 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5236 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1827 36),(R (R Z5752 u102 102) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2758,Z6911,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z310 7),Z4308,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5344,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5824,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z2939 57),(R Z7470 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4614,Z514,Z514⟩,⟨Z1355,(R Z5460 u102 102),Z1355,Z1355⟩,⟨(R u36 Z2260 36),Z6142,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3321,(R Z7783 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4851 u102 102),Z758,Z758⟩,⟨(R (R Z1604 u79 79) u127 127),Z5623,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2530,Z6753,Z2530,Z2530⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R Z5269 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z5768 u106 106),Z1871,Z1871⟩,⟨Z2826,(R Z7049 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4436,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R Z5373 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7596 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z553,Z4666,Z553,Z553⟩,⟨Z1388,Z5478,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6410 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3375,(R Z7817 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4867 u106 106) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1656 u94 94),Z5644,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6811,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1067 93),Z5287,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1931,(R Z5784 u106 106),Z1931,Z1931⟩,⟨Z2854,(R Z7217 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),(R Z4535 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5391,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R Z7701 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z583,Z4775,Z583,Z583⟩,⟨(R u84 Z1431 84),Z5496,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2425,(R Z6542 u28 28),Z2425,Z2425⟩,⟨Z3427,(R Z7852 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z871,(R Z4888 u127 127),Z871,Z871⟩,⟨Z1706,(R Z5720 u102 102),Z1706,Z1706⟩,⟨Z2635,Z6853,Z2635,Z2635⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z5206,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R Z5740 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2677,Z6888,Z2677,Z2677⟩⟩,⟨⟨Z247,(R Z4251 u127 127),Z247,Z247⟩,⟨Z1129,(R Z5317 u106 106),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5810 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2908,(R Z7287 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z472 78),(R Z4577 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5433 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7760 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4810,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1559,(R Z5608 u106 106),Z1559,Z1559⟩,⟨Z2500,(R Z6682 u116 116),Z2500,Z2500⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5243,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1831 36),(R Z5756 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2767 u125 125),Z6965,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4331 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5349,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z529,Z4628,Z529,Z529⟩,⟨(R Z1363 u28 28),(R Z5464 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2296 46),Z6202,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3333,(R Z7796 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z779 u14 14),(R Z4855 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6760 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5273 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,(R Z5772 u106 106),Z1908,Z1908⟩,⟨Z2830,(R Z7080 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4460,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R Z5377 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2143 46),Z5850,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3018,(R Z7603 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z561,Z4681,Z561,Z561⟩,⟨Z1392,Z5482,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6442 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3385,(R (R Z7828 u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),Z4871,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),(R (R Z5708 u102 102) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,Z6817,Z2611,Z2611⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,⟨Z1079,Z5293,Z1079,Z1079⟩,⟨(R u46 Z1939 46),(R (R Z5788 u106 106) u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2863,(R Z7249 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4549 u102 102) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5396 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2214,(R Z5868 u127 127),Z2214,Z2214⟩,⟨(R u121 Z3060 121),(R Z7727 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,Z4781,Z593,Z593⟩,⟨(R u84 Z1435 84),(R Z5502 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2438,(R (R Z6562 u28 28) u116 116),Z2438,Z2438⟩,Z3437⟩,⟨⟨Z883,Z4892,Z883,Z883⟩,⟨(R u36 Z1723 36),(R (R Z5724 u102 102) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2655,Z6860,Z2655,Z2655⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z5213,Z910,Z910⟩,⟨(R u36 Z1819 36),(R Z5744 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2719,Z6892,Z2719,Z2719⟩⟩,⟨⟨(R u78 Z287 78),(R Z4274 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1139 7),Z5321,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2041 36),(R Z5815 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2920,(R Z7322 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4587 u106 106) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1328,Z5440,Z1328,Z1328⟩,⟨Z2252,Z6070,Z2252,Z2252⟩,⟨(R u126 Z3301 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4829,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,(R Z5612 u106 106),Z1571,Z1571⟩,⟨(R Z2504 u110 110),Z6724,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5259 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1835 36),(R (R Z5760 u106 106) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2800 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4347,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5365 u102 102),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5834 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z543,Z4640,Z543,Z543⟩,⟨Z1368,(R Z5468 u106 106),Z1368,Z1368⟩,⟨Z2306,(R Z6334 u108 108),Z2306,Z2306⟩,⟨Z3341,(R Z7804 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z797 78),(R Z4859 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1639,Z5635,Z1639,Z1639⟩,⟨(R u121 Z2550 121),Z6782,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5277,Z1023,Z1023⟩,⟨(R Z1920 u102 102),(R Z5776 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2839,(R Z7163 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4516 u102 102) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R (R Z5381 u106 106) u127 127),Z1217,Z1217⟩,⟨(R u46 Z2154 46),Z5855,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3022 57),(R Z7627 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4709,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1423,Z5486,Z1423,Z1423⟩,⟨Z2404,Z6466,Z2404,Z2404⟩,⟨Z3397,(R Z7837 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z845 65),(R Z4875 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z5712 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2617,(R Z6839 u28 28),Z2617,Z2617⟩,Z3658⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4195,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5299,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2875 u127 127),Z7262,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4555 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,(R Z5872 u127 127),Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7733 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4788 u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1439,Z5506,Z1439,Z1439⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6594 u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3469⟩,⟨⟨(R Z887 u20 20),Z4896,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,(R Z5728 u102 102),Z1732,Z1732⟩,⟨(R Z2660 u116 116),(R Z6865 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5218,Z935,Z935⟩,⟨(R u36 Z1823 36),(R Z5748 u102 102),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6897 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4284,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5326 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z5820,Z2064,Z2064⟩,⟨(R Z2927 u116 116),(R Z7440 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z497,Z4599,Z497,Z497⟩,⟨(R Z1339 u94 94),(R Z5456 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2256 36),(R Z6094 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3305 126),(R Z7774 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4835,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1580 93),(R (R Z5616 u106 106) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z5264 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1839 36),(R Z5764 u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u126 Z2813 126),(R (R Z7032 u108 108) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4429 u106 106),Z334,Z334⟩,⟨Z1196,(R Z5369 u102 102),Z1196,Z1196⟩,⟨Z2105,Z5840,Z2105,Z2105⟩,⟨(R u121 Z2957 121),(R Z7592 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,Z4649,Z547,Z547⟩,⟨Z1375,(R (R Z5472 u106 106) u127 127),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z6370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R Z7812 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z801,(R Z4863 u106 106),Z801,Z801⟩,⟨Z1649,Z5639,Z1649,Z1649⟩,⟨Z2576,Z6790,Z2576,Z2576⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),Z5283,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1925,(R Z5780 u106 106),Z1925,Z1925⟩,⟨Z2848,(R Z7192 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R Z4524 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,Z5387,Z1222,Z1222⟩,⟨Z2196,Z5860,Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,Z4769,Z575,Z575⟩,⟨Z1427,Z5492,Z1427,Z1427⟩,⟨Z2415,(R Z6518 u108 108),Z2415,Z2415⟩,⟨Z3417,(R Z7845 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z856 65),Z4883,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,(R (R Z6844 u28 28) u108 108),Z2626,Z2626⟩,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4217,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R Z5306 u127 127),Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z5800,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,(R Z7268 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z428 65),(R Z4563 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5409,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2239 u108 108),Z5978,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7744 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z632 78),Z4797,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1487 93),(R Z5599 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 Z2458 46),(R Z6622 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3489⟩,⟨⟨(R u84 Z894 84),Z4901,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5732 u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2664 u116 116),(R Z6874 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31024 ok31024)
