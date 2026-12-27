import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s32204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301640203) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 7379562420672666271798) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852103) (lf 136354072559722) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007221) (lf 138001460691006) (lf 2007221) (lf 2007221))) (node (node (lf 385041) (lf 7896107267041817853976) (lf 385041) (lf 385041)) (node (lf 62126769446929) (lf 8855301948771138011194) (lf 62126769446929) (lf 62126769446929)) (node (lf 680005) (lf 1130517864806744072) (lf 680005) (lf 680005)) (node (lf 3162371) (lf 828743704692031500) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 7379562415175108132908) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 1026940574693621824) (lf 106115288719541) (lf 106115288719541)) (node (lf 1859683) (lf 137998776336406) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7010555471708161441828) (lf 3457325) (lf 3457325))) (node (node (lf 158331889188880) (lf 837768493851426868) (lf 158331889188880) (lf 158331889188880)) (node (lf 1581121) (lf 9372062992111659581512) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909)) (lf 3391851))) (node (node (node (lf 1335443) (lf 131948912394247) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 9150485880549023481910) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 1144050659827368056) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114783975) (lf 1103496271471706186) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 8412679151501408124952) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 981902378993893434) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1130500272888872972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8781343810401557757964) (lf 3227913) (lf 3227913))) (node (node (lf 101715094446217) (lf 117659287601196) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 9371981922920320254016) (lf 16711622809) (lf 16711622809)) (node (lf 1603336999258325028) (lf 1130534358689366042) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 8781505956480817807402) (lf 3359035) (lf 3359035))) (node (node (lf 3422855203) (lf 8855337974269622157364) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 1835114) (lf 5033730115) (lf 5033730115)) (node (lf 110620845065368920025317422) (lf 1130507971483648042) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 8486313005409049673752) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1026940574022533174) (lf 26941055082509) (lf 26941055082509)) (node (lf 14631395522) (lf 9372063008604333998182) (lf 14631395522) (lf 14631395522)) (node (lf 2056379) (lf 828743704423596040) (lf 2056379) (lf 2056379))) (node (node (lf 3556941829) (lf 8855464059666025971736) (lf 3556941829) (lf 3556941829)) (node (lf 1387137825643986964) (lf 1035930175990972474) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 1103473178103300116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157))) (node (node (lf 1794203) (lf 1080987067414872108) (lf 1794203) (lf 1794203)) (node (lf 12685107373) (lf 981902379933417544) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526567) (lf 1130514567882424352) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211591) (lf 1071971072872398928) (lf 3211591) (lf 3211591))) (node (node (lf 10773348927599370608674) (lf 123159933517876) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907571876035) (lf 136355548954736) (lf 125907571876035) (lf 125907571876035)) (node (lf 141303419363505) (lf 1103489672657010736) (lf 141303419363505) (lf 141303419363505)) (lf 1026904284635267083))) (node (node (node (lf 9740205143287027277830) (lf 7379535382582227583000) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488437388) (lf 9150620988537844842550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353737) (lf 1103473177297993736) (lf 132506252353737) (lf 132506252353737)) (node (lf 1720444884026638398) (lf 855785093397463048) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256777044238889312274) (lf 6863008545114027376684) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437260579116744491030) (lf 8855337980866691924032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321431) (lf 1130493676490096662) (lf 15101321431) (lf 15101321431)) (node (lf 3244321) (lf 792716003695263766) (lf 3244321) (lf 3244321))) (node (node (lf 103364428988556) (lf 7084369478396991160372) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216705591) (lf 1117015866312949832) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584145481) (lf 1103489671851704356) (lf 7584145481) (lf 7584145481)) (lf 3211615)) (node (node (lf 125906229502117) (lf 9150620987438333214772) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 9150621006130030886998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007267) (lf 134703463465030) (lf 2007267) (lf 2007267)) (lf 963872580610506763)))) (node (node (node (node (lf 548869) (lf 16643981319) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 1008911881861595190) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 1035953273654001764) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 1103496271069052996) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 8855337958876459368472) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 1008916280176607290) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973254165) (lf 1130525561388253192) (lf 5973254165) (lf 5973254165)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233365) (lf 8412580083304722071596) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 1026943873228505152) (lf 12953526455) (lf 12953526455)) (node (lf 6913024067) (lf 1130493676758532122) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 828759099599880230) (lf 3260721) (lf 3260721))) (node (node (lf 1581217) (lf 1008911881727377460) (lf 1581217) (lf 1581217)) (node (lf 175926222913568) (lf 131955757547606) (lf 175926222913568) (lf 175926222913568)) (node (lf 69826572574827) (lf 1130512369261789222) (lf 69826572574827) (lf 69826572574827)) (lf 3309935))) (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 15033876534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699792580) (lf 9371981942711529554020) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577781943) (lf 1130534361910591562) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 9371909843336049639448) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 123159933567034) (lf 12550840499) (lf 12550840499)) (node (lf 1108003719927611542) (lf 1103489670241091596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 7305676342096147333132) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278484) (lf 126455380754476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414164371814629418) (lf 9150666030031676768320) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820260004) (lf 1130494776672829472) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 14631206964) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 139654084813030) (lf 1103496269324222506) (lf 139654084813030) (lf 139654084813030)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 9371756720948718764056) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1144034164334379062) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 9372063014101892137072) (lf 7449747535) (lf 7449747535)) (node (lf 2105589) (lf 6493929528659879837704) (lf 2105589) (lf 2105589))) (node (node (lf 12147925139) (lf 9150620972045170425880) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 1080966172667363386) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 134702523645972) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 7453250299084138692628) (lf 3277079) (lf 3277079))) (node (node (lf 14698373275) (lf 9150611975841031946284) (lf 14698373275) (lf 14698373275)) (node (lf 1581245) (lf 9150548940839411433544) (lf 1581245) (lf 1581245)) (node (lf 131407143297191) (lf 137999447425056) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 882809986475393086) (lf 3342663) (lf 3342663))) (node (node (lf 11611185315) (lf 1080983769416859700) (lf 11611185315) (lf 11611185315)) (node (lf 1026930679425286276) (lf 119861129592918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153054011731837104) (lf 1103492971191943216) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 11543085063))) (node (node (node (lf 109961364447364) (lf 837753100688637976) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449485359) (lf 1144014369366818870) (lf 7449485359) (lf 7449485359)) (node (lf 16107962577) (lf 1130500272620437512) (lf 16107962577) (lf 16107962577)) (node (lf 9445881521099733975230) (lf 7674728314962298044424) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118207768879251) (lf 7896026213243641315372) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503480342) (lf 14631305280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17114587355) (lf 1130496975025029142) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 1071957876451164182) (lf 3162407) (lf 3162407))) (node (node (lf 1564833) (lf 981884786404933684) (lf 1564833) (lf 1564833)) (node (lf 11732696719620923932718) (lf 8855464086054305038408) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 8121000009) (lf 1103492970386636836) (lf 8121000009) (lf 8121000009)) (lf 3514795)) (node (node (lf 1368103) (lf 9150666023434607001652) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 134704134553680) (lf 2023651) (lf 2023651)) (lf 102261695397899)))) (node (node (node (node (lf 548875) (lf 1080981565829988363) (lf 548875) (lf 548875)) (node (lf 12416491657) (lf 8855301946572114755638) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1144039664711090276) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523800631) (lf 1130534361507938372) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 14630977560) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 9150485882748046737466) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1130488178260787212) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 10330573011789929414664) (lf 109962706092076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711622839) (lf 8486529200181396406336) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 138001058578458) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 8855301945472603127860) (lf 15101075617) (lf 15101075617)) (node (lf 7121298999747529801888) (lf 15302606948) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856897103) (lf 137999850078246) (lf 62129856897103) (lf 62129856897103)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 8855211858086892765208) (lf 4630585349) (lf 4630585349)) (node (lf 11544125602) (lf 131953610063926) (lf 11544125602) (lf 11544125602)) (node (lf 114362699776136) (lf 9150666049822886068324) (lf 114362699776136) (lf 114362699776136)) (node (lf 206716307161176) (lf 1130534362313244752) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 1144034162321113112) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1144034164602814522) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 1103496267310956556) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 891789697939456012) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 14631370824) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 134702523744288) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 882809992917844030) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 12080463924) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 139653278580836) (lf 14161600707) (lf 14161600707)) (node (lf 17047609574) (lf 1103503965905731626) (lf 17047609574) (lf 17047609574)) (lf 3473791))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1117015865104990262) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130484879457419272) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 6493974564656153624584) (lf 2007229) (lf 2007229))) (node (node (lf 12147925125) (lf 1143997876692402200) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 9372062984415078187066) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 192420910907470) (lf 1103490770289606676) (lf 192420910907470) (lf 192420910907470)) (node (lf 3490073) (lf 855765298966937620) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 9150620983040286703660) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 1035947774485250120) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 1103475378200330276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244369) (lf 1071961172301512766) (lf 3244369) (lf 3244369))) (node (node (lf 125906229436579) (lf 1080987067951743028) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1080987070233444438) (lf 1630279) (lf 1630279)) (node (lf 1153054011597390000) (lf 134701986283568) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 12080021515))) (node (node (node (lf 614411) (lf 7379562404179991855128) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 7379562422871689527354) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 1130507969201946632) (lf 5839151171) (lf 5839151171)) (node (lf 17249067201) (lf 936823495189987336) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282159251) (lf 819749697295401004) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 12885770304) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025113761) (lf 138001058545686) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 747682206444732442) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 8855256909476329340980) (lf 1826971) (lf 1826971)) (node (lf 12953575607) (lf 8855473093253559795784) (lf 12953575607) (lf 12953575607)) (node (lf 1621361844068073544) (lf 1130525563267301412) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3506533)) (node (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575462789314) (lf 139653010899070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2056403) (lf 134706147819630) (lf 2056403) (lf 2056403)) (lf 1144019866924613639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703879) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 8412616117599299239990) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973352521) (lf 1144040764222718054) (lf 5973352521) (lf 5973352521)) (node (lf 17114800375) (lf 134703462678598) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957257) (lf 131951596797976) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1130494775330652172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 8781325796003048243212) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349911) (lf 8486403088396713525292) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 9371972915721065496640) (lf 12416622745) (lf 12416622745)) (node (lf 1035953273856082082) (lf 1130514567479771162) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454617) (lf 981894682009731124) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 16644784248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438324303) (lf 1103478677137915946) (lf 69826438324303) (lf 69826438324303)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8855401025763917086774) (lf 1417261) (lf 1417261)) (node (lf 14631395522) (lf 1117019159479009382) (lf 14631395522) (lf 14631395522)) (node (lf 136905708437688) (lf 5460866824533992112136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7748434236364146507923) (lf 1117015863091724312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 1026922976736215098) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120901705) (lf 1130485979774369812) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 6493929535256949604372) (lf 3260687) (lf 3260687))) (node (node (lf 1270046982567772170) (lf 1026940573351444524) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 13422641224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 61029808365607) (lf 1130511269347491872) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 108863999901766) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 1008923976355463220) (lf 55528894275619) (lf 55528894275619)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856716849) (lf 134702523875376) (lf 62129856716849) (lf 62129856716849)) (lf 837753097467133963))) (node (node (node (lf 9739988966106397196292) (lf 8855256894083166552088) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488486564) (lf 9150611981338590085174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434569) (lf 1103469878763061256) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438225983) (lf 828753600028393480) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47832447000599) (lf 7379508371979579588652) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1008916280579260480) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 1130488178931875862) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 720658409657204758) (lf 3277083) (lf 3277083))) (node (node (lf 12684796045) (lf 1144008871808679980) (lf 12684796045) (lf 12684796045)) (node (lf 35738356211759) (lf 1026943873765376072) (lf 35738356211759) (lf 35738356211759)) (node (lf 7584145509) (lf 134702523777060) (lf 7584145509) (lf 7584145509)) (node (lf 3359063) (lf 936857580050448454) (lf 3359063) (lf 3359063))) (node (node (lf 12148056197) (lf 8855464075059188760628) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 1026938369899003990) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 1130534360165761072) (lf 679987) (lf 679987)) (lf 1026920777309929479))) (node (node (node (lf 9887652990688889487364) (lf 8855301930079440338968) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 1008911882130030650) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 17248952545) (lf 6051198665889813790732) (lf 17248952545) (lf 17248952545))) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 8412679173491640680512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709957996704) (lf 1130512368188047382) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 7453250305681208459296) (lf 3244331) (lf 3244331))) (node (node (lf 999903581619568790) (lf 102266661453876) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 140200551866551) (lf 1117002666804592712) (lf 140200551866551) (lf 140200551866551)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3228009)) (node (node (lf 12282290339) (lf 8412553067204515938358) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 1144039664308437092) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 1130514569895690302) (lf 1728691) (lf 1728691)) (lf 1026930672914726923))))) (node (node (node (node (node (lf 90117) (lf 15435874315) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 105565330604086) (lf 12416508069) (lf 12416508069)) (node (lf 5436416071) (lf 139652607492202) (lf 5436416071) (lf 5436416071)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1008916277894905880) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 9150449853951027707962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 679957) (lf 134699301928968) (lf 679957) (lf 679957)) (node (lf 3187075) (lf 7010429357724455305228) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233367) (lf 105564659515436) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639157) (lf 119859653197888) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1130525562327777302) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 855774095059959844) (lf 3178801) (lf 3178801))) (node (node (lf 158333969637392) (lf 9371783757939645825076) (lf 158333969637392) (lf 158333969637392)) (node (lf 35738356162593) (lf 15034138710) (lf 35738356162593) (lf 35738356162593)) (node (lf 131957302001836) (lf 1103486373450989606) (lf 131957302001836) (lf 131957302001836)) (lf 3457387))) (node (node (node (lf 1597587) (lf 1117024657037197319) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 9371846809433940754486) (lf 58827026571307) (lf 58827026571307)) (node (lf 110514274869385) (lf 1035953265735155812) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114783959) (lf 1130517869235929162) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 8486466127796380549144) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1008923976758116410) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568553951430) (lf 134702523580428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260681) (lf 8781388846397831544844) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349897) (lf 14631141420) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405433594008) (lf 1080969471202246720) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 125909316706469) (lf 1103472079396962336) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7453367404769078444074) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 9150485879449511854132) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 16107962480) (lf 5033746499) (lf 5033746499)) (node (lf 110621361578709332299202606) (lf 1103489672254357546) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 810731502924365848) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 1035947773277290550) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 1117024657037197418) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 7010429355525432049672) (lf 2105595) (lf 2105595))) (node (node (lf 10182836929063844724740) (lf 9150611964845915668504) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 169328347742228) (lf 8855473085556978401338) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868874) (lf 1130494775867523092) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 828750302298767380) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 8486529189186280128556) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 1008923977697640520) (lf 1548475) (lf 1548475)) (node (lf 127008828350631) (lf 1103496268653133856) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 130854232637528) (lf 3227975) (lf 3227975))) (node (node (lf 10773348923200854310916) (lf 1026940573888315444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 139654083887216) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507191877809) (lf 1130511270421233712) (lf 132507191877809) (lf 132507191877809)) (lf 1080947480969019403))) (node (node (node (lf 10268778629) (lf 102264782405656) (lf 10268778629) (lf 10268778629)) (node (lf 3288719403) (lf 9371981917422762115126) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430984) (lf 1130494775062216712) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773386943) (lf 101164197281800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256777044238889312262) (lf 7084369473998944649260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503578662) (lf 9150485886046581620800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 1103473178237517846) (lf 17114603743) (lf 17114603743)) (node (lf 3277089) (lf 855785094336987158) (lf 3277089) (lf 3277089))) (node (node (lf 103364831641740) (lf 7379517383576880857140) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216705583) (lf 1144037464077221960) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121016393) (lf 1130511269615927332) (lf 8121016393) (lf 8121016393)) (lf 3277151)) (node (node (lf 125905692565637) (lf 9371981916323250487348) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 9371981935014948159574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251)) (lf 1026922976333217799)))) (node (node (node (node (lf 286727) (lf 16643981323) (lf 286727) (lf 286727)) (node (lf 12416508041) (lf 8412580088802280210486) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 125359358820452) (lf 4899528713) (lf 4899528713)) (node (lf 8121147447) (lf 134703328460868) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593105863934033926) (lf 9150485864056349065240) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124835161333678096) (lf 8412616119798322495546) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 565269) (lf 1103512759717183496) (lf 565269) (lf 565269)) (node (lf 3260675) (lf 7674512144379207122956) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 864785693569187884) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 1080987068757049408) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181459523) (lf 1130494776270176282) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 7010555472807673069606) (lf 3309873) (lf 3309873))) (node (node (lf 1843361) (lf 8412580087702768582708) (lf 1843361) (lf 1843361)) (node (lf 106115691389105) (lf 136353804124246) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929871) (lf 1130514568285077542) (lf 62129856929871) (lf 62129856929871)) (lf 3482023))) (node (node (node (lf 872488965) (lf 7895981166252251250712) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 125356540198966) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 1080989262411546724) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577650871) (lf 134704133767248) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 1026940572009267224) (lf 5570256915) (lf 5570256915)) (node (lf 12148170915) (lf 1026940574290968634) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553853078) (lf 1103490769752735756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 7453250294686092181516) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 11543593004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1414164371814629402) (lf 9372026958916594040896) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099004218327990436) (lf 1130496975696117792) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244351) (lf 101166881636400) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 15033860148) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 16108085478) (lf 1130517867088445482) (lf 16108085478) (lf 16108085478)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 6863008534118911098904) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1026943872557416502) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1103458883646619656) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 828744803935240200) (lf 2105581) (lf 2105581))) (node (node (lf 10268876933) (lf 9371981900930087698456) (lf 10268876933) (lf 10268876933)) (node (lf 103916265447589) (lf 1116994970223198266) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956382669815962) (lf 138001058529300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 7010555462912068419604) (lf 3293463) (lf 3293463))) (node (node (lf 10805797013) (lf 9371972904725949218860) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 9371909869724328706120) (lf 12685058221) (lf 12685058221)) (node (lf 135805189808295) (lf 1130525562998865952) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7674737351848366751806) (lf 3195211) (lf 3195211))) (node (node (lf 12148056227) (lf 1144034164200161332) (lf 12148056227) (lf 12148056227)) (node (lf 1026930679425286276) (lf 1144034166481862742) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1085498367919390896) (lf 1130514568956166192) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 11543085067))) (node (node (node (lf 106507) (lf 8855274908481676066840) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9150666024534118629430) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430984) (lf 134702523547656) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249067257) (lf 882780299661443080) (lf 17249067257) (lf 17249067257))) (node (node (lf 12282175639) (lf 981884785868062764) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 15033958464) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114587351) (lf 1103478675795738646) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 855766398478565398) (lf 3211559) (lf 3211559))) (node (node (lf 1826977) (lf 1008906384169156660) (lf 1826977) (lf 1826977)) (node (lf 11732696719620923899950) (lf 9150611991234194735176) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 8121098313) (lf 1130514568150859812) (lf 8121098313) (lf 8121098313)) (lf 3375461)) (node (node (lf 56628540137507) (lf 9372026952319524274228) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 125359359737956) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023635) (lf 16443179096) (lf 2023635) (lf 2023635)) (lf 12885426187)))) (node (node (node (node (lf 286739) (lf 1144031961552699403) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 9150449851752004452406) (lf 12416589961) (lf 12416589961)) (node (lf 5973286981) (lf 126458870448230) (lf 5973286981) (lf 5973286981)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 9371846811632964010042) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 1130491476795719692) (lf 52232775720983) (lf 52232775720983)) (node (lf 3416479) (lf 6124994649384040972300) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 981894681472860204) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 1026926275271098432) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 1130507970409906202) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 936849888703545382) (lf 3473717) (lf 3473717))) (node (node (lf 12953329817) (lf 9371810779537410097204) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595545776) (lf 15436824678) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574799) (lf 1130525563401519142) (lf 69826572574799) (lf 69826572574799)) (lf 3539315))) (node (node (node (lf 2483134469) (lf 9150359763266782461976) (lf 2483134469) (lf 2483134469)) (node (lf 12483657899) (lf 136351656640566) (lf 12483657899) (lf 12483657899)) (node (lf 1663051) (lf 9372026978707803340900) (lf 1663051) (lf 1663051)) (node (lf 140754200477940) (lf 134706147213400) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161191059) (lf 1026943870544150552) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1026943872825851962) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 134699570364428) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 8191246158425383026700) (lf 3162383) (lf 3162383))) (node (node (lf 1270046982567772170) (lf 1008923975818592300) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029098) (lf 15034024008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927751) (lf 138001058627616) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 104465953390654) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 15435907174) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 1130525563669954602) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 319495) (lf 7896026202248525037592) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 8486529194683838267446) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 828750301493461000) (lf 1941693) (lf 1941693))) (node (node (lf 810731505810817156) (lf 9150666008041444212760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 192422991355982) (lf 1103496267847827476) (lf 192422991355982) (lf 192422991355982)) (node (lf 3162395) (lf 6493974572352735019030) (lf 3162395) (lf 3162395))) (node (node (lf 12684845205) (lf 9371981911925203976236) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 1080983770759037000) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108012517094375590) (lf 1130496975964553252) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673))) (node (node (lf 12148121765) (lf 1117015864970772532) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 1117015867252473942) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 1103503966308384816) (lf 974947) (lf 974947)) (lf 1026919677798285319))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 105565599039546) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 1103489669972656136) (lf 5839151123) (lf 5839151123)) (node (lf 17249018097) (lf 5534689831825006821388) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782145171) (lf 9150404810258172526636) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 131954281152576) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490593) (lf 1130507970141470742) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 1564823) (lf 9371765743541136310324) (lf 1564823) (lf 1564823)) (node (lf 140200686117047) (lf 9150620998433449492552) (lf 140200686117047) (lf 140200686117047)) (node (lf 1621361844068057160) (lf 1103512761596231716) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3539301)) (node (node (lf 10847144912192639614982) (lf 7896044233139708969014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200129735) (lf 1035953273251348580) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056371) (lf 138004682702958) (lf 2056371) (lf 2056371)) (lf 1144019866924613643)))) (node (node (node (node (lf 1204357) (lf 1080989262411497479) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 8486403093894271664182) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852041) (lf 131956428636266) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 136349643374616) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103475376589717516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462601) (lf 8855337969871575646252) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622837) (lf 1035933474525855808) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 1130517866014703642) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 855775194571587622) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1008916279773954100) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 17047437438) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324271) (lf 1130500274902138922) (lf 69826438324271) (lf 69826438324271)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 7896017195049270280216) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 9150548930943806783542) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663170) (lf 1144040757645885542) (lf 1663170) (lf 1663170)) (node (lf 140754200461496) (lf 5534689829625983565832) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1220629) (lf 1144037460855996440) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 8855464078357723643962) (lf 1482805) (lf 1482805)) (node (lf 5973286937) (lf 1103469879568367636) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455))) (node (node (lf 1270046982567772170) (lf 119858311020588) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227823600260169882) (lf 131954818023496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 56631493189671) (lf 1103490771094913056) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 1071965575314260038) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 8412679166894570913844) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 16107044970) (lf 1613893) (lf 1613893)) (node (lf 7583965233) (lf 138001058758704) (lf 7583965233) (lf 7583965233)) (lf 864774695634010123))) (node (node (node (lf 79791760533807327459983364) (lf 9150404799263056248856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707655931444491223180) (lf 9371972910223507357750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 1130491476527284232) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1720444884563640414) (lf 7453250292487068925960) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47832446984211) (lf 98967589650476) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 8412616123096857378880) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202833862875) (lf 1103469879702585366) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 87971266199692) (lf 9150666019036560490540) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823350956087) (lf 1035951073020133448) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121016421) (lf 138001058660388) (lf 8121016421) (lf 8121016421)) (lf 3408215)) (node (node (lf 15369412773) (lf 9150611980239078457396) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8855464093750886432854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396739890462770) (lf 138001461477438) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026920777309929483))) (node (node (node (lf 11610988677) (lf 9150449835259330035736) (lf 11610988677) (lf 11610988677)) (node (lf 62126769446959) (lf 8412580091001303466042) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 6124985642184786214924) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619768341) (lf 981886984891351084) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 9150548936441364922432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668512) (lf 1130514567211335702) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260715) (lf 792721501253402656) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1008908583192444980) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 1144024264971468872) (lf 17114325179) (lf 17114325179)) (node (lf 1630361895557480490) (lf 1103478676869480486) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309929)) (node (node (lf 15503515811) (lf 8486340043499488362550) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 1080990369036763238) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 1103496270666399806) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 14362001419))))) (node (node (node (node (node (lf 155653) (lf 868363) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 7896071254737473241142) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1117024663613931632) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523817079) (lf 1130534361105285182) (lf 8523817079) (lf 8523817079))) (node (node (lf 385035) (lf 8412616101106624823320) (lf 385035) (lf 385035)) (node (lf 11216124835161333678124) (lf 9371810782835944980538) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 729157) (lf 137997836812296) (lf 729157) (lf 729157)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 981890283426283564) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 1080983770222166080) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 8781505953182282924068) (lf 3211569) (lf 3211569))) (node (node (lf 1297071879269580816) (lf 7379562419573154644020) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 175926223028272) (lf 126458199326806) (lf 175926223028272) (lf 175926223028272)) (node (lf 1957999) (lf 1130507971215212582) (lf 1957999) (lf 1957999)) (lf 3162479))) (node (node (node (lf 1597603) (lf 6715389545532692463640) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 117659958689846) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614601) (lf 8855473108646722584676) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114783927) (lf 134703731114058) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570207763) (lf 8855401009271242670104) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 8412679170193105797178) (lf 3959840787) (lf 3959840787)) (node (lf 999917328870719638) (lf 138001058463756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 828753600296828940) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 15033794604) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576115755) (lf 1116998268758081600) (lf 34638576115755) (lf 34638576115755)) (node (lf 130307497435301) (lf 1130493677161185312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 882798991359115306) (lf 3440955) (lf 3440955))) (node (node (lf 3422871587) (lf 9371846808334429126708) (lf 3422871587) (lf 3422871587)) (node (lf 5570650179) (lf 16644833400) (lf 5570650179) (lf 5570650179)) (node (lf 140203907735783) (lf 1130512369530224682) (lf 140203907735783) (lf 140203907735783)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 8855247886883911794712) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 119858982109238) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1144046255204073578) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 666607517547266056) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 9371972893730832941080) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 9150620990736868098106) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868826) (lf 1103475377126588436) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211543) (lf 720657310145576980) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 1026915280154820652) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 8412679177889687191624) (lf 12953559221) (lf 12953559221)) (node (lf 135805726941383) (lf 1130517866417356832) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 7305793463174249873470) (lf 3260743) (lf 3260743))) (node (node (lf 10773348927598900822020) (lf 1035947773143072820) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125357748953282) (lf 139654620758136) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419117745) (lf 1103490772168654896) (lf 141303419117745) (lf 141303419117745)) (lf 1116976278524854279))) (node (node (node (lf 13490004101) (lf 1008908581313396760) (lf 13490004101) (lf 13490004101)) (node (lf 3288719399) (lf 1080963973644107830) (lf 3288719399) (lf 3288719399)) (node (lf 15034097864) (lf 1130496974085505032) (lf 15034097864) (lf 15034097864)) (node (lf 9445881521099734106334) (lf 855758701897170952) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777044238822162438) (lf 7379517379178834346028) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 9371846814931498893376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612375) (lf 1130494776001740822) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178789) (lf 909828289865531414) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 100067638165556) (lf 1319067) (lf 1319067)) (node (lf 69823216672815) (lf 8486529204579442917448) (lf 69823216672815) (lf 69823216672815)) (node (lf 8121098341) (lf 1103490771363348516) (lf 8121098341) (lf 8121098341)) (lf 3318163)) (node (node (lf 125906229436549) (lf 1080962874132480052) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497987) (lf 1080981565830152278) (lf 118210990497987) (lf 118210990497987)) (node (lf 2007219) (lf 134703731900490) (lf 2007219) (lf 2007219)) (lf 1026922976333217803)))) (node (node (node (node (lf 155659) (lf 1026938369496236043) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 8486367065097252634678) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 1080989269927788644) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800679) (lf 1130525565414785092) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 9371846792941266337816) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 8486403096093294919738) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531272257321074708) (lf 1130534357481406472) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3285391) (lf 666609716570521612) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233353) (lf 9150449846254446313516) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 1117015865776078912) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459491) (lf 1130496975293464602) (lf 7181459491) (lf 7181459491)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413))) (node (node (lf 12953329817) (lf 8486367063997741006900) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389089) (lf 139652339056726) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856929839) (lf 1130517866820010022) (lf 62129856929839) (lf 62129856929839)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 8412490000317058220056) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 126456051843126) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514207752328) (lf 1117018059967381604) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 1130525566220091472) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 119856968843288) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1035947773545726010) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 1130512367516958732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635278472) (lf 131952938975276) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1414164371814563866) (lf 9372062987713613070400) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074083391570215076) (lf 1103478676466827296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277119) (lf 1071957878195994672) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (node (lf 17047617775) (lf 134701583630378) (lf 17047617775) (lf 17047617775)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 7084369463003828371480) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1035951071812173878) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 7010438362724686807048) (lf 2105533) (lf 2105533))) (node (node (lf 12147957909) (lf 1080947480969691160) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 1144016568390074426) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 1130507970007253012) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 855785094202769428) (lf 3326231) (lf 3326231))) (node (node (lf 10805797005) (lf 1035922479409578028) (lf 10805797005) (lf 10805797005)) (node (lf 1548469) (lf 123159933681736) (lf 1548469) (lf 1548469)) (node (lf 1108016365720846534) (lf 1130534359092019232) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178833) (lf 891817185730150462) (lf 3178833) (lf 3178833))) (node (node (lf 15369281699) (lf 1026943872423198772) (lf 15369281699) (lf 15369281699)) (node (lf 125357547602052) (lf 1026943874704900182) (lf 125357547602052) (lf 125357547602052)) (node (lf 9445818464107209818288) (lf 1103496269726875696) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1026915279751708679))) (node (node (node (lf 221195) (lf 9150422813661565763608) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 9372026953419035902006) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 138001058430984) (lf 1728595) (lf 1728595)) (node (lf 17249067249) (lf 7674737322161552801800) (lf 17249067249) (lf 17249067249))) (node (node (lf 14429659287) (lf 1008906383632285740) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957911) (lf 125357211287616) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621479638) (lf 1130500273559961622) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227943) (lf 891795195497594902) (lf 3227943) (lf 3227943))) (node (node (lf 1269911) (lf 8412535051706494795828) (lf 1269911) (lf 1269911)) (node (lf 106115691405495) (lf 9371972920119112007752) (lf 106115691405495) (lf 106115691405495)) (node (lf 1621357445350457416) (lf 1103496268921569316) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3391845)) (node (node (lf 56628540203047) (lf 7084387493895012302902) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661167575234) (lf 126458871365734) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023603) (lf 16845832280) (lf 2023603) (lf 2023603)) (lf 963875879145439243)))) (node (node (node (node (lf 548883) (lf 125359358771207) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 109963377180726) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166948361) (lf 1080990369439416422) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 1103496271203270726) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 126454038577176) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 14631256122) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 1103472078054785036) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 6272568601973985820684) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 1008916279237083180) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 8855464081656258527296) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 1130511268944838682) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 101166210547750) (lf 3506485) (lf 3506485))) (node (node (lf 15100813465) (lf 109963242962996) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595545760) (lf 1785962) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438324327) (lf 1103512761730449446) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 9371720692151699734552) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508770) (lf 139650191573046) (lf 102266125508770) (lf 102266125508770)) (node (lf 1486230763019452426) (lf 9372063007504822370404) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1153058410315284664) (lf 138004682096728) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 1035951069798907928) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1080987068354396218) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 1130534357749841932) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 8781650055176219508748) (lf 3211535) (lf 3211535))) (node (node (lf 155032951603210) (lf 8412679162496524402732) (lf 155032951603210) (lf 155032951603210)) (node (lf 9224227824150620029082) (lf 125357748158536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927719) (lf 1130507970812559392) (lf 7449927719) (lf 7449927719)) (node (lf 3440961) (lf 1071961177267748926) (lf 3440961) (lf 3440961))) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (node (lf 7584211025) (lf 1103512761998884906) (lf 7584211025) (lf 7584211025)) (lf 3539327))) (node (node (node (lf 581639) (lf 8412535036313332006936) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1026920777712959542) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 1153058959936815292) (lf 7010483398720960593928) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1237015) (lf 9372026936926361485336) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 7896107289032050409536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1576329145188270158) (lf 134700107235348) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3195163) (lf 828750302432985110) (lf 3195163) (lf 3195163))) (node (node (lf 10805747853) (lf 1080958476085968940) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244527) (lf 1117012567778066504) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720617126) (lf 1103478676735262756) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 891820484265033796) (lf 3391829) (lf 3391829))) (node (node (lf 11611185285) (lf 1144037462735044660) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 1144037465016746070) (lf 56630151028807) (lf 56630151028807)) (node (lf 974931) (lf 1130525564072607792) (lf 974931) (lf 974931)) (lf 1026919677798285323))) (node (node (node (lf 9887652990688889487364) (lf 7896071238244798824472) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 7896071256936496496698) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1130511267736879112) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 5682263784414951669772) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 9371765739143089799212) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 136352327729216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345375905) (lf 1103489670912180246) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 101165405241370) (lf 3162411) (lf 3162411))) (node (node (lf 1826967) (lf 7084387492795500675124) (lf 1826967) (lf 1826967)) (node (lf 17114341567) (lf 9371981927318366765128) (lf 17114341567) (lf 17114341567)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459)) (lf 3178857)) (node (node (lf 10847144912193109417990) (lf 981886985562439734) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200121538) (lf 1080989269525135460) (lf 126458200121538) (lf 126458200121538)) (node (lf 1859795) (lf 1130511271360757822) (lf 1859795) (lf 1859795)) (lf 13422362635)))) (node (node (node (node (lf 1335429) (lf 1080989262411497483) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 900819988146356278) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436416009) (lf 1117024664016584816) (lf 5436416009) (lf 5436416009)) (node (lf 16712130775) (lf 1103512763877933126) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 139648178307096) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1130496974353940492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 6272586616372495335436) (lf 3178761) (lf 3178761))) (node (node (lf 88520954912905) (lf 9150485875051465343020) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 8855473088855513284672) (lf 12953526425) (lf 12953526425)) (node (lf 6778806309) (lf 137999044771866) (lf 6778806309) (lf 6778806309)) (node (lf 3424567) (lf 101166478983210) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 8412616116499787612212) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 15302656100) (lf 1597507) (lf 1597507)) (node (lf 69826438291535) (lf 138001058709546) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 1008905282778464280) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 9371909859828724056118) (lf 26941055131661) (lf 26941055131661)) (node (lf 1786059) (lf 9150666050922397696102) (lf 1786059) (lf 1786059)) (node (lf 2089211) (lf 5903624711100845686792) (lf 2089211) (lf 2089211))) (node (node (lf 3556941843) (lf 8486529178191163850776) (lf 3556941843) (lf 3556941843)) (node (lf 169328347856932) (lf 9150611983537613340730) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901657) (lf 1130491477332590612) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223))) (node (node (lf 1269907) (lf 1080983768879988780) (lf 1269907) (lf 1269907)) (node (lf 12953559227) (lf 136352864600136) (lf 12953559227) (lf 12953559227)) (node (lf 61029808136231) (lf 1130512368859136032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 111063023157322) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 8855401024664405458996) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778593349) (lf 16643981418) (lf 6778593349) (lf 6778593349)) (node (lf 132507192107217) (lf 1103486374122078256) (lf 132507192107217) (lf 132507192107217)) (lf 10200743943))) (node (node (node (lf 9740205138888510980100) (lf 9371765728147973521432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1035927976967716918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716465226540187664) (lf 1103472077786349576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563640382) (lf 7010555456314998652936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632912558071889926) (lf 7896017206044386557996) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 8486403099391829803072) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 1130491477466808342) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 828755799991205910) (lf 3178785) (lf 3178785))) (node (node (lf 103364831690900) (lf 9372062976718496792620) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823350956079) (lf 123158724952136) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040457) (lf 1103486373316771876) (lf 6913040457) (lf 6913040457)) (lf 3424599)) (node (node (lf 15369281669) (lf 9371972909123995729972) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 9150611998930776129622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 134703329247300) (lf 2023669) (lf 2023669)) (lf 864793387331960843))) (node (node (node (lf 11543879812) (lf 9371810764144247308312) (lf 11543879812) (lf 11543879812)) (node (lf 35737416605713) (lf 8486367067296275890234) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 1130514566271811592) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 6272559594774731063308) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 837764095804915756) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 9371909865326282195008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564843680) (lf 1130517865746268182) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375405) (lf 101165807894560) (lf 3375405) (lf 3375405))) (node (node (lf 35736342700049) (lf 8412553066105004310580) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325175) (lf 9150666034429723279432) (lf 17114325175) (lf 17114325175)) (node (lf 16175177957) (lf 1130500274633703462) (lf 16175177957) (lf 16175177957)) (lf 3342697)) (node (node (lf 15503646887) (lf 837769593363054646) (lf 15503646887) (lf 15503646887)) (node (lf 4899528773) (lf 1144040763820064870) (lf 4899528773) (lf 4899528773)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053)) (lf 1785863))))) (node (node (node (node (node (lf 286725) (lf 16107044875) (lf 286725) (lf 286725)) (node (lf 12416589991) (lf 981890284097372214) (lf 12416589991) (lf 12416589991)) (node (lf 5973286983) (lf 1144046261378203760) (lf 5973286983) (lf 5973286983)) (node (lf 8121147495) (lf 1103490773510832196) (lf 8121147495) (lf 8121147495))) (node (node (lf 647175) (lf 8486403077401597247512) (lf 647175) (lf 647175)) (node (lf 11216124826914795126800) (lf 109963645616186) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 729109) (lf 1103503963624030216) (lf 729109) (lf 729109)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 1008911881190506540) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 1144034165005467712) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181492323) (lf 1130491477735243802) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 828755801064947750) (lf 3244337) (lf 3244337))) (node (node (lf 1319065) (lf 105565196386356) (lf 1319065) (lf 1319065)) (node (lf 175926223028256) (lf 14362165334) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856929895) (lf 1103490771497566246) (lf 62129856929895) (lf 62129856929895)) (lf 3285391))) (node (node (node (lf 106663500726404) (lf 7084324427007554584600) (lf 106663500726404) (lf 106663500726404)) (node (lf 58827831894059) (lf 14631223350) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455598217) (lf 9150621013826612281444) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781975) (lf 1130525565817438282) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 9150548914451132366872) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 9371909862027747311674) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 1130507969470382092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 8191102043237306908684) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 1144019866924957760) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260036) (lf 1103473178908606496) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 909820589123387434) (lf 3473723) (lf 3473723))) (node (node (lf 6644097059) (lf 117659824472116) (lf 6644097059) (lf 6644097059)) (node (lf 13356277955) (lf 17047486590) (lf 13356277955) (lf 13356277955)) (node (lf 139654084813030) (lf 1130514568553513002) (lf 139654084813030) (lf 139654084813030)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 9150395792063801491480) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 1080983769551077430) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1144050653250650218) (lf 6376005711) (lf 6376005711)) (node (lf 2056381) (lf 5903633718300100444168) (lf 2056381) (lf 2056381))) (node (node (lf 99516071190675) (lf 8855473066865280729112) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 9371981919621785370682) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331803290) (lf 1103478675661520916) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 828753600833699860) (lf 3227927) (lf 3227927))) (node (node (lf 14698373275) (lf 8855464070661142249516) (lf 14698373275) (lf 14698373275)) (node (lf 12953559213) (lf 8855401035659521736776) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941351) (lf 134700912541728) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 7674728344649111994430) (lf 3293511) (lf 3293511))) (node (node (lf 10773348927599370608644) (lf 119858847891508) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 109964384813188) (lf 1026940576170016854) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153054011731837136) (lf 1130512369932877872) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1116976278524854283))) (node (node (node (lf 13490135177) (lf 8412553050711841521688) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 1116992771199942710) (lf 4228259887) (lf 4228259887)) (node (lf 16107839688) (lf 1103478674856214536) (lf 16107839688) (lf 16107839688)) (node (lf 9445881521099734106302) (lf 7305793433487435923464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 117660629778496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070935) (lf 1103475377260806166) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 101165136805910) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 7896026217641687826484) (lf 1319063) (lf 1319063)) (node (lf 11732417495893935570990) (lf 1026930673317609544) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7584129097) (lf 1130512369127571492) (lf 7584129097) (lf 7584129097)) (lf 3342687)) (node (node (lf 8412526040113556504708) (lf 1144013269855191092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 9150666042126304673878) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056439) (lf 138002266783818) (lf 2056439) (lf 2056439)) (lf 102261695397895)))) (node (node (node (node (lf 286731) (lf 117654858416139) (lf 286731) (lf 286731)) (node (lf 11879620745) (lf 864791191127326774) (lf 11879620745) (lf 11879620745)) (node (lf 5436416069) (lf 1117018066946818148) (lf 5436416069) (lf 5436416069)) (node (lf 8523800663) (lf 1103512763743715396) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 117657945423896) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8855337977568157040698) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1130485979237498892) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 10330573015638421454868) (lf 9371810775139363586092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12416639129) (lf 1144037463540351040) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 1130500273828397082) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797))) (node (node (lf 15100813465) (lf 864790091615698996) (lf 15100813465) (lf 15100813465)) (node (lf 106115288670369) (lf 1835226) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574823) (lf 134701315194918) (lf 69826572574823) (lf 69826572574823)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 774702705905336344) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508770) (lf 12214681654) (lf 102266125508770) (lf 102266125508770)) (node (lf 114362699792520) (lf 1144039658134257764) (lf 114362699792520) (lf 114362699792520)) (node (lf 8121147481) (lf 1103512764549021776) (lf 8121147481) (lf 8121147481))) (node (node (lf 10403094675) (lf 1080983767537811480) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 119859250544698) (lf 12550856883) (lf 12550856883)) (node (lf 5973401673) (lf 1103492968776024076) (lf 5973401673) (lf 5973401673)) (node (lf 3260685) (lf 101164465717260) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635262088) (lf 136350985551916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1414162721943142426) (lf 117661166649416) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820014244) (lf 1130500274231050272) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 855780692129726512) (lf 3350935) (lf 3350935))) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 139654084813030) (lf 138000118513706) (lf 139654084813030) (lf 139654084813030)) (lf 3441023))) (node (node (node (lf 73735) (lf 7379517368183718068248) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 1080987068085960758) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 1103463281693196296) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 675614716802023432) (lf 2007277) (lf 2007277))) (node (node (lf 99516071190661) (lf 1116976278525526040) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 9150666026733141884986) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364418639) (lf 1103489670777962516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408153) (lf 101165002588180) (lf 3408153) (lf 3408153))) (node (node (lf 12684894363) (lf 8855473077860397006892) (lf 12684894363) (lf 12684894363)) (node (lf 1548461) (lf 1026940575230492744) (lf 1548461) (lf 1548461)) (node (lf 1108016365720846502) (lf 1130494776941264932) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 936853182003937342) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565667) (lf 1035951071677956148) (lf 125905692565667) (lf 125905692565667)) (node (lf 125357748953220) (lf 123159664476246) (lf 125357748953220) (lf 125357748953220)) (node (lf 1153054011731607728) (lf 1130517867491098672) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 12080021511))) (node (node (node (lf 352267) (lf 9371783742546483036184) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9372062982216054931510) (lf 7449468971) (lf 7449468971)) (node (lf 712787) (lf 1103486371437723656) (lf 712787) (lf 712787)) (node (lf 17249067233) (lf 891787498916200456) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782161559) (lf 8412535047308448284716) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 126456722931776) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490641) (lf 134702523662358) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 1564827) (lf 819754095341912116) (lf 1564827) (lf 1564827)) (node (lf 12953575611) (lf 1035937872572366920) (lf 12953575611) (lf 12953575611)) (node (lf 1621361843396968520) (lf 134701180977188) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3457381)) (node (node (lf 10846928735012479320070) (lf 7379535399074901999670) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457260597442) (lf 136354476015736) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056419) (lf 138003608961118) (lf 2056419) (lf 2056419)) (lf 119859652853767)))) (node (node (node (node (lf 548899) (lf 125359358771211) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 1008916279908171830) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899512329) (lf 1117019166458445926) (lf 4899512329) (lf 4899512329)) (node (lf 7986667575) (lf 1130517868967493702) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 10201415704) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685164) (lf 15033909306) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232641470487) (lf 1130493675819008012) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 7305586270103599759372) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929289) (lf 8412616112101741101100) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184565) (lf 9150611986836148224064) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007331) (lf 1130512368456482842) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869))) (node (node (lf 15101075617) (lf 7896107282434980642868) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 16107913328) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833871) (lf 1130534359494672422) (lf 61030076833871) (lf 61030076833871)) (lf 3375481))) (node (node (node (lf 2483200005) (lf 7379508360984463310872) (lf 2483200005) (lf 2483200005)) (node (lf 12483649698) (lf 8486466144289054965814) (lf 12483649698) (lf 12483649698)) (node (lf 12175328513094792527882) (lf 1080990361923174502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153058410315284664) (lf 1130534363252768862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 1080987066072694808) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 8486529196882861523002) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 1103464382010146836) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 5903633724897170210836) (lf 3244303) (lf 3244303))) (node (node (lf 155035032051722) (lf 9150548925446248644652) (lf 155035032051722) (lf 155035032051722)) (node (lf 9224227824150619963546) (lf 126457259802696) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 1103489671583268896) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 107764488273988) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 7584210993) (lf 1130534359763107882) (lf 7584210993) (lf 7584210993)) (lf 774702701744422923))) (node (node (node (lf 1122313) (lf 819738702179123224) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 8855464076158700388406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1130488177992351752) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 720650713075810312) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 9372062965723380514840) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424645268) (lf 981894682815037504) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1576329145188270158) (lf 1103512760522489876) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3244315) (lf 7010483406417541988374) (lf 3244315) (lf 3244315))) (node (node (lf 12684894357) (lf 1116987273641803820) (lf 12684894357) (lf 12684894357)) (node (lf 69823350956091) (lf 1144034165542338632) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870067985174806694) (lf 1130500274499485732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 936856480538820676) (lf 3490133) (lf 3490133))) (node (node (lf 15369347237) (lf 8486529193584326639668) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 8486529212276024311894) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 1103512762401538096) (lf 974899) (lf 974899)) (lf 864791188308672523))) (node (node (node (lf 1206973497100812292) (lf 8412580072309605793816) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1450033) (lf 981890284365807674) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1103490769484300296) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 5903624713299868942348) (lf 17249018049) (lf 17249018049))) (node (node (lf 963870386017198226) (lf 7084387488397454164012) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925158) (lf 1008923977160769600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668560) (lf 1130511268676403222) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195179) (lf 828753601639006240) (lf 3195179) (lf 3195179))) (node (node (lf 1827007) (lf 7379535397975390371892) (lf 1827007) (lf 1827007)) (node (lf 12819325111) (lf 1080973869248757832) (lf 12819325111) (lf 12819325111)) (node (lf 1630363545429098570) (lf 1103475378334548006) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3211625)) (node (node (lf 88859811120685952352403462) (lf 1008908583326662710) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1117018066544164964) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1130512370872401982) (lf 1859763) (lf 1859763)) (lf 123158724673543)))) (node (node (node (node (lf 1597573) (lf 1080990361923141639) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8855337975369133785142) (lf 1400875) (lf 1400875)) (node (lf 5973286921) (lf 1144046261780856944) (lf 5973286921) (lf 5973286921)) (node (lf 16712130743) (lf 1130534361642156102) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 1008923974476415000) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 136351925076026) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 1103478675124649996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349909) (lf 9371846803936382615596) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 6778560549) (lf 1130525562596212762) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 855777393594843178) (lf 3522871) (lf 3522871))) (node (node (lf 2885984291) (lf 8486403092794760036404) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 15436873830) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291503) (lf 1103486373719425066) (lf 69826438291503) (lf 69826438291503)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 8412526029114077249560) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 123159933534262) (lf 24741897609229) (lf 24741897609229)) (node (lf 14631395522) (lf 9372026979807314968678) (lf 14631395522) (lf 14631395522)) (node (lf 2056411) (lf 6493920521460625080328) (lf 2056411) (lf 2056411))) (node (node (lf 3556974613) (lf 1026904285038542872) (lf 3556974613) (lf 3556974613)) (node (lf 169328347856916) (lf 9371972912422530613306) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 1103472078591655956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 675621313871790100) (lf 3178773) (lf 3178773))) (node (node (lf 1532059) (lf 1026943871886327852) (lf 1532059) (lf 1532059)) (node (lf 12685107381) (lf 139651399532616) (lf 12685107381) (lf 12685107381)) (node (lf 131407143526599) (lf 1103492970118201376) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 114361558040656) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275589) (lf 9371909858729212428340) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940559313576148996) (lf 17046683754) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141303419363537) (lf 1130507971886301232) (lf 141303419363537) (lf 141303419363537)) (lf 1026904284635267079))) (node (node (node (lf 9740205143286557491204) (lf 7084387477402337886232) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 8855473083357955145782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540187664) (lf 1130493675550572552) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563509310) (lf 792708307113869320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777027746147745798) (lf 8412526040109193527340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65424633159703) (lf 900825485704495168) (lf 65424633159703) (lf 65424633159703)) (node (lf 140202833862871) (lf 1103472078725873686) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211553) (lf 7010555464011580047382) (lf 3211553) (lf 3211553))) (node (node (lf 103364831690892) (lf 6863008549512073887796) (lf 103364831690892) (lf 103364831690892)) (node (lf 34638576148527) (lf 1080987069293920328) (lf 34638576148527) (lf 34638576148527)) (node (lf 8121098343) (lf 1130507971080994852) (lf 8121098343) (lf 8121098343)) (lf 3490135)) (node (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 9371972927815693402198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056437) (lf 138001864130628) (lf 2056437) (lf 2056437)) (lf 12482723851))) (node (node (node (lf 139271) (lf 109961363914776) (lf 139271) (lf 139271)) (node (lf 62126769446957) (lf 864793390150582330) (lf 62126769446957) (lf 62126769446957)) (node (lf 729171) (lf 1103496267042521096) (lf 729171) (lf 729171)) (node (lf 9482770504547611443392) (lf 6493920523659648335884) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 48929945346069) (lf 9371783753541599313964) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 123159933616192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589553824) (lf 134700241453078) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391789) (lf 828753601907441700) (lf 3391789) (lf 3391789))) (node (node (lf 1297071879269580816) (lf 8486340042399976734772) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1144019871287689398) (lf 9372026963314640552008) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16175177901) (lf 134702523793446) (lf 16175177901) (lf 16175177901)) (lf 3359083)) (node (node (lf 126456052375714) (lf 9150422830154240180278) (lf 126456052375714) (lf 126456052375714)) (node (lf 40136939708425) (lf 131956025983082) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007269) (lf 134702925807678) (lf 2007269) (lf 2007269)) (lf 1785867))))))
set_option maxRecDepth 524288 in
private def p32204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc105837f070205dc0b98087203e1bd46498c8f192e40a4626501f9a5e355c634902919d91bd6037823d01221bd2043c63f010e113c22a8453203e413e7d38e1aa057409c80b900520563f9a826c6c701b9412e22a816b1b65412602c800501b90a26144808aa05f01d414186ab0f4a1c12813d0270406409c7f88fe70c8e190c320863d02ee05cc0b7816907360dfc16c820519e240bc6dd5047a07e022a817d037205d41163ca86c6a08718f45958b230b2a2c72820c6450c86172281fc6c7207b1e5435b502f98da014413480971a6634448178101014e1ae47c980dc85131aec144903b8d1e1c2a81cc00907b91bd6134863f05063fe4381800b00a201543418ce919f21bd47d382290aea33ea81bc06d00de343281ac04500f940b63d186c2a04f3fc47f3817702e605a4815806f04de409c6ab8ce11a4a35c404d8455206604046ad820b18bd409e7f38ff1205609bc037816902e605dc8138d2f19da375422a9029205a31a2819c0510d1940b61058dbaa0530144017809502023fce02c808b1fe61a72813cfe71fe2409c815819f04de01bc0b4817302ee191c32282590c8218fc31e85ef0bce08ec814902d05de0dfc0ff8381050615343818fa70d061bd4114857519f6014480f50298c7e026c8149031887a3502817ccf11bde014422a808aa05b18fc814843d1bcd40ae0b4816f02e605dc6cd8d0d19d236cc695826900da014422a809b01161acc34187031b3a09a4320863d05de0dfc1c085b705151b663c386d8a05318fc2ba893aa04f007432386451fe2409612c807c9ac7358c62f83ff1acd407e137806f1b9635ac6a08e270476026c22a8ff89fe319048104fe78c8e19143208ff11fce097c80f902384b240860d68236a03f097c80c8df2879310841e4501d8a620f8a80cc6410c7a0e2c803c2ef06fd097e6cb90191bb240747f8825f049636dc135806f00a6190431e81771c6e3fb404586b70d121bb47fd82d9200d407680c8dd902d23534320863d012a32340b9901d200f401c1bf501d8be6179c10982faa0333f9c6ba8d97033a3fc411c816f1a4201b480e9019013605a46a6501d9fda05dc71b501984ca014c320863d01163fe435b83810d120dfc37682d903dd3f9e12f8ff10472190431e824d04a236dc6ec806f04c605dc0b981691c6e34146a68fed00a2026c04586b70d121bb47f38d971ff23fec1c082d906fd3f9e12f8ff1049a36dc03782511bb2098c0bb8e371fda05cc682805102d2353404d808b0d661a0c38182390506190431e83811fce0dfa804d0090dd132d63d186e884bf32d47f8901702d23534047806b0c8e191480c8db704be05dc0b98e371a0a407c080901ca03f01447f68459011609ac1008d96a03b083c646501b8f4a1b5280cccb51fe2405c0b48d4d011e01ac11c82491aea00cc0b78d2100ea1aa434186d302e634140538134a02f191c322864104ba098480ac1ab046d404e3d1873ea02304d404586d51c631e9435a4e118d061a7402c468d8116116635986830dba06021eac09b00a605fc36e86e10dc61a0c344868d0d661ba43508709011607c40308059051614c41ea84590062387c7188f811c21403e36487870ddd403606e805920171b0c804c7a30d393fc60b781691fe1401e1c58df2a00b19041195003807601f2800c68f0de13ffe3d687818f4e1e027fec6f101161a3c35d4ffb834607ba7fcc2831fef022c7fac7031fe71e8c3594ff18c8e3fbe0af815d008601f27f6c63f08a2113470f8fa71c513fae2f785e703fa153a7f4c1db1f453f9e1778df29fcb18f42d8471f8b621722333c66d0b4a199a34cc6990e3d3f167e287208d2f1a5c3cf4fe39f961a6e34d87a89fc303bc17d4fdf8c0a197a7dfcfbf0e413f7614e8fdb8c620afc7ecc7991faf1e9c3874fd58c023f5234dc69b0f2e18c27eac2a705a10c3630f85fd0cee0c3431b4fd38bfa19cc31a4fd18bfa19cc3194fcf8c0a18c27e6c69b0e613f2e308865e9f931a6c39883868e331cc4388c7ab0e311a5638883870d2a1cd27e3c7a91f8b1eac3864fc385360afa7e0c0d905c91e463c885da8da31a5c3684fbf8f561e5a7dec5fd0c653eee34a871d05c91d663d587589f73190419a8337056a08c27dbc79d0e213ed60d982309f670a040be83889f6318441ad82e29f5f006c01183c69f5b3e5c7d5c1ab04613ea61a3833d11f13e9e1d784409f4718041898345059d3e867d08fa30ab23e962b28bb69f472f042ad8bb49f432ebc5d6855f17513e7e54c8a9f0aca2a727cecf9d1ce2100c737463b8cea18ea7cec419080e39b27cdc2871f331ba43d18702867319041a083389f2f190419c411d823a01a27cac7451f271e1c3644f91867e0aa41674f8f8bd217d42534f8d8cee18ea7c5c61b0c713e262fe863a9f0f17f430c86369f0b18f43208acc89571e8c3a644a5895617ac25244f589ea1952277c4ef0ca93e0e30081db0a5d10e61d484389f0310847bfc3a707dd3df621283ee9ef7109c0344f79884a0fb27bbc47708f217e42f182cf03a307940e880269eeb0d3c32a4f73869219527b8c1ad045d1db63d3876c9edf17e42f5830f03fa0bea7b6c5491eb53dae32e8f698f2e3d9e3d587a89ecb182425b86309ec712c45e84f618c1618c27afc6310bae0af22c6c58b0b1a022a7aec2a106a60ca27adc1ad03fd) (ReplayFast.packedGroup 6 0x1904859c2331a190c9611c8325216a42cc1ab90b91a12344485dc5df0bde191429490b7141e29540de90a0a16f0c24181898f037a2c4a859c5df0bde18f43228a69216e342485d8303216542ee32385df0be617bc31e8645059e42ca85bcd11047242da85ac325047218f41b08353164e42d485ccd11216f0834687823d206a324285ac5df0be617bc31e86451a123e8c859c9e7216306f42948c2e864b0d4432385df0bde18f43218645064a0d841a98b270d82215c18f8c4702ca0e5c14a8c450a5242be2b28c2e90af191c32188568d83191c32188570c8e190c10690ac864b05b419283510c8e17cc2f38643065a0d5c36090a90406083417f8a0f215b05941cb50a982da191c2f985e70c8642a2360c16d0c8e17cc2f386430d8242a617c8a0f10af05941ca46c18be61b041818fa3141d1b060b6832d0bbe17bc32286c112de283c18f831d14ce215c30290a9215706f42948a54a1530af438b87390f4212f431846c18bbe17cc2f785e70c8a0bfc184831103fa2c942948b1b0ab62c4a196c5df0be617bc2f3863d0c8a29a417c82ff0622080c0fe8c470a5230ec2ad8c2e854b0cac19682a505420a7411086bf8d821afc0b78c571a22429610982111a1e08ec68446bf9a2631c40b68cf3214a329c0a8814d199a34d407d816d19e60544666805101ba1b0c36487a30f0e1afc37780c31ff600dc6c282051abd429611f823d1abe083c6df46c1a14a344c36081651a691b060b68cf3012a0404853804f00b21a7434f87a30f4a1ba43608ffb1b0a030c653823f047a357c1008dbe818705440618ccca14f00ac0168ca702a23332852c04f00de05bc0b9817702d2336468f8d07012a040406e86c90f0e1ae404590a3889a405c68c50a186120c4c4b7509f85420d8419547a98f561ea47ef509d8d821e9434f509b9a1a15d468c428d851a09dc323863d0c86190484d908506fd426e146908d0be6179c84cc17305f5425e2f785e70c7a42562a985b0a127414c6bc8da50a6e07d2846c277071a191c3219065210b05a41cd50658c7a19041bf81fd1fc90a3680282770c7a1904832838d02d205cc0b781770b6216b481b85b3210a082c0fe854920860dfc1c0828d0e0e1e54350909319d231546818263009e42347fb5093a08601448478d2b1a9634f413184511fed423e028909104c63fdc8468e1b211e3222848c05118ca3694847c10108160182846c451089a405c70950858c7e17bc2f38ce51af234a46c9855300a2098c04d8fa71fee11346c5507d88a2113483e5065992e423464e816903d240142f785e70c7a4214048809f013616c46498d4520ca154a846cc9d02d24014821908584ca07a402985ef0bce18f40bb85b10b5a16cc0b78553206e0f448428ff7211211346d9508584ca014c31e85b10b5a14c42d98f9b204d327613b838c8d2742143498c9ca117040402c50898c7e369c7d38da4a10f1e543765085848208f46a950838dc242063ca86a08d07014c341507f8c7e113c229907d9b163e9c6c449e580a2022c81f80e4871b2794043838d202e362a83dc7ab0e4141e6320863f20e941de8028da6a0eb08dc0128440a087026c04b8c5a9b9f18f458d90430b1e2c9a64bc6410c7a0c74187837e871b0e344f2cfe71b9e021c32286430c7e17bc2f385c90a9e16dc29a8bfa8e1f124c5e446938476325a08ec03d02390e36043838d1b011a0e0168058871b3f9c0438dcf02e641d46bc85750c8218f41a886831a520e341bf83110606191432186410bde179c2ef85c90a9e16dc61b8ac918862794821855b053a0e1c61587330a521a4c0db870f05791a0e7f380871b9e05cc83a8d790aea3394028844f00e209a432286430c8218f404d808b0d661a0c38185c90b6e3fdc145823b0702353c1bf8211061e318c08088cca0eb3394028844f00e209a43208233047205a469486f581361bd2839cd8b0a7a384a838c7a50d553fde7fb8286a0df14cc6c4506d8c7e342c68c853d1f4e345a835c6b3011541a67b3876aa0cf01bc02981a3204e08a437587a50ded419601d842500d140f681e86eca0c7014c81350618d661e8c354505f8c8218f456385891581045e323905f00d2045c089815ca0bf191c82ec03b007a058282dc44f08a6384a348c74901161a4435e468f8dd21bc4341868f0d3a1d1c81c50598d6e022a344c08b0d661adc34186890d3a1d0c81cd03900b9415e3ca8742a0ab1bc43b28746a0a7014c02a8d88a0a3066c11b5027834607c26e7c1731b9d405e31f843c9b9f33b481390171fce407c0438d7d04e617bc2f3817702d23754697809d012a373c63490530422153c29a9050a0a7191c32186410c7a17cc2f382fb07360dfa828c03b00a6191c32286411aae06740f886f10d1e1d1c8288025046e4092828c63f08823df46e58dc720570e8c24c83e2a04f3f9c80f80871afa09cc029864102de343c036808b0d6e1a24376853503e2066c0d182371b35405e7f3901f010e35f41398053202e32848028d9b204e068c13980530d6e1a24376853503e1409e03581690116023c697501f8c7e113c2298dcb1f4e371a652c575074610da043cfe72056409c0b486470c86190431e808707360dfc17981771b7609bc0378ca5047a02446f78cf108aa014437ac08b0d661a0c38185b7050d021e137806f202e4014320863d0406)) (q (ReplayFast.packedGroup 6 0x190c4178d0b054a0e4c1cb83090d7d20be68986470c7a190c3208ff1105e22b447e895906ae242c1848392915b191c32288ac905f344c3238645105e22b612c82031a21215e4348a7e905f18f432088ad11f91afe31f816719b20b74522463580a619047fd81ef20a23432152c28d0c6a0a940b38d068c6b342c68985f30bce190466c82ff05ba21a44fe42a58442343c1468d130c7e0e0c581428d8442030c31e8641071a05bc687828d1a16014c13282a506fe3f9416c81690a6216b468381f50b66026c7cd42a58442030c0b78d0f051a0e341c08d0b04ca014c31f816902ee341c84b8d1f01363e9c68c8071089a3fe2146c28d0c8e19147f8908d04bf080c12c4221818608840b780c3044218f4320825f06fe0e2c688425f81860a9411085df0bce190c35f828f07160a5480289551a1a097c0fe8635129a157c4ab425f8c7a342c13590670a62163c2d4825e8d7f030c11081691a0e177c2f985ef0bce19140b98cd90d7e0bec64b820d04260c4462b8529020222fc41788cf0522159446646bf82ee347c0b98cd902d2341c100820920ca3fc46848c571fce343481b845504de40a2152c2210bbe17cc2f785e70c7a1914320895905220a3c622837f02e623c44a282fa844308842ef85f30bde179c31e8645054a344c42b8291051e21a435f8357188a23c417b8945840207f42948c3b0ab230ba478c5df0bde18f4322820d062214a48578c468d7f08841528d1310ae0a3c43482910be6179c47881fd0d7e0bda478c63d0b52373c6904857854a344c11085df0be617bc2f3863d0c8a25641ab8361121623c414a830912aa0bdc10081fd0a5225342ac8944854b08842f985e70c7a05b4152820705fe215c434828f115b25641b088f090d318f4434835306c22c9a434c63d14d20d5c50748578bde177c152820d0c8a14a40b685f30bce081c17f86430d7e215c4788a55052229942b28fbd14cd215e110827705421f9c19546bf8bde177c10686450a521afc10385e70c7a242c5898291164615641928b1a8fcf0e14382cfcd0e411afe147831f052a25544a2856512ad0a960b682210be6179c31e82f9054a0a3c4ac86bf11e10a962f985e705f2088431e82a5141e2c9c35fc3611bb50a962f985e705f2088431e8ddb06ae0d4c53442218be6179c3208f8511fa0a441478ac914fe0884152816d0d7e0be438246bf8c822b242ef85ef0bce18f43228207041a14a455c855915820c962d6854e854b3e142ef85ef0c8a1904689835b13fa344410683110a522b2c2b28ab8844305bc15240c3818605bc061832504420a9668881691a0e190464b821302e60a9443440c3864a08847c285df0be617bc32286410186344c688820d1a1214a455c81bd13023e8c1818a7f065b0d6c4fe40c39f0a17cc2f3864102da030c17c89fd10ae1afc53f40c382da09dc7c285df0be617bc2f386450c82081c10682ff0a5227f455c80c314fe0c7c14a8acb0aca2b22061c239200a05b41ad838519e636846c2873304d60b6c7eb80c2864b08847c285df0be617bc2f386450c820c94196816d115a1f9c6df898f14fe0d6c4fe82ff0606080c4c08d570a5206f455c498f8c8e190c85647e78c82191c32187e7215a29fa3f4cfd905791f9e456816d1f0a17cc2f3863d0c861914320827f15921f9c1ad89fd05fe07f438f47e784fa09e411c900502da19043f487e719e636844c7823b047a36146af8ca7034608440a8822b18e2333437c90a701fa1e543508058915b05b47c286470be6179c321864107260be453f870593fa1afe1ad8dda865b34446878221064a344c133864104421fa43f38f85047218f41198d0d047642946848c570406025c68581a304561be437b87950f4a1bb43828ffb204e0d6c2988535051634842d985a8864b08e4320900502de34346888c9702d205cc85288691a0e0a9666c810118ad0886110816f1a22088411c90050c7e325c0b4817302de341c66c8d0d214a315c08088ac84430cb419282a50e421eac39882211b7e1afc1068d5f070a42ea35fc3251bb5088619683251a2605b46798239200a368411082a50e421eac386823b047a329c0a88ccd01421afc84ec29d05790cb619282a50e421eac386823905420cb40b790051b4208840618d8513cf376c4c7c203040e357c11d8dbe818705bc11c90051b4201bc0b68cf31bb6030c11d8dbf042631c40b881651c0634d4814896f889a210e80b8df88d8337e42278e048187376c11c86411abe0af4108820d18e236fc0618ca7047a3684341c1ab0469030e04b90a702da33cc0a88ccd014203f4341909d01850cb615082d9064a0a9439087ab0e1a08e431e86411a2640141bf8d0d02e605a466c8d071a22325c189838b214a343c62b823b02020af44214325847218f43208325065a0d841a98b27216618f41a882390be619043608fa313ce08cc2ef85ef0c7a19148588d52865b0c9415287210f561c3411c864112de0cb41ab898f04663672196c32506a20cb40b690b4931f177c2f7864521420c24181898f057a06dc29490b6a143177c2f78645141e428415e81b7215525be19283510be6179c4b742a58be6179c1528351064a0cbc150896f853a42d40b6832d06ae25bc854820321420bfc507496f8be6179c85c90a11f460be44b750b98c8e177c2f9898f141e0c0c16750b58472) (ReplayFast.packedGroup 6 0x15d43d98d4c844733dc3a187950d6e05940b7804f0446080c6a98d5f1a4a01bc136901c844733dc3a187950d6e3fc40b2816f1b3a088c037902b1abd088e0b7872d1fe2367467b87450f0e1b243a187950d6e1cfc3d1869d05b204c4061816502e2015c31e81a903fe080480b8de700e215d46f985ad0a9216cc8158d35199a36fc04a8223211d40ae027826d1a66407604a808a9acf3fc432186450b6617242a48da51b8e34f46fb826d012e358e1c1828a99ef0b64396804f0c7e33dc80e8d630352080c0ff8de70a623e9c2208de3073a102c1ee4d63809e015c31f8d6b1f4e11046b3839d075212646b183da9aa73fc46ce82031aa54076396804f02de0b6467b901d1fe218fc81c8da7211240ac220501d8c7e37e47d384411bee00941ce8499203a07fa81cc06f19ee1cb40b2804f0c7e09b48148d411f4e110469e902b873a126420583da99ef3fc43968131018605940b7807119ee15d46d08d2b04ea367410190291aa533de16c872d009e33dc81c8531205637cc2a48d670406378a6f9cd75040637ca81cc63d03fe16c40d48d7499ef01c47f8872d02ca05bc31e90390b6201c47f8804f0a6240ac2a48df71a7a33dc6d250399c0a35346db8cf784da40a2396c7d70262030c0b2817102de05b40278ce519ba33cc6818ff1012a4184674806f04da022c35986b70f461e5434e87430e5a0b6467b8cfb0aea1f746824cf7809e18fc7d3844119f200941ce83a903fe33dc298898187fe0f72396c16d02e2340c830816f19e61f5c6728ff119d209b40b28cdd012a013c037808b0d721e1c39686b70f2a1d0c35987a30d3a1f74682865906d60e0c678820719d91f76027863d0b6215242988cf9081640e23ebc16502e205bc0b6804f0fba260466e8cf31a06025413890610fae423404586b70f2a1bb447ec6411ff607bc8288ce88faf05b40b7898119e609c40b28cdd012a1f742f985e703d20bfc09880c3009e191c321839719da0e0c3eb88fc9303059402b90b1130242be04a90431a5d26063ee816502e205b402790af04e240344a68101197a352c0a88c9300d642d43788765130142d63208ffb03de41268288d2aa01b013c82487650de207bc0098007201942c63ee816502e2013c32090af04e242d48588d4b020241243b286f11ff607bc85bd0511b65412602786a50d96412285ad0af04e21f740b2804f012a023464981511f0a32f469580fd01423fec80780dca16342bc13887dd009e18f485887870d721bbc0f781f5001e14c404585b1216711547f6503da07a07d2858c6e3215e1f740b6816f0be6179c0f482ff02ca18fc31e8a49214a19645038cb9052a16b46a650af82de059402790a71a6a0254080805921571a843ca90a98dc20602852c63f0c7a1904524835713e940566a08fa71a7932e6080817e8fbb405409880c302ca05bc0b6804f0c8e18f4321864119ba33cc04a827119720e5c803838311fa1f741b087f291fb05b40b28cdd02de33cc1c181711a06418431e864101163fe435982390f4640143818ce9051608942d988fd150932e60b681711a0641840b78cf304e2059466e8095009e423404586b30f461aa465c8c8f005601da850ccfd0f663412708ce110d6532e60b681711a0641840b78cf304e2059466e8095009e423404586b30f461a740a88cb9005a041c02c508d80de01ac67490659f0a323a830c63f089a114467d8fa719f140560b2816f009e0b748538d35012a040402c869d0d3e1e8c3d286b30d861aac666808504ca09ac6df8da1200a3e1411c8075194d33360b781651a6a040404a81711c06013c31f9015199a028406f84991bee3e9c6fc8071089a022a80ac16f02ca34d404a81711c06013c0a88ca700d625bc04550079b7e0b746764e318032022c71886849fb319046ab90151b353f367e68d20959706ac5654fcd864e36da7e4c4411b951cf63ca873c9f371af41f087498e5e1d227c2c641049608ca6a4d061011512ae045845f09561aca680c09502ca34a264bc0a30142342c0b68ce4988b366c1938dbe963718f43209006959719041248234929b03f44a648bfa10605fa456c8bf11592b2652f8361187d29a684086ac94cb029c06e4a0f82ca058a4c7c3570709260635d808b089a405c6a049598f5a1c8e3d3872292af013c04a817f01ba255682286e0929b041c66e49458ebe1cd2485c3ff1a2923f60b6863d02e216b468186591a0923c63c386b8917f22fc66e810d18a922fe082810318b522b66808d49020232123d9c5c30b591a5e34b87568f3718f4320838b06fd1c867e487208ebf1e743cd47558d76022a37acd1302da33ca152c75f0ed21eca146c7a70ea9097e07d82be84430a7415f40c38c7e18f432080c304420a34152816d04be36fc679805102ca34d404d81711c061bd46d082371fe200946c2844104ca37e4038844d1fee16cc2d688698b6e381237ac09b0c7a01bc13186f51c0a16b42d885b30a623fdc83384511b0a15246fb46f588aa1bd242bc4411bf11bd6131806f0de91afe1018dda865b08dc6d0425f82da191c321825f065a42b4417432d8c8e17cc2f3864505fe0be47f882030612096435f425f8c8e17cc2f3864507021afc19682ff05f23fc412f432d87021904434832d1f0920be32088568d7f18f432088fd12b20d5c48542a5851a344c11080c30c8e))) (q (q (ReplayFast.packedGroup 6 0xf8a456c63d0a6216c429a8e048db701b436d81348f1f1e9c3c785da8f370cb4027879b03de1bc43b286cb14ca0414700479b8c7a1904132826b04e636fc396cda11c0a1cb411944598446001431e864102d20dfc16c845904ca09ac1398d2f1a563534802872d852216b222cc04f01aa015c22c46c99c0605a46a546c3844603542f985e706a20b7417f90a48b230b7413880d5009e015c0b58459915a299436487870dde42d21eacd1f02d6341a111c00501aa17cc2f38d2902d20bfc6c28223071f18fc31e8641214a0d4c1ad8ab084470014694816b1b26384c06a81691b0a17cc2f382ff01b6342c036804f0c7a19041118d970b5a16cc1c78d79046608e41e982931afa025c133828887a718fc31e8641140e2c1c1b08a76871f001469481691b0a036c685863f0c820c9c53b8005031234a2111c0051a5205ac6c981691b0a036c685863f0c7a190432c82231af2089e1938ab084470014694816b1b2605a46c2865904ea384c06d8d0b00da013c31f863d0c8208cc11c8b071b020e3c6be80971ff10016111872d000a040404a804f117e018420f8d90800b05dc0808095009e089c1e984590dc21b8c3ca87870d421b1c37686b90e120164080804f000a037c2478101012a013c03083f707aa3f646ea826b204e126429883f31b8d0f560038003012a013c31e82650516022c0f885b30b2216b41ea4459820202540bf43d38202025445f835e844f089c16c81770202025406d804f0f3634446f780a707a6356c1af869d0f461b0c06f84931bd90f4e06d8d1100da040404a804f1596367422c826b0116113480b8de686bf013c65e42238e5a040406d835f04460f4c689422386be088c080809504e24032111c35f04450f4e053895686bf1cb41e9835f1b091abe840870686bf1abc64c80db1a161cb408080950c8205fc09986e306be0c9c3c38d790e1208cc7c28239050635f2357c0db1a1601b43968101012a19040bf81330dc60c9c3c38d790d5e08cc11c8cb88267029c036813287a705ec06d8101012a013c323864305ba344c6ed832d00da029c0af904d02fe0e5c37086e31f0a1e543c38da10d0e1a8436386b904d6037c045848f199a016c00c83f707a60e741f68df6999b00bc1068d5e8e5b0e04396904d1999422e06d8d13014e05ec06a817902020254027863f0c7a190c02d869d0f461b0c06f848f09fe13b2196c6410336068c196504d81b6190431e82d906fe0b7468980a70202025402781810dc21e5435086c7209a037c1fb848f1c02125420a8df71bea41461d383eca09b040481cc0951a03013c0304ccd8702190431e872d05b20dfc080809501b6342c6c2806d014e0d4c099c13319871b543d286df030132f60178058997300ac03a4c9782020254132900c929b14c42d847d78b623762396c223044f191c0bd80db02be013c080822714ca1b0c3d1869d0d921e1c3778101012a013c31e900d00b209941358273000e00bc7ec81f31f0a14c42d88db6844f040404a80db201a09941358d0f1f0a3432111c0db0202013c685806d014e299436387950dae04d206dc63f0be6179c320816d02de05c40b287d70e5a036c11182ff1b0a364c69490511af2401411b8239004a11046c58071214a040481c8d0102fe255c3718c970f0e330c357815100ea3262111c63f0c7a3fc411187451aa6089a3a2c06f00e20d8e80b8da6844f088c7f880db0e5a05940b8816f02da013c1138da11a560254080836301161adc3a28795000a41321b1cff10bce18f432186410be209d41338db71b3616c42d685c30a9213f42568da509322f541b18aa28e8b1cb40b28ff11a56040404a8cbc844f1cb40b2816f02da013c3a28227129a04046998d35197209b4015808b0d661e8c3548075047a3332113c74501b61cb40b7804f044e001485380dd04da411a3a2c16500ae025482187451a5d089e0b28057044e42bc0b782271c2240a60278ff29c2309b41318dbe844f088c3968131018605940b8816f02da013c2f3863d0c8619042f88745197a022c136826f044e38142d885ad0b86152427e84ad1bee12645514cbd809e384265ccc9302a232f23a2c1310186059431e80950132351480b87451a81088e7f8872d02ca05c40b7804f1c06352c6d9809500de09b4111808b0d661e8c36e8cb9070637bc1038dd4844705c483e90171c4d036e39687d702ca05c40b7804f0c7e0b641118d931c06352c7f88095020236cc6f7806f04da080c6b8802f033e40a402c869d0f461cfc340907d1c4e3e9c2208e1b004a0e741d481ff0032383429880db07fe0f7a83ec63d0896113c70d8e370d5715242d842238e5a1f5c0b2816f009e18fc32082231a02361469481011c2640e48288d79200a08dc11c80250882362c038907d0f4a1aac03a8c991f0a35f41c182671ff141f635a86df01160d640bf50518fae40e4709872d02ca34a4080816f1b0a3404027806f04da3fca81cc02b005a32640a88cc2a057013c018841700b5384e31f907c844718fc31e82231aa7113422a84511fda16c42a48cf7887a384a111c72d02ca05bc0278cf70e7e1e8c34e8223005e354c8158d349aa7088c0178cf70e7e1e8c34e8ff10e5a05940278d531a5640ae04a908aa03b09d46db4d5399ee1d0c3ca86b702ca013c02b806f04da40ac0458095208633361038d2e8e8b) (ReplayFast.packedGroup 6 0xa2a002c9570c7a08ac2d8853106d2059c0b98223000a013c37a8d35065a380c036809512de16324abc63d045616b41b481730c82255c138826504d636843cd8dbe92af18f411585ad06d205cc3208d8504da099c6bc8d7d0f370a44119422b86d205cc11586bb8d7609cc13a8d848d77365c1388e0484571aec1b4816702e6088c06d804f0c8208ac6908d4d1c0a38dc7f6806d01161acc3d1869d0f3636dc11b81ab1aea0d7c0868e3491fb0a541cb479b81b63484036804f1fda022c35a87a50daa0d9e193813684571aec1b481730446036c31f83671b26380c68f879b1b660c9c115844f08a61bde8278e2684571e6c6d981a301b6347c036804f0c7e022c35a86b70f4a1e5437b8743045615d47138fa70882386c1ce83a90a7a1fce4c08e0c8f37036c68f806d009e18fc3208237004a066c0d584411ae2389c017844f0b1a022c298853d0d66386c3d188fc86cf1aec1b4816702e6191c31f863d0c861e6c1cb83670fe6255c6948d851afa324e32c8c9292af255c321864702e6059c1cb863f0c7a19040cd819d065a08dc7ec86591a56324e1c18b0692af1154027806d01161ae43c387630d6e1e5437686b30f461c0c321864702e6059c1cb858d03de14f416c89570a6211543208df71b4236fc11b8233004a08e41fa8287091e163c26b49578cb20e3c31f863d160d1fce321864706d205cc0b3839708aa036c31e86411a16344c6838d0f1a1a19641c182370fe6066c66643678c86191c1b4817302ce1e6c1cb845501b601bc1b38d0b1a26341c68781a3070633323cdc4550d76036c027863f0f36030c6858957206e343484d808b0aea3e9c22086b720da345c1ce83a90f2a34543a1898092af036c0278641046e3e14012819b192201ac015808b0b1a1acc298853d0f46345c47ec69d12ad1e6e22a86bb009e01b404583670d721e1c3b186b30f461aa41b481730e5601b43208da104663e1411c8cb9194d1cae32c84d28df318fc31e8da10d8719645fe436788aa1aec027806d01161ad43d2874b0daa0da40b9863f087a01b422a82271bf215d41b342278c7e18f43208659044d1ac631f86410d6234d235dc36902ce05cc06d863f0c82025404b808d1a0e34d46a68d2f19263e1480b8d2b0d6335042cbc32706d715d455743698446001406d804f0c8233646728d0300da0da4830836b19d208dc01285971a0a09cc358858d012e02348328cec8d63179c2f885310a7a33e425383f48b2f001406d8cd90446340c320836b19d23394119906106d201b4027863d0b6216b429883e30b1a09941488cec8b1b3ff40f8436b800a088c681906119ca0da406d8cd900da013c31e826b06d634142d885ad0a6207c437887650d76022c1f1c097013233b42e18cfc86d70014672826b0446340c83080db19b201b4027863f0c7a405c67d857518061964679816919ba025404586b50f4a1b543a58367886e005409a4223800a05d40bb8cf30be6179c17f838f000a05d4672836901b63364036817719e609c40b58cdd012a17cc2f382ff009e18fc31e822303e214c41b585b119da341429e8cf91f4e33ec227808b0d661ad43d187a50d521bdc1b38ce9064e15d4115436b86d2036c66c806d19ba0254679804f0c8e190c13b8397105e32f4682859719990da6320819b034608dc6744223809e00140ba817719e6036c66c8ce502d6337404a822300da09c42f985e705fe191c31e86430de21ba43b287a30d761c0c1b49007072e0a2c41785b30b1a16b4682436982ea00140b58cdd012a036c66c806d19ca05dc6798271009e1bc43b286bb01161bb43ca872b0df21ac431f85ef0bce18f41b38ce903460c9c1b4822b0b3234142d885ad0b86154c67e8fa7088633ea1b3c0db02ea3364036816b19ba025432082331f0a08e465c8c8e844701b4138863f0c7a190447e86f10dd21bb43b287a30f2a1aec381872b01160d9c1938ce9046e08cc012823908820a0c67d8ced089e110c85040058be6179c06a800504461b0c1f1835105fe0dac1a880d501b605e416e872d8c7e0f4c0c88a3e8b2318fc227845320290dae16e859106d518d619389f488b318f42d885ad0a6216cc39681f486d709c406d863d07aa18d437886e90dda1d943d187950d761a94381872b06d6196469085ad0b66116468780970515116631e85ad01b6013c2e18d1b0132111c20e808b000601721f1c0db08b2344c0028d3504460cb406a88ad0d921b0c027879b03120f8c7028d91200e025c65e4d918c7a16b431f864114ee2c0c1488233120a08946d043e381b6344c036832d01aa013c31f827308aa3334803853503e21bc43b286bb0e8e022c1f1808d1bf2329c7c28b030aea3682666c273009e025c04586b30d6e1e8c3ca87030dda0a2c0f885b30b0e14c46e74cbd84ca18f42d885ad0a6216cc0f8872d9f320a2a22cc0050d86088c06d863d02d2341c22c872d04ca09ac1398d2f1a56353480282930b591cb6027863d0c8234cc1c58d2f012e1cb46a685b10b5a14c42d9828b0e0e1e5437681f1204e4122503c2371a551cb62c2838c8d87001406d86c30e5a344c0b48d06915b05ac0bb8d348e5b03543618381044618f432084590f3622b4132826b04e61cb4803495787de0fdc02e48ad865a029c02788ad03e21b6e37887650db50f8e31f8fa7088237dc1ce849908a2)) (q (ReplayFast.packedGroup 6 0x21a2c5c63f1bfa117c3a887950e860f741ce83a310ad0dae0bd8057000a036c0bc822ba03233c2043c04f02020daa02bc00501b6013c31e80571a1e08ac6df816902e605dc0438d2f19da37542d882890202029c2988dc7081611441b5c49901be3e541f0422b800a015c31f822b203e37641448dc7089610f46e5422b800a3fc402b8d9b01b6343c193863f0c8208ac6e38fa71b960a241b58dd8851318f4355422b81b600147f8903700ae366c136804f01161adc3ca87430c7e102c11583dd073a0e8c7e4422b8c7a14c429987d680af036c0028ff1206e18f411585b10a621524144826700ae059c0b5858b0b22102c196459181b600147f8903704ce013c04586b50f4a1b5468b8da519f204ee19380a70275162e31f858b1c36113467b458b8c7e1144225843d1c4d015e14482670c7a08ac00285b10a9214c402b80db1fe240dc31f8d3d08160cb42259030865b013c34442898456001431e85b10a9214c402b80db1fe240dc02788ad051234ac69a8d3d1a96098c0b9840b08a2337404584991f350a2602b88ad0456001431e85b10a9214c406d8ff1206e013c0b3816919e60cb46fb8e0308161264228869107c108ae0028ff1010e0cb402b80db206e013c144822b1a4235347e6816702d6341471b80a71fda022c35a87a50daa04ea115c04f01b6001402b80871fe20cb414490370c7e162c11585750b22022c35b87950e861afc37b8d0707aa34640b38fa70882336468b839d0752126448583da8d7f1644027863f0cb2165435f816b1a823e9c2208d3d073a0ea41ee83ff1a711afe027863f1c4e3e9c2208e1b073a0ea43f945918c7e164422a86be8def18f419386410c7e2ac2115d0371a5634348258167011608ac674458b8c7e18f4061858b1a5605ac6d986591805162e193858a8d7f114c0b586f68d433e9c713458b8c7e190455742899fe240dc4568d351a26380c0b3896f19e6022c115c0a71301015e002863d00ae16b4043822b05120e0c434428980ae001431e85ad010e190c323817b072e08ac1448ff1065a036c31f86410d42162c7e68a768b17036c0028ff1206e013c2c546a181b600147f89037009e38142c5cff90c7a162c2c98b26851318f42d6886904fe18f42d680051fe2036c320828914fe20bc7e681fd1b9d0a2613f863d0b5a00147f8864105122a142c48db7047637ca144c63d0b5a036c0028ff10b6e3f32115c6430c8e05ec002863d00ae16b404383970c7e08ac5828ff10706279c6d0422b800a3fc431e80570b5a021c19686430c8e05ec1cb80db009e08ac81b863d0c820a245958a81164616647e68e0484570e0c702822b089e210a115c0db000a3fc481b804f1fed015e321864500ae1722111d05b1c3e112c71440619c0605d467940578446036c0028ff1206e013c31e85b10a9208ac11c805704c608ec11e86bf0d4205dc03090170d3a389c3d1907d20d51afe00286bf02ea35c41018dee8d4308ac02b823d0472001431e85b10a92018402b8263000a18f42d885b302f6036c7f89037009e1a7435087a30f2a1acc383808b1ace358c22588428d7f0404670820319e10186027806100b2102c014807d1959015e002863d0b62152411185b31fe2015c6d9817702ea0cb46d08ce91ac61abc848422b800a18f42d88549044616cc06d8ff1206e013c80b822b1b6636946d3817708960cb47fb422b800a3fc480b863d0b62152411185b301b640dc02782630e1605dc11586bf0706345c68c844b05111c2e002863d0b62152406d8ff1206e013c70d8e2708963fda35fc2630c86191c11185b302f618fc320839704560da61c1832714ed08ae002863d0b6215240278e031bee05d42058cf3050e040438580610eca1a92111c0050c7e18f46a985b30c8619142e480db000a3fc481b804f04460cb4045822b0d661e8c3818d630d7d0cb670882671b4108ae0458ff70d661e8c3818d631b4208ec6af4223800a18f42d8854901b63fc481b804f04462c6c1c0822b04c60cb4045422b800a2c6c1c081731fe2015c6748101117e4242111c0050c7a05cc0bd8ff10c8e190c320839b06fe0b6411182631b39088e06d80051fe240dc027808b0d661adc3d187950d3a1d0c36387dd02022994688400581b6013c31e822306d205cc0b3822b0b5a16cc4ab80051a1634a46c28d931c2601b404a808b0d661e8c3818cb91ac635f265cc36902ce0014694809501b6342c0368957009e088c6c98e1301161acc3d1874d0c7a08ac2d685b30b86363437ac41d08bd00164ab863d045616c4298836902ce088c06d804f0c82001437a8d1f1a9601b404a8ccd19fa37541c18cbd0336068c65c4cfd8c7a16b42d8863f0bde179c2e185531c5a3e9c2218e26999b022c35b87950dda19042c69027216d32e611b8db28deb255c31e822b0b6214c41b4816701b6013c31f86410dea341c04a90a3140e08dc012819b088216340388d18940f40dc68681a30b191bd64ab863d045616c429885ad06d2059c027863f00da1bd45038ca70b1a11342289014994f025c04c8d2f0b863512503c6410336068c50346f580da00144ab863d045616c429885ad009e18fc2f785e70c8202542a983d11f4e1bd40cd8013034608dc844844d2021260635a87a50daa04d237ac5b30b1a07c4223844d0dd2388c3d185c30e06358c6e5432d9fea) (ReplayFast.packedGroup 6 0x165e04585970d691ac64aa81848d5740f404546a184d63fea348c63d0f651a2614982328b2f1e943a54591809e022c35987a30d3a0174003858c8b1735e47c28c98886f022c81f80de87c718fc220436b8c82417c561432d8aea27f209dc06d02750a260cd858c84570b74806417f84ce09c46be413b814e0b744f241378a662b02099cd931c6e17bc2f386411c36155c06dc53d1581021e7f38e0480c3013c20283dc80af17bc2f3863d1fe24252002c63d01b6015c04b8099000a343c68d90170f661a22002c0570132025c002863f0c8201840b4816b010e405c099813b026e380c71385971c6d04de09d901700c205a431f863d0c8205fc5578ab1026e196411541378c8218fc0bf800500ae025c04c8087026601840b38d05026e2a842498e3482ff04ec0028057012e02640438133202e01840b5816902ce18fc2f385f1064e33cc7028df90aea129c3878e008277001402b80970132021c099806102d605a40b38ff10c7e18f46d08ce91b6636dc32c81371796124c6d7413780c205ac0b385e70be2129a099c63d0b5a0a246e385c31c2d021e030816b02d2059c0028ff10c7e179c32085f107a212b4043813702760c9c5578aa102fe15d480b813282ff38dc24c8d04827717c42f383d1095a18fc7018cf31c0a126480b86f6826f17c42f383d1095a18fc31e8da119d236cc6db84990cb22f2a099ce291c4e196434840878be201840b585e702ce0f44256816900ae026404b80051fe218fc31e86410b5a0f8c04381330b8631143558dd4826718fc3208dfd1c5a0c9c35540879b36170c6d5406180ae025c04a80051a5e018480c8d3280c3015c04a9017000a3fc469580610d623532030c057012a18f465385ac80af001406d863f00c2015c68b8fa705121a2202bc06100ae036c0028ff1206e013c043816702d205ac2c8836b01161ad43d286d5026a04dc0bf408780c2036c0028ff1206e013c31f863d0c82021c0bb81750b2210dc09d8fa7026604dc36a87a50d6a022c37a86c1064e2ac4557832d0b32353209bc135026e029c1938cf28267001403081770b22036c7f89037009e1a84099808a886f001404382890275021e0028ff1086e021c03085911fce09bc02b90191b3910de043800500ae01841b580db1fe240dc027808b0b1640640b98fe701b600147f89037009e022c35a87a50e9618fc385872b1f4e1b1c00a80a7086e33ea363c72b0e1634cc31f8fa701b600147f89037009e022c35b87950d8e1ad43d2874b0d661e8c34e8cf106ce0404247873f086e379a39fc04f073a00241f683f700b51cae0308de28e1700147f88d9c8b171ad43d2874b0daa40dc31f8137026a00542c583271bee38147d384371bf1162e35c87870ec636846d9872b1b6d021e002805700c20dac06d8ff1206e013c043858b0ea605cc39785910d7b1af404546f59a0a113c67d413b82ea05dc03080db000a3fc481b8d3d19f204ec0808cc28b231644136826f1bee0a2470245919fe236846d282890b2104ce35b87950d8e1acc3d186dd02ee00147f88da1026634aa09dccf91b4a04ec6fb46bf8f2a1a1a350d089089e36da2c5c057000a036c0bc901900c20a246f1436b8c7e0dac8598e1b20fa1a821b5c63d0b5a0a242e18e1b088e385a043c06100ae001431e85ad051216cc2e186f51c2d018606d80051fe240dc027806106d6021c6908d0d0d7e09bc045422b8aea37e2043c087045505fe0538ce8810f1c2c0bf806107a200147f8863f0bce17c40bd816902d6021c6d08e050b1633cc25684990def37e42ba8bc884571c2c0bf836b00c2036c0028ff1206e013c115808b0e7e0f4431f85e70c7a17c425681790dee3f9a115c70b02fe015c06d80051fe240dc35a87a50daa04d4053822b19e51cfe0bb8da104de3812385c17f06d6018406d80051fe240dc02781731b423814137808b0d6a1e943a5858b194a37e22c5c0db000a3fc481b836b009e05fc0308e051b4209bc045863f0882162c1d48df48def09bc6748db309322f242cd8bca8d93022c35987a30d3a017235fc06101b618fc34484410b160ea468a4367809e040406f417f80c2405c34480db000a3fc481b836b009e164404586b50f4a1b541b3817e8d57126455046918c7e18f43208ab08d1300147f880db09af030c84d8d20886f15d421b417f81b600147f8903706d6013c030859101161ae43c387630d6e1e5436386b30f461b746db84d71a5604cc3958db28267036c0028ff11a1a013c0ba8ce902022994099835302fd135e0b3816b19d236cc24c865909ad1646136901c8b171acc3d1869d009e00c41ff805c86d701841e8901704450cb6080813280c3015c31f863d0b5a170c030844b088a10f47114061809e00147f880db206e18f42d8853100c2102c1b580570b5a170c2d9845f1b5609b4196436b8c7e1d443a987950e5e1d0c35e83dd01160e741d1826d0882369a030c057000a036c0308d1320323442030c0570c7a16b42e185b30b6214c4027840b00c2021c1b58d351bfa059c67984990b160f821b5c057000a40640b48d32810f22b436440618816015c31e85ad0b8616cc2d88531009e021c266817700c237f41b583dd0b171cfc3d1874d08bd0dae004908a810f015c00280871c0640646f740878816015c31e85ad0b8616cc2d88531009e162c0b9836b014e)))) (q (q (q (ReplayFast.packedGroup 6 0x37646ea8053022d04de321864701b60e5c070863f065a0da41c181371b2e41fc6c987ef022d0da6321863f0c7a19146a68d4b0cb2172438741378c86191c1cb863f0c7a0e0c09b8b03160e16248208b04826f026c029817f00da38dc859808b026e1d0c35b82d90f2a1bb410881ef033a35d2196c0050c7e18f46468c5b19263222111c05303e1045e0bf806d0c7e17cc2f3863d0cb204dc1e98b0705fe046c458817d09a6022c478876281c3191406d81170c8208dc07080250be617bc2f3863d0c8617c40b3816b0b6216b417f82230ba2154c2538f788447059c0028c63065a3152070c1170c8208dc0cd80db01c2088c6c540e18c86036c32281170c8208cc11b819b004a08e42f785e70c7a16c42d6836902ea03841c785d10aa610947bc84e108c90e3e0028c6318b6410c029838319790386298819b004a00740bf80050bde179c321864518d235f4676900700a6029c0fb85d10aa61bc42128f790eca01a424786cb01f203821b4c6430c8e0e5c012801d02fe01b42f785e70c8a05e41c783690ba2154c2128f7901da01a21b4c005191211341b4438f804a00142f785e70c86191463485d10aa60f4c07a8f7886d300146318c5b2086014c1c18ff8822f036c2f985e7022e362c6d3836902ce0bfc31a8cfa86d3369c0d1822380a6372c6a08383013632f208bc63d0b5a16c406d85f30bde179c3218645022e059c17f822306d21bdc01d85d10aa61094034818d07a50da60b38d7919d20cb616e838f0e59088e06d832d04461aaa196c6470c8a09742f985e705fe001431f8c651b3635e467482dd026e23ac1088692822f18f42d680db0c8e17cc2f38643072e045c0ba822785fe0f4a08bc6430c8e036c1cb8645044e0cb408b832707aa174208bc6430c8e036c1cb8d7906d2045a111c32701b6191c31f86450c82097435c874b04451ae6002863f0c821d2c62646ab864e18fc00286470c8a19046348137042209646ab88fb047e400c65046898d72022a1b4c0530c86191c06d8397044e0cb41b4832707ab1a2401d86430c8e0e5c2ef863f0be617bc2f386450c8204dc1e98a7705fe0e0c08d8f7b042214b469c83d51a491a2601d85df0c7e17cc2f785e70c8a190409b83d305fe046c7bd82111b8614b46ab83d58a3e2aaa1b4c03b0c86191c1cb817f00da17cc2f38d9b1a5636cc04d8743089a04dc04582d905fe1adc08d879500d21bb42129092865b191c0af4227800a18fc3208c6518d20da462d42238c8e191412e863f0c82328447d8693042204de32385f30bce190c17b813387260f4a08bc64309fa18fc6cd8d2b07062bfa06dc5f30bce18f432085f101b6344c68c8d0b00e2014c138811709ae34845658f850466113c6848c91047200cc03c808f07aa341c266865902ce0bfc66c8d1d094e0b742498a3c822f342c13880531a3201c431e86410d2216c468d8531088604cc7c282371922066c08b41339a321a4468d84430c7a16c429890971a16001462b85f30bde17c40998093013a3244683803b02ce04da099c27100a6281a06dc0db026504de0c3815500d2083c05c83e7036a009a08bc0930b19036e2f985e7065a04dc06d816702ea088c1138425022d089e0028647191a32241138c651f0a057a111c17502ce04dc34482230be6179c42b46898c8613f4002863f0c7a3234644865917e118d616e863f0c8218d22c5c05305ba1aaa09bc5f30bce04dc196c2ff115904de31e85ad0c821e6c0ba869102ce04dc111c64309fa18fc31e8641147e2fc41b08aa8826f05d4348864302ce13f42f985e705ee084c002886918c9036e06d8133800a1fca06dc5e7212e17bc2ab85f30c7a190406d8d8b1c5241cc34490971c5241cc2f385ef0aae18fc31e81750d86389a06dd0970d76179c2f785570446414c03685f30c821b1c17f813302d61be406d821f15963e1411982370472066c09b832d1b123394694858b1a9e0e8c0538033011e006435f8074865b0b7467c8cdd191e14f4047858c826f242c83785351215036e2f385ef0aae190419680db1b1235e41938575026d1be62f385ef0aae18fc6cb8d051c3e0b7429b8a42826717cc2f386c705fe425c32081330df222fc11946c78bce425c32385f30c86059c0ba86c704260bdc1ca83d28d130bfc67d82dd13f62974531832706ae16246d38a0d0d12297a06dc2dd01b60c9c674432d8c821f74193832c8df31be46d9490b8c7e290a363c5e70bde155c002863f0c7a318c6468c790d8e322245fc28f07a51afe35f86ac915b18fc31e8641152a2e6c1b08a2680f3352403c47f3915a31c206dc64105ba33e468287f301b51f7631f85ef0bce36942ab87dd148522b61098dda8def17cc2f382ff000a18fc3208c6318aa1bdc63847b380460f32099c3270c7a19043d98575159a196409947b38bce17bc2ab8e1f0f6638da434c63f0c820c9c55447b38c7e190419382270f662ab242bc21305ed210e0028c5b013a320237ccdb70bde179c6d285570fba1be23f9c7f31a0920be23085d08fe715d467447dd9b6e14f46bc47d7a0261a723d9c5371b2d1d2e11e88fa87a70e3c1e9474387060f4a39fc30f05ed1cae80f8dd88e1f16dc603470b8a9e2ff237bc32705ba27d237ac2331b411b5631f863d0b72196460346c78cb214f45fe46c18c7e18f46038bff0b2a2fea35ac5d10b51) (ReplayFast.packedGroup 6 0xeac2fd472f80b2402c31b472d8cd63e1a395c66f0c46137c297472985c61c76388870c8e2f19cc7c4470f859a1c2e02480d28e03040431b46ff8d3a0bf6045813485eb0bd42f682fc8df341541ee46f780d640ba2c6c0530b191bd601e80d28d1f015434746f184ce358a09dc2710275018622280608ddb09ac833405d809e017202cc04f00b1017e027805e80b7013c02d41ef80a607ba114c06f045104d6036813487bf01541ef43dd80aa0f7203ac06b00e90f6e02a83da87c301541f041f380a607ca0fbc05303ed07d602981f481cb014407240df80a2037a071c05101c510d6038843480ef01ac03b413980da04e209bc5fd026d1ba63ce87908dcf1e743ae46e38f3a1c7236ac7a70dfd19963ca86648da71e543bc46c78f2a1b9a361c7a320d518ee3d1863a8d831e8c3c246bf8e721cda35dc7390e511ae639c87168d6f1da43ab46b58f161e0a359c78b0edd199e3d586668d571eac3bf46a18e5e1df2349c72f0ecd1a4639787528d171d943c446878eca1dea342c7870ec51a063c386e28c871e9432146698f4a1cea2edc7930bb5199e3c685da80331a2c00c46658d0e0062321c685003118ee34080188c73014c3504637814e037602880dc8c6b186c7de46338c7a199a2f3c5fd0c75177e2fe8f8a8b5317f47c645298bfe14a2169c60105a50b5630082d4866b190419a452f8c7a1992296c63d0cd1131631f84c4898f18fc26344c98c7e1322261c63f0985149e2ff85268a5717fc29744d78bfe14aa265c5ff0a590b4630082d085af180416b42cf8c020b3a22cc5fd0c71113e2fe86368677190419d43378c820cda199c64106650f5631f84ca87a7186c7e843998c023e421c8c3af07d900160028c84871f001463a4369800a31c2196c66f0ca909760868180844f1e2c380417f8dba060a09bc61d0c6504ce133809b07060a0a08bc05305ba299206dc3990c9a0e42045c7a30da501e60458ddb01b601e404585f30bce05b417c86430c8e04ca045c0db02ca022a061c06b0122090401980748117036c03c808b000a31f41058d8b042235ac0ce8df902fe05b467d805105ba07bc37487a30e0617cc2f382ff1b9604c406186470c8619041cb8d4101360e0c4f68283044a08e483b408b8116082c108816502da045c038863d026e361469a8dbf1abe099404d819d02e2380c4b7858d0a6214d42d88086826f190c3238397026d022e0b680050c8e17cc2f3864318e231a40b28267072e316c0458ff105fe1d0a045c07102da0014634904318aa316c0288383044e314407d81711912113404586b30f461b740c24227800a319463486470c7e19140a88c4d04ba08f44824079800a01e4103820918d901e606d816500f107c60028c6c80f300143f980db00f2084c3238643072a036c09bc16d0be6179c113411780a2014c67240798262030c0b6800518c631f462d8c5500a609c403882dd022e3234227857518ca40145658f850472317c626808f006601e208bc07100a6001432086911902210c221808b0d6e1e54376811703ee066c0d1823718c9045e31e894c81b7001406d811718ae082c688411781b6001408b80db1fe2191c32281f1065a04dc105820504b20c9c31f86411b7623ec11d8d5a826f0cb419381f101b63fc40028137040631b209bc00518d2191c31f86450c82317c12c8136865b036c7f8800518ca082c6ce41f181b608240f84289804a0f320f8c005040e31b208bcc710416376a070c3e90951036e08b816b022e038468c807101b6344c68f81f11a4219641448d111a42343c0028c570bbe17bc31e86430c8a048c108836b1a1217242948d150b6e147c61942899a42343c32186450b9a1b5468d41f19a2607c46888d0b1a1e347c851800518ae05fc09182111a120a240488c91007601a421290968513067419641f19a3e428c6898d0b00a605fc687800518ae18f432186451a36027c68882111a1217440ce858d0a6216a208bc0e11a16014c68c807101b6344c0bf8d0f0186191c3218641072e341c1c1809b022e135c690844f01161acc3d187031ff2358c11c8587051208d208bc09b1a260e0c68580530e860b6422c40e181b603846fc811703e205ac1b4432d80a60cb21b4cd8500da380c2268ddb000a31c42ef85ef0c8a1904091821106d20dac6fa852d071e015c11b8425003a01a21c7cd5f1b7e191c31f86451b42096411d851f12710dae0208f7a86d336fc0028c710422357c0ce826500a618f432186451bfa027c2c685310d69045e07080db022e07c60438dbf0bde179c32186450b92153c2db86c0822f376c6df8d35013636141328053000a31c431e86410422357c0ce81170b6616c429881f10dd21e8c3818287047208ec37a432d8c7a25342c641178c7a16b2070c11702d6038408b85f30bce0f4c0b382fe81c3190c06d86470726045c07085ef0bce19141b4832d1b2617242a7838e865b0da419685ef0bce18f43218645061217242a785b70a6a2b241b5438f8c7e18f432c86c11806161c5fe4369800a177c31f85ef0bce190c3228c8d1b2e084418485c90a9e14a41b482dd02ce34121b4ca43148e1564520432d9bb2375432c8dd91afa18fc2f785e70c7a14d43854137847623ea08bc0db022e05d42f985e705fe190c323839707a5045e321864701b60e5c0708005026e31a46be8d2f0e56)) (q (ReplayFast.packedGroup 6 0x32662298c98990b156c6424e37812601da653c66f194d20be33c882e8de3026c3784bff869a2ffa68cc35b1f95343603680711a3201bc83c8d0c997319d465c4d1f819a347a695c66d1a55385e2be85b31c2e200271ac04503cd38b621e843b004a0ed451f82349c53084c2e54e27828e131a711c1471c3f13142fc8f969c3701b4037890a848b06f41224e179c2e01ac03787cb037a201412286fd1209385e2bf88069c270abc17b4e1186423e22706c5f70aa538160808d889c07402c02d48b1847604ca347c8b10d1d3806311847509ca128a6fec66f0a5937e62b2855f156d37d6258846f093d184e30986090c1e31026f9c5670ac215ac6134def9116157c4434d919f3a102c6c84b738ab2159c2b28b729bcf2dac6408b649bc7403c0714ddb8bf61cdc6ecc517004d06b60d68230877f00e4207851f077d366e1a786791b35375600f85cf054e034a6e7c1a903fd351629e8d448d371a6c32d4dcb8cda19526e3c49901bd370e13f83889b7f105c7034dbb8c560bfa6dbc28d091936ce0ce81ee9b5f08947ae4dab8b1e0d6c6474da78c1218c26d2c4070826399a6d0c417083e3d520d1c1a30b19367613590629b3715fc32a4d97828e0abc19a4d938f323f5c7e14d91883a107c7ac41a7834e06943334d8d8a1e14a26c5c5f50bd212a26c4c271045515567eb82c28aa315542f485509b0b040475f459785ba09c462b443580e20e8c2cb84349163005c00388b09afb15f42934669877e19a434f48eb91d601da6bcc5810ca91de614d87789aeb1abc1434c6d8c3231b26b8ce630206392a6b5c0fb1c95359e6b38101020e3aea6b3cec301fa3b52072c1f7201e03926b1c35b1f96357e1c28d5b8d7e1ed26abc343028e05726a9cfd7057d353e28785528d1f1a3c1114d4d86820cd26a5c39f07f60f6a6a4c19d1a8b09cc111475388b61d4c3a84d41807601a269ec2690122416269ac0510ea9173e23b83b70bf5172e2e5864b0b9d34ce5cb8d330c0611d426f8d3517e134e61db843a9a6b137c0b684a69a6718245c44d2f86120e52695c5a50c4214ba694c62b0bf5349630f8311089d348631584a69a3f0c1462a4ce58c4a0dcc6724d1d8ca63fba68dc50f0a4d2c9e2948527009a2c9a68bc62b094534562c385070aed344e1e083c3004d344618c806702551ece00d87b29a1f0d6c1c34b078c3606ca3b9cb070ee5342e0e982d68c6718843194d09868a0b3a683c19907353416033812c9a070d846224cfd8afa195267dc3e9085933e67eb822099ef12f4679c0bf1fb533c6359871281c3189c0704ced8f323f5c84e4ce98c2e3f02672c6710a593386112832f0af2337635a8726917f112c45f4ccd8c16333266ccfbb0f5d330e66182e4999b0b943188cc38d321e8254ac601152932f60ca815e997318742274cad8dd21eba653c4df09f5329630e81b38cee113a0d8c1b1036617ea650c34f00f9326629e83e09927029c21b444197e21102648c27120b1092e125807c991f183432e4c8d8e661cd47eb875f1ebd322601f8068990b15a42b28b709903157c2b1855b16d11ea63d4879698fb11d451f4c798a0a14824aac9551ec10ba674681051ce50b8617085d705d131d629e8e9698e315240ff4c6d8cd63ef2634c0a1014e39d221bc051086d319630e8c638cea3ef262fc5150c5217ea62dc4530a660f7262bd04701c53156153834d05a131462bc8351043e0cca626cfb70e69311611285891e41301e1b08fe298070c7c2d44bff819a0b425fec1d3059d2fc623a84c49797162432e4bc9875e0fba595c6730ca90f3e2be85d0878b0f1400f83ce964f0ea41e34b1b9f7a17a42944b078d720af2582c17b09f52c0e0f082d495ff051c0b04acd8c560be2565c67b052a1722564c67d09ed2b060b584f6956319e432a4aaf80ce04ba556c67908c213fa554c29b06b60b92550c5f50a52149c02683ab078d2a561a28654950b0a9c16946fd8d561bf2540c4cd1fbd29fe0ca84f894ef1c947db822094cb065c1ca4a5d86a20cd2521c62b01de129a51fc1470989281e329864d0b8d27f6033843093eb19ec14a839a93cf1e6431849818a261444013496f868219524abc18b09f925564a28386848709fc121494d83b60b3a49cc351070d242e14e832e920b01c4037857a91f70a3c1c948f18ebe18c22bdc5050af51d1e029874720ae400482c800f044523ae8388740917f0e8c20588b187ba1f5e3eb805c915b00c404b841700b921a6048803500e9215e23a84c290870b7406e47f388ea136426147ef808e01f23eec49301c91eae017805c8a8b008c05880b307ea14fe29f85450bf51e9e26f84f68f4b0ecc1d885fa8f470d34167411785ba045c80781ee8f3b011c3cdc737078d094e129807c8f2b17a42274793854e0b3a3c8c6230cde137c296478d8ef6016a3c5c71907091e262e184668f0f140c290478584a201f23c1c02900bd1dfe0c0807720e21b7a3bec2650a6a16dc2d0477b8d3e41c403b46fb853a0ca2114c6fb04511de615e8fd70e660e123b7c3a7078d1da68558d008ecf124c0c0895501bd1d9628f81c28ec700840f3475d8192072c01346fb8df61b6409a4757874e0fd23a9d08100b91d2e30085fd0645096e311852e84af096c32982568e87008405a82d103cd18e631c900f0c6d1cee1d383ca8e731afc1c34737875a) (ReplayFast.packedGroup 6 0x3d9c3cc900706b634647f3918302fa166c2cc82790eaa1a1480084d108de03643c78df505c20a8c6a2518386b60e128c0c09500b945fe0cb81471a3945f626f8d2aa2eb45d48be90b9173145f62f68c6320c11e9e33787a6a2f7136463e517992b606f44f451778c2245ce1ad9172a2eb45d48bb50cfa0c2065c1a190a7219e057a8bbce2d173145d609f9061068619047fd910da21a0cd28b9c58904fe42f28b8c60f0c2228ea8b7cd5b0cb945b61ad87391fcd458e30d8c6286f70d0c1bd9162a2d70ef459e4a4581aa0b9a49dca45203e24ea8b4c5691309459e31385fb1bb314546ec51658686458e09f8334a1fb145c87e5161837a122a8afc35122bb051c19a515b8c1e036468c82a5854a12723d4c6050f5141ce33d90728ee71dcc63c51598396076401351578c5207f428a83e70aa51ba614d86110dd1455618e89f4a17317e485c46d58daa1cca62fc47718bd44262c491091ffe15e28a9c067085942560bb8d2a93cf182c4f3448b891612142439094a2a312f4258889ea29f1c7415f506f86b6162483750b3857e42cc24e514d8d121a14268514b84fe357a15bc34300420ada8a4c1bd1371451e2738c7ca28b0a6c05f82bea2870d0c0a390b90bf20dbc19a5141826205723b1c0490ec52c1e18f8b06a27f0c6c22c513d9a323f1c82d49678c1e18444b347b18f6244ee2828578a173051c1a190b9147d38b60a383431c5944e662682bea26f0a5c10b4119822a04640ae513586361cb2899c7a507e944c62c18654a25f0574896c15f2257010c0694fb58c823ed2894c1471c5b3e5c85c8e2d098d3dae7b58630a24f02dc07b51258552448e18c8bfea2430c545ff494d8636253288fc1db09ad447623b85faa23703440f282d4a23343ac88bc04702c141861a18b8f028e42e483051159a26149a889c5891fcd44461888458a21f080c2a9510d82d23472885c3c309ad09e613e82790d1144262c486110cb5441e21d84c8a0c3051c83084c6a20b11d485d5103843e15e2880c50f207d43be31390eea1ff0fa421750fd83f6154a87dc205085943e628784d6a07f0fa481f50f7899a14b287ac62921dd43ce2be8d8ca1e315f429550ef87d2154a876c31d025d43ae03e8160a1d3007401283c6a1cf010410b50e5899a422a871c1dd0a552d865b088b8a1c312e425e888296c312ec5b050db8536182c17149d393a612e44cd4a178972285a86cd0db21b1437e0c990dd82ba05b409450db896212e45a150d996c212bc5e950d78c0a182c3038a62a1ab144c0e684caa1a7141c2c38578a1a316b42a650cf803a01f2866c56b133d432e15a8334856f050c85342b5856a0adc01350c984fe0e12863c1dd09ad3ed61998fb50bf5372e2ff857d1b9543161d4843aa18718147ed5091a12210ea628c5070b2a314464750c18c5207f4287854ea17f15f459550bd9abe197285dc3ed0aa542e60bb8fb8a16f3f9c1ad8d5ea16b0abc1bc83349bb718846ed50b39fae1d6a858d0b10aca15ac5b350b1985615a45bb50af8b0a1722855c57f12dd429e1188f96a14b0a6c7ed50a38832104c2038f52a143144c0e685288aab18c40db8554a13715f468d50978c4e17ea84accf118f1424e0fd8517036942462be8fcca11f16548278fff191d10fe2be843e8ef30d6c3bc4ff99ff2128a846c0bf202d40de81b843c879701341e5443f9f9a10fa845c5950c1a196a4f3c29b0f1e279a709c1fd1c2542262ee85e10a9941fe24c8e8ea0fb11842e5507982920dec26285eb0a5924e60bd8938a0ef0a6c30a8666a0e70a541c94cf199e20b0a837cd5f1fcd41b630e8fd0a0d711d468b50478a1e18a482350678a0a0a6c308905b0e261c343598667090231e280fc1bd0fd3407c7b0476d85361fa4318448b8c621e643b68fd718f2122c16150658ce63492831c62707d2128a830ce2d1c45417e0de905b85360af2711c3431c4541562588bcca0a706f4161504f8a0e16542bb504d8bc61952709c6291c25412e1488258a09309dc12c50438536410a823c1fd0aa540c614890308a330edc28c50438a6a0b8a7f7c4611fdd410614885d0a07f189c2a6503d875e10ea81bc147076b13141da843a8e731ce43da503183ae0962817c6050c1a309a813c33902de0cca80fc29b0fd125be320896ea03b059c25245578c36155a80cc221057e0a6c4fc50178aaa18c280ac5650ad226825bcc5650ace2de2478c7250c0a23c2808c16509f540361a98954a00f0d6c4aa4ffd8046007c06942c185360b027fdc5fd0cea19527fcc5f50a993fd623b80269fdf19e427b4fed852209827f3c61106b619727f1c1fd0aa13f7e09f815e9fb3189c2514fc59f8a1bea7e6c3b70752149a7e4c479004d3f0625c8b5c9f7712e45af4f9d8bea17a42514f9b9f8e19727cac61d09453e4630d854c9f1b084410982609f1716242ca8b709f0f16242ca89de8aab15543cc4f8588f217ea7bdc09f09552cae2fe8b2a9217242c7e2909c8f531ea43184d939b263d823d8c6b50f6219727bcc58f191d30262b18c0898af014462b4f5f83ae14aa790c067024d3b0e21182169d7f0d8484f895992b219723a9c0990ea5301e3088c068ebb07643ae4743815a1d0a37bc0910ded34f60358d3c9923014c648425d812a097226ac44709a9045e13881169beb18246fa4da18816368274bc19509f5))) (q (q (ReplayFast.packedGroup 6 0x234626684fa8a2709b47d785130fde23448ec867910dd23462be830f11a20f1c2888529041e2122468c1950082012c07581248a271fbc13686791f5e144c107820d10924764437c18b109713ec0b8815a909319e40ca812d108f05d427d483582b6359c0988847109621bc468883512162122425cfcf0f321e844ba86bf070a460c2e3c3571095144e3f7829504da15f42ff8d8d0a5217bc2fb85e90a261e6c0ff80410096086419181951c9d09b613685c70ede476a2e3c26d0ede47743f782330b8d1dbe2be8d8d0a1e07f48ef81dd0edd171e2be8aa10b8e0774291820f040208341e38b27074e3cfc86c862b01ea12a279fcf391e3a3abc7318f3d1e2a112c2058537011a09ac34745c78afa17fc29485ef0bee17a43cd804b0b62119450385c1941e0582136cfaf0afa2a848ee85ff0b82171c1bf919b036e077429181cd078e2c9c15c83a700f217ec301826d13a62c346108a17227a1c7426680d5237109b62be85c123ba466c2918b270b8e0dfc0e681dd078e0e9c11a85b323aa3cf479c8f1d1e6601c402a844b04da3cac3f78465237e3abc79f80931fed4756108846523c1466e2ff857d1b1a14a42f785f70bd2144c3cd804103fe085a2e3c67b233517062be8aa10b82148c5939185171d17160b884c88b8315f42ff8d8d0a5217bc2fb85e90a221e6c02085c50b8247522e2c5c70b8a0fbc8f0cd911665171e23285c6a3bf18a42a951dd8bfe29462be91c920c1285e50b8a50839f144c0e78528a3b711948ce51d98096034a8ebd107004d475623291d38b62171a8ddd1bb165947460b4815aa39f0654558815f0c7e05bc8e5511d804e2f8e0a190ca8c2718ac88e41e58c262f8a09ec1e502793e6e1ab8f9b213947360258153078e0eac2644d6b896212e456a4bf189b22fc26b3cd671ca635ac72051cb887a01e28e4c64106862ac28e3c23b0709471611d86fa9f0b189c7c251c38c9a058a8e0c57d0a5146fe78e8f2b047a3aba882c1770669433e32685c891c30d6c1ab88e093db0d5c19549758e463f5c4ba909f213a25824bac9750fd227b24b9c35312e53b662f591049d8b154454a8390828b05148674d2988ea34a271bc0351c6d395e15482d09c9f229c0ad484790da233c4238833121708944854e4589722a226c2ce4f1d8a361472240a18142037a727c6951c9e041c76c469581f603f472b43e3804a05bc1f1807883a31a5415e413d869a074205cc13d02ba059c05c51a9a35225728dec611155146ee568835314dd46e625290d8a36f0d5c1c351b587fa39ba883c47d028a441a8d9c43b09851c7682d871d155146c60a084c4a33711942e84cc38c0a330c7e74fc5844a3f120e8c1d1234246c28c4d189233546c606482d0a35f0d5c4f751ad874e46828d5cf2f1e0608ec78f40b785f602dc2fd51a9988e089456851a78c563e128d2c5290bee144428982d52347032401351a185560ab4013519f85620acc013519d8b62172a7f2c67915623f942e44f6b8c0a3daa34dc6050d35466e54183611425466626684c2a32f426417b487b82d205bc0ae487590ea21ea8c7c62b08f20acc2fd4c21a31e30826ddc17709da05d46dd51958c563f828c9c0ef05e9464606682d693e70d5c1ad89f2961b2c3425c8ad8a31f12e45b151879fce461c32e518d9e663cac1c18efca3170d4c437518986b6461e1ab89fea30b0504264517f8dc61eba058c0b1016617ea8b8c60522e13f1684e83571f8945d61ad8964a28702d4254510d86ae3de2867c47d09892f8e3038be2a17325841b089749c3f051c70f8177066d38b60ca8aac90eb12c425e88749a5f11ec21d4d05832a03bc1878d04969305ec27f44af895e12ec2598b4895f7234c2598be690f72bec259887a905712c425e882a968312e42588b40952b189c2a748a782da049a257c88b095e229a536c937096620ca479c0d911e5292625481750945272e302860917d12726302860b14d9271e2ad856513bd25a60a384c8927b19d4692493b832a13fa489c18b09fd23f64f48567134515de28285768fff086c644821486f7157461e42a385461ffc47e82a3152a450c1bd893b22e91ffe1518d2f06f64184151867d22ea0d0c32089c70ffe38b449d437ba0c20a8c33e819722ea0d0c320837b0bca0aa41578655127a45fc48989a9203e289a49ec64120c20a8c33e834306f61ffe2f2913086f74184151819722ea2a5471687ff11fa0dec489caad0ad2244a1bdc37b1c5a24f430289c922c225a24e4d01f135124f64e5901f149123f6830867d032e0d0c1b688fc8fff0a8c54a8e2d22ea24f47168d2f0ffe407c2b289c89a5f418433e819706860db46974e2d828e433a54ad0610546065c1a189c7148f0c4c4fa49c785464184320867d0b062a5249ec56512791ffe2b28a4685470a8c15782a922ea42e44d487ff037a248a3ffc7e9144d1ff606c8ee685470a8c7168b94854738b44919175230a0dec1518e2d173618148b089a8856f133468c42a3a0c219e415b83430c82180432a910d138e0a8c5cd86050c621e643cb83030f023d9c167856918a24564598915717250a8e491850517361ffc3fe8a270546448c448510da0c219e430086410686195457489c78686051c886493b9276271a245c609091546168ba8e2d0aca2e5a170d159059d0a8e30286310f421afc3cb87590e22) (ReplayFast.packedGroup 6 0xfa42b289270a1e154c2ff8faf0a5211e4101820503e2248e8a185fa8aeb186449789231252156c4938575124a019c2be90a123da344c23c80e909c2129a2bac94d07ca186449789231252181c2ad89270afa42842ba830711b620a405f8619125e12f42be85550a55253630c892f124624a42ad89270afa42844a688290c3224bc25e8619125e156c493857d148a24924a6c067085a344c23c894c948b1184417842f0412084c8e6492387d229142fa84a309ce248a522c3e91552249c30c892f060e236c2a685530b0a16940f481fd126224ac47386050a0a0a6c8f7869b0c62279c266879708da12b43888a4495531864497830711b6143c8798553036e07f447391ef0fd1186630c892118ca249230ccec3060e236c2378321062220a447380bf0966036414d861715520afc498870d0c3219ac388875905ca43dc24e4aa985360c8418f8829120603648a78aa89d873e2433a8924860f0c1c497831b0f2a249c7618673125a15642ef89289d870c1c497831b1f111e5618d81db1d860b3c329864d0f2a14a2761c5ed0bee113c3258528860f0c1c494855b0ac6157c4938911125a15f47c190a1078215d6689910712450c1e18388e71faa249c2b28569125a24447618fef1206072c0ec91f30aea20a4033892508c247b42178a07874e0f322bac92508c2281c2e58201041a1544495823107d20f9c81e8921004e03643a18ee51dd215d476e51f38b0a1694498835b23de3daa761cec312063fbe1a28a47062605a48394ec391ce3b0c31389211fde1ebc3af84b11ec13b0e473860b1d8647bc7b087971ece1c443ac91f30a9a153c1e883e903d224848cd8df511f203641cc8319105147ce2c285a51fce24c2761cec311cd466619f82d49d87140476191ef1ec21e648cc892107d210a42308924a333249c305846f0f1e0a8415188f89d873b0c2fb91ef23313fbe31089311a3224942668fee9d87182c8f78f610f2e1e8438886bf233217b415488f906a6466c1c281e904ee3b0c2a951998c024664025834d05a946663d983cd07520eac8cc51ef896212f449289211052118403390fea3333d843cb8f67124618fc6ed8931233234627eac30711ce18040ed850f09ae43cc29483bb125a1914329856b12220f0c1e091a1059e0b5418c80bb105212f47b08799051a1234236846f0bf6189c490494d81d212a2183d1ef125e0c1c30f844f0c9a1e4c7ea804923e624b4153894d124e159c2ac89111252455c0fe91590e860bea8f7c2a7060647e48f78928a3f30c0c8fbc2a70c5207f48cb51f583b6143c16786530a5147ce1838fd2a3e314541f58552a3df156c2b1855f124e244449681db0afa0b4c294852b2142344c0578d39124547b623084309a7317d469c84c8995b32b432f51eb8c7e2caa8f4c5ed094d29b64158a6c8ec3134409a901b0ec1479e0c6837101b547861a291e0a15b0d140ed91e0867b0cf48568336a3cb152421651e38326036a180c3011fa947861808792a3bb0d1c149867b072d215e27288568e3b184438e4cd98c2233647e546c9809e1b226a5c4511a95476e22583a307b51e3620a878c9d73041c0808eb8a37346e439951d79e2a0b7479950f786a243da8eac09700b9473e3048fdc86ab0d541c251bfa37e0bfa8e6cf390a6e3c5237cc3430669114e229819d0df146fe1a887a8a3731c8c8dac29d0655469e14e8666a3370a841a982e2a32315fc33d82930b9144e68ef85f705fd446e1a69190948f0d145235033869a446a6e5c63d1b95073e2c081ce9caf0cfc72b459780a6165a6a2c06d20651be629e86f91a894356208803100b5324e0368c9289fb19bc27e50c7807a01a25fec34b17f9425633784faa12342543194faf8a4e42846894f3f80ce119a767c34b0ca9393e02583c689fb136c27e4d67a27246da095c06701de04aa593c2b30562143c8ab8d13218e467a566cecf1cc603f47734a43808e012c0ad414f8afa053c1a681db0a5217dc88d91a492eb16547a1490b9b4246d4735486f81e60fbc25442f985f2080c17f484ba33e469a073c0e705f51e760778a430bf22b320a7c57d0bfe053c1a781d7052214ac29482610bde17dc2f4879c906b18a40fe90ba8c8f0d240cb89f48a2714ac2948511078d10fe08380fb1c9109b62fb85e905f1053e2be826d2136053c86a90e30a4e144428986790e3d053e2be826d0a4e17a42fb852b040208348cb86470afa09b429385112136438c0a7843f01a602b488383ef1b162d04257443f8afa09b429390d521c61444289867900fa21ba0a7c57d04da149c2f785ff23ba4354871909b0a5606dc2888277052a144c558864700fa0834100820f046a053c0699107087e0fbc79f414f86fe20d40a78f371cc63c747578f331d9e3bd4046802b082e017419380a30272406c34f483582b605b441a484981d60bea323c57d04da438c295820d041e149c28890d51092144e8eb8b8e84db15f413686790a261724323876f0b61191e13686790afa144c2e887ef0b9247748488faf154217fc32391d906d6196c1bf832300f2086c10e81a90a460ae42d885470bf5196e1a4819702c5191e13686790afa144c3f785c90b0a47748488faf154217fc8e781950c8e13ec266884b0176012c8e683c7004a144415c85290bf606dc3018b9b0cb61eb47eb82c31351212e0ca86791095)) (q (ReplayFast.packedGroup 6 0x409e1a09026a48f319c1c18c6ea48b03d46904f838cda3e0a921c893017e26b2908c49501c547f602683cca35f011c70ec5ff24210a262ff801d0511365670c848719a1361e6c385350a6e38726c3cd950a66361a4b5c04723f92136201841d18ed171e2e3884c91db25ac47681bd149527de1ab835b13ed38463398e1095fb0d6c8d74aa7954e28f41a98afca483103c7ac523f852a087291ec1fd04352a161828a84a47709fc3f352399ec23efc7ae504787d2411a687cd0f1a3148de30d913ea46b0a442e452338bda17dc2a65231844a1f9a6b3c29d1acd38362f68e0ca45f39e428f8e84a45b07f42a985f705ed48ae83d91b4a453009401182b8a44f074c88d4b2b8afe2caa912c16f1f2d0cb631e832ca4470d2c0e9825884b7139412d516f86ae45bc8db52218c92193c2e8521f8bfe180490ec9c713ae157c4ec521b8bfe180490d899d0ab6267a90dc5ff0c0215a42b189d6a433026404b8dcc857b06740d282bca42f47bc6535215832e13ea909c37d0f2148461d483cca41f105420d8e08a41b0994111520b878a381a83bc50320ed23ae04988eb23b5435604c90d4a413138c6fe52078c92193c2e4520582ee13ea901c5ff07894556324818f22a948063248912a3cf47bc8f351ff80821cea8fec5ff0e7547ee1e28c72a3e712f44448565110947be2ee85e302d6059c25351e78c92455627084faa29f17fc25e88b5229e455445e91cd8abe230245ac4bd116a156c45948b5897a22d28aac5650ab645528cac4bd116d455625e88c6a1db064c876412b861e04aa8a7c649158311845608aaca28712f445051118c520bfa882c29d065f089419750fb862641ca47dc31f11f541261a98f5d070a087c82450f78162009a7eac1b104610ce611683389f6b16040f08d8c9f53075c2c085289097212c0134f838c4613ac2964f6f842a085c03383228d5f05c4882404f809e025c131868886bf1abc1af4ee98c7e1952152c60f054a197a770c36105420ca276ec3030f253b0e0ad8ca102b93ae6328815c9cbf2f8425988c89c9309c40fa4a7d8c4e43f48f88026941b2c8453e8361141919a601883a10cd238fe046805c8fcf3d741a987e69ae30c240fe82149aa71b8c37382e50bb2127a687cd5b1a1d1c26017805a8307060c34087089a3735c408681011dcd24de49b810d02023b8249bce490206397a498c0a701bd24ae0538134924f0d240af46af8d5e0a0a347c5370d1d112e210905087bb0e8c22583dc924300ac02d49038866130a195c2a1065510fe75c843f1c7d23ce037806d1d391ac641988f3126d037635880dc91f3187c88848a78cea13fa3e4c3af07e91d1e29a8d490de61a842b640118e8e0f7400880170b191dbe06b87608edb15f456546eb80a2014c17346978ca6174230cd0450cca11c4050457589b613121e1c0ad01ed0e2605f8d5286db03bc09643078c3202de497836d125a15942b5855f124e244449485ff0a1e0e2468d84d70c8a06dc0e681dd060e239c0fe862922ae2c9c01380b7061e1f22183c619125e0db44968565124e157c49483890a1e135c0db876d060e1fa446d43898c3224bc1b6892d0aca249c2af89290a1e15ac488876d0aea2484304830711b60eec1e1838911ce1a5c4148067124a065414d87e91fb606dc05d85290ca6229c87543898aea248430c892f06da24b42b589110aca249c23783bb0abe24a428785ff0eda0c1c46d81fd0c522c9c2a983d1084600142fd8da70f321e5c1468759091a37d405f80d51ede20a21b6c76d0c3224bc2ba89210c120c1c46d836d122215a42b189270ede24a21b6c619125e15d44908ec310520db44818f650f421afc49286eb04ee0e240bd8aac8dd724942308ec306da1f240db8619125e240c18388db10521db441785cb0afa161449589270a0a156c0df81b912521bac2d288e7126207f48ab82171ed60d5c032835111f2467c8b24d75812e35d402e47c98c3224bc2ba892110520c1c46d876d0c1242321b6c30711b618644978edd0eda15d4490836d124e17fc2be8d7d0a5617d42fb85e9036e369c3cc8fd7213a23e47d4836f1f690db614a830711b618644978ec3105215d4490855b12523d943cc8fd70f92239c18481fd0c52455c10d8215007e06dc8cf909d05ee0db447c47c98c3224bc2ad830711b63ba40df81b90a3a1bae2ba892101b20c1c46d829b0c3224bc3b686090f961f247b28ccd0f2e1c44173827104461bac4f3847108e6190a774c30711b61db430c87e9125d3b96187829523cd3b7630c892f07761db42ba8921060e236c34b88291d8738b4492469788de02fc24686971b4d2aa623789e70a3a1fa2522c193069245523b6c57512421864258892e8aeb186449785750bd2189c494855b0ac6157c4938911125a15f47d785290eda12f44928829105e019c074820d1247063c096476d8c3224bc2ba86271252156c49385e90abe24b42be8529036e18ac4738603060e1db446d45758c3224bc2ba89110972248a4a6d1f1233e4652491c575060e236c30c892f122215ac4968569124e158c4949091126218143b7d0f3036e426c3b6876f11cd15d630c892f0aea24b42af892907d21594493850f0aa6248c87d84d6924725343228619125e15d4496855f12520fa42b289270a1e43f42ff8d1308f2248a4a6c619125e15d4496855f1252) (q (ReplayFast.packedGroup 6 0x45c71c813b08463a1429a8e9101c6020c74380811cf6014c0ce87c9091e07bc34486851f4e139c2688e8e83df020c74383af010239ec1388e8302de05dc220419d80223a2c0408e7b00a63a241d0845b0ea21d3439e86c3077e09ac1328e791cfa39fc0d58249046104ee0418e87010239ec1f783f31792007c1d8848f1d1201a403880f901da39cc2cb8e8302de05dc1ea8b30822f045c0408e7b04e207b474188b116c2168a08bce8d04ea1c04001822a81c701c40368e891cea1f242d5816f1f0616c2041c11700223a2c0418e7302ce05d47478e8d09f2038c2008491110603b45a1411780223a2c22280831ce605b473a806d010239ec02981671cee02740b98e8304e21a24342905920ae05d474783f7095616cc746849109aa0f8464c86570a6216bc74840e3810639cc0b98e8300223a2c222817e81073a340088e8b088a020473d8495010639dc072816502d238e473a8e83013204ea041c0111d161004222809d01061b34348845a8107040c0408e7b24221f741b34011802239fc02c92231c71004602c8e3913ca39dc0408e7b04ca026c04183f7084a109c7468e871d0a14dc1cf80110cb211443798e8f0e9205d41ef84951ce5020e23380591c72279473b809b010239ec13280530b663b5473c8083033a038c1b58069245e43c400f87f9022e1c1c38190870d86088c32c85311efa3a1a08bce770de23a0c0b7815a81c7020473d80591c723b5473c819d04ee08544f28e770136099402980f902363a3473981170e0e1bc4741816f02ee39d4747806d092641640718659089a088c7438e890a622f2208bc0811cf60994822908703de088c16e85310a6e3a0c743816f07e631a424780de8107016471c8083022e43cc7468f81080e3a1a08bc0411d1a101c39d8e8681073a142098e8c80b3020473d8083012a39dc0b3816502d239cc73a8e8305ba09d431b81170d963e4c00390010d4601642988e488107020c0408e7b0e5e3a1c29b840b002209c474188b10fba2d868058d008e5f09d439748b182d205cc73b81011ce51cbe81e8e8900e2020c7468701810239ec1af8e8f083e340434e9081205a3244741817302de39cc2498c6901bd08ae13a80811cf6014c7f9806d1cea05b40b7822a836306c411b408381060d7c7478451089a3a1c81e8e8886bf020473d817502ee05ac739835f1d0508ae1158e828cb302240408e7b0a6e11440fa8e8f02ea05dc739836785ba3a0a1afce051ced02061b382751b66020404d809705d339dc4f28e3881033a0410582031c7239e438086a5207634d474180811ce6059c73b88b1026639f411c81ac81033a041058d351d06099c71c87010d4a40ec1748e8f0cb2080c73c872f011640b4040835f1d2239dc0b28b6118d20a0c6e3823b1d0e3db473e4d358e5e40b432c817302de1f747398c691d0e020406f8e9120fe31c25b0c16702ca05a431b8e731cea31a4741835302711f760b9816f02ee39cc6348dc71d1d1cbe34e83670e0336cc04b8d01083e3a3232ccb610cb1016602c805f0132105c2058e8b1d0a3e0474346599cf219646d9463782ce059473986371ce919663ee8e39005e0b6404b80590d3a40b42d18e8105e239cc397835f231639d22d1c16902e605bc73b87011ce50ba60bb816b06be39da0bfce8d04ea38e44f28e77020639cc740816d0416084c73a8e7b1cfe01b40298383013649540bf42759d1a0ba408681671ced020613a81691cee020408083678fba38e213ac7dd1c7209d40368e7502ca39dc080835e84eb38e4741827506ce04047408e77040e080c0b58e7f1cf23a3c04b85b7005e115432c8d350d921a2c2058417083a168c7438e851d1614c47c043679c723a0c13a835f1cee05940b58e751d1e1154814802f1cf208041b380971cfd40a60b58e8f08aa09d40288ff3012e36ce6d98e7e81031f740bb8e8f08aa05bc73a8e39012a0204649435f9b660d7a380c7011ce90d7e73f8e391d060e0c133809516c239e41af8239047606b473e4db3840e3a021b3c06d1b6640a2040ce39010209d41348e831cfe05a40b9816f02ee39dc7398c691d1e04041008e79005e016434e902d249e0d9a649cc93249f124c746507fa49e152483f8e86a49f123c01283f5249e3a1a6d9c02f24b1279607287dd84163a02072c0e51cf507de1d083be81cb05a4741816704e205ac0b28e731d1e0b7463480e50d9640046d9925681cb1f74746400f80a20b74007905913ca421c00981f6801f003400780e49ef716e47bd44ab888e12aa92cce81040639e2071c6ef1f26038c06f82dd18d205bc74152579daa39e292ac2670d85402680481f4a4a700bc926507f82ee41fa928c01303dd493e24a8e8ca49b026402e524b9cfe488e1098e8088bf027c2dd845ea37708ec143518b82ca39da0d1c06f03453b561088e80845739cc174822a9b9f0d0c0b14b6184063a02506c13303070e0c0c143ff84a21fba1fcc3f91cd610147ab43f987f20ffc73849fba1c22d82487c57f0522488a47fca0d158e0d4c53148f794b62c641a98abe91eb23d4505836114f523d61ad835713f1238e506835b06ae27ea470c8e111c623dc1b0890e91c3238447a835311fd21f62e3918b10f921766e7821c8b8f171c42e4e539dfa394c0828ed4a31346248dd524993ee28241b08a789d6f0414085810d1d6d) (ReplayFast.packedGroup 6 0x3f9a745c03d21ed28ee02083cc90a728ec42d84b110a528ee25984bd14753a262248f7a9d0f310462485591869311e4a8895b0ab225225e4cc4717913a16037806b1d51078e2c081e3039e344a62ac30318a9191e18986468e731ce47bc4e838bda17dc2a747198e320e1a390c3530e4239ca740cafd1525390e8dc83869c77390c0828ebc8d2f040c71d464d8c9a1a5a0f1c1e30a4d33e667c873295af2b5c2b48b009cff0fbc6c541e39302078c2954e7d839e44520eac1c903aa009a73dc54907de11842d74e7987ee0172311c62309be14b40b48ca6930705ec468495f86b60d5c4af497392e6260a73bc487044139d623a84a69ce70d4c19548fda02a23f24a2c9451f9d39be10582fe91ef0d5c3d448f591ea23da736cbf109b24042733c357236906c62f685e50361394e19583291262403c6ce4e4f8bda06c62f985f9036128f630586051479392e2b48c0c91f70d1c47d404f80de013a680c0971a01378e2fa8de28547146c1514e41883a494a71fc67d2429164631385909c7315242d54e058632489a490c08d1241380e0158e3e9a97189c8f844918922352a0f2c62d03c923ce03588f29bef37dc31f8fa700f1376e31e8dda9bab18ac6ea4df3869a46926f3c3432239378e23d8ed89a53025c45f474380361d0a34ac0ff0d29220631f8d2883cb18140f244af910212ba274c4e920f121762c090309087217410d440d811e06021fdc4250242431a1fcd045210e494442143d587aa0fe4204840107f639a21eac3d51bc610542068e6c9bc73d4c20d8e6687ab0f547aa43c9874e0f226e3c55b16dd36ce1a98cec9afb1b8c1714d798612217e338885e99fb17fc67e475788621d5c2174d35869e2caa68dc675089d33b61508ce899bb05dc1ef4c9981764502649c3e91ff1321619085e698d317fc6bc47fd896e1ff262dc64115611bb68cd86ed1eb925164a291b68307026c0c143d587aa3d6262bc46709ed311e6238c3d0b2a310a623c5890b1e30e25e4cc411892161c6234b7d89ce46c25b9c62506fa0bda5b0c343028e43aa5a1c34323d52c0e00f83ec8a2f145c11b49f5868e41cc0b489f4915312f44544881897212f4258888085cf03641734acd83d23ec2557c343028e429a42fc85f0a591c6638c82e294cb03345574a0585421e3a378cced1f9d060e0c186f093cb12f444248b98ace15945c046638cc616c2458c5f705660ac46898d7c910719cc91a487d86ea3e0a42fc67102d60e523fcc7a507d91f7606880c91bb11f5e1a9836115c91e4e12e9083001d1d9e0af804302b91d363eb91da8e5f02cc7fa4701861e1c02180c57919ba0ca20f0c98103c20c02380c62703fa3f848c980ef0bf205dc253437b93e62812042c0851be60dec2b4856318490dee6f9837b18611bfe26e91b086f7146c6f9837a8de70c6488d46cd9302135a0efc0d103bd1b2e2bf81d51fd91b0e7d790a11302344c8714659a0b63f1c7f346378cf615fc14985d08b8f143c8854305854e0c1406782d28b470d3c0ae459787d23f8a2c8c51507d615322c5c5290ca61e4a2a5c3e91a9d13ae1a581d31db9077e0ef808289ab137c3c883e9099705cc25244ab89d6345a22dc4bd08b50e4e32586530725116e2598bd2889b454445c43e1959a0f8475d810b1c950f8608280ff1c810f7e33e834914c90f561fc84111cdd09ae0358263047a3fda0d1c26b03450e8668d8e52864f04c419384c90866423a1b3c34b055a0324581435f8c023b3a180c58109950ba604d8ff684eb0b942498fca84533b84114909e84930d8415080d9096e330a115c2251dc107be1a88f6a833b14144f3418585360e243cc8f6482ff16040eb8d8c8277171c43e835b06c2217a08bc349072d03961d38e4e81c705bc8e840dd868a0c02042cde7190a2dcc5be408385524662040c2632375016e2058c5a80b32d8406f40118a86152c2fd400f812a043402d400d85ba378c7244003810239ec0088e8b022e016471c89e51cee000c747817502ee05c47398e8318d20b7400680031d1e05d473980591c7227940078e768007016471c800307ee0044745808301f201a4020840f1d09020e0088e8b00b238e44f28e77088e045c0408e7b00a6020c739817302da3a0c73a827100da1a24340813b0309020e0088e8b088e000c1fb811701063a1c0408e7b01ba05bc741827105ba021429883f31792123c744807118ad037602c8e39010239ec06e82652495037673a80111d16111c08b8c928007004474581170006111c74780dd06be38e206ece8d010239ec0088e8b0006111c74781771d0605d473982dd02d639dc0b88c69022e040c006c13b01b9000e0088e8b022e039473b80031d0605cc0b781771ce631a4747800f0ece3a32001c0111d16045c07180031c7200340728e77010239ec02982710d121a0409d817f030904ee1c1924a810b020473d80111d16045c00682710b15003e0818e8c801b00447458117010239ec03680851cea05b40b781711ce63a0c747924f001d000e0728e7700223a2c08b80811cf604ec0368003001a39d40b6816f1ce63a0c0808e03108504ee0088e8b022e038c0408e7b0b2209c4741817302de22c47398e7518d21bfc68040e580223a2c08b80e3010239ec072816502d238e473a8e8300da09c42c841178132027417440e38a62020c74380811cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd74364835120951b2615790950df10d7625e90e51f9e1e8435f879f0da21e5c3ac8799051a18142b587e512fa2a9405f838908de412c7d99017091a0a641a8835d00720bfc06a849d0222133c36450e586ae412a5a2cb9d168a4376184837107bd2d162b58b9d168a2b6c85a8876968b2d1446288a10962412c1a8835710ce365c4554b458ad62e74316830f216a22e45a284b120960d441ab8e13151542d6187819500ce03ac096509f9566330c4595097855e0d0c85a8379212b05b417f4c2b88ee181c30086310f2e2fd47b3863f0b9e30ac87284c29f8f0d446cb430b86163f1a4a6c1fd0c5203bc4a680cb00c60492646cc8d070907560ea8296a0973f3c3d086bf1ed616dc1c25015854e465a7a6c2a701ba3d3405682faa01b07f487a4fc783fa0dc47ddc0eb05e90c160ec83049e9f2d642b58c0c9e9b45648f04ee19a8a2cd2729c3131cae0aa47d181cb03b218043208e278fba301a6a2c5651675301e3979096960b11dc8b34ae3863a3372554c31d144115ee154831317f9091e1238b35122e28544f790950aca2b8c2198fcf1f7612c48bd8b4688671e5c7b387990f023f5c1a18d19099a28fc7118e270bf2087c219915d0af621ec05d8fc31361091e59a89ef1662051c5409147048e0a8a540c3431f8e05dc0ef49ef80e62cf24f6c34521f5213e26c8e748ec319e427d40d783d2161454a40739666035c0398761109e2a1c52289ed095e138471f49eda022301a427cd2b15262914446884f0542191c4d28185017e2d2c5ab82bf17e21c34098922a8ec3035c0398d2b0ec227ba427c351052a29fa3b0ca23148a1814427864712c51b6e0ca81631b3640d232fc7a9099a2c1480340d7942a34ac3eb837f00e6245c543865f16b22b6406b89fb21b21b6c4cd89ed0f5a2a043b049ed9fae1c8c82f909d1dc224540db821f0afe0d3c82546db81ae033436d47618542182c38d87ad23360b942ad865d03d203547a68b5a8db70c6436d40d785423d846038e8d199a2aa43cc84550492035c391876113d9197e54380731a561f5c50a8917166a2b4c33c82a10c16351407c8195155212c427d84cd0cbe33642ad87ad0f5e1c8c3718e5323352aa61508f61180e3a344a28ccd0f321e8422a87230d7e3b844f6898f04c62aa26a2cd451d9b12f443f4d458cf2301c4c189449a0f11542cd817d2299330e25e9014909f3d3c80a884e990308943d84aa98136351253fc67d032e045a039c0731679288633e8d0680e72a1c0398917166a285459888fd1902159451091f309623eec5a384d908ce29fa510c361054218143188fdb19861e643cb80bf0e461c445548e5321b5245e6958b3e862b136471f407380e62cf2123c34d21b246642574073966234ac54388b9144218141b0824723e612f406683190db60dfc18a80730aca3eea36dc4871d99091e45c8a210db60212039d0dd06c20d345b48917110a064c06686f302c605740db80730262427c39386bb044e1ed412385b70cb9068e1b082a10c0a3a347b0900d0f321e5c3d08c070e461c4435f84551dc20b8c4c7809b0345468e0b19003025d4666066819502b90c5666e8e3f062a136425751938f5a2f2a86ec3131c0a342c0e9828f01a201a410e46db8c220d8415085310c6233343cc87970e461c44195832905c6029c36d8d9c9e9f12f44274cdd99ba38fa7a6c5851d5128865108a1895fb16142c848b99a562db445c8b7e9403065486e47d795fa1f5c5004e818b763d3a3ebcafd0fae29c2229cf511e923c6c78184531e992bf6740835315fa288a8c5c31d13e93a5e2718e96a2d7089489d478b8f1636ca77dc16f2411268e4d18837096e265a49bc9371df5400630b9000a283061c09740e3a386038c296511d80d2086288bc189022d44562718e3ea217366c15144e98cda13a287bc2a906322ff2859c4db1a5e15d2695cc6d1a5534be69784c69a572ccc59a90b31662136c6958b3d21c7156c59b50b396622ccc26d866f18ad42c6066815c9c8b189482c4a919c8a2a4284ac56516a535e61b98d78a11f0c4c1a2828f03a6423a510ca1f0aca2882571cae10aca2b8a832d0651429220e2bf8882a11f342c10e907f823a0e6a80fca23203e247a83cc1951aad2dae8b58b6a95ff0d0c57f505989b63b520efc1df205140c626d9094a053388c51f822d1eb13a4e06891a298eb31d47494453873e114a1cac315068a19f40cc8394a02b02fc7ee5011899a38fa805c46f1409400606c829b21653fe633c8cfc9b2f0d0c6cb4ff5996a1a748ea4ff3853618441ad8fe70f5a1ebc8b68fd70dc6097c1724fed86a6471c7ae4fe18b0241227e5c34f0b023fea7e4d1d71dcd3f1e154915c9f5f12dc7e74fa78096445a42fc37510bd3e0e543856915313e062be867316353df61be8f82926712c44994f7b804631543ae8edc96f342c46168b7918853db61fe92409d3f01ac0388e9e8be318ac2548d8b0be217e43094a3d8c1228f2755c06f00d601c4755484b8afe20ba309c6131095113622d844c9ed318fc2fd8f5988fa3d627b2c0e108ee3f227b1c1950b453d6623d80269ea716247a84ed988c210a276ac66f1bfa05a427d4ecf9ec630721fcc2dd0266099c1fc87069d7b09347b74059820a0162685c34b1a153aee81e84c29d533e3c54a4e91892624c2747cb37077a2ea2746cf611ed2) (ReplayFast.packedGroup 6 0xacc26184c5072205b489c429f899a1b2434d4029853e18b40ea8029091612bc33c81a1032a4812364c58503490a7e0ea81f50052122c14f81a50b0a062c0ea86790d92234434d41a583fa18a47f58e8303491b261428bb10ad20de45a5429f89160a7a31cc4b1097a20ea319c2a3176112de148884a895712c4454448b83aa00a41b8c18b155904e6184829513ea35c491e81391dca322209cc03f061207f431491571e9a04e40f342f7932e15a44dd42eb934a15a44ee41ef8b0a07ba15ecaf90ad22b52158cc110ad22d8a142c8c50ad222320f9cae50ad22c62014c1fd0c5207540148309052a27d46b8923d007e04e48fc81e682730ac4065c37105ed00a60ea9091019600a4075cb090ad22b62065c029019603ac18180e681d700a40fe8629202a039e4cd85691399032e01480cb22a207f431481391f9e1e8435f80eb01ce0d441758f6b070a161464e81a58a9e15442f087f881cf04e430280e70d92427a075c0cb22a204e47e787a10d7e1e647eb81fd0a620b6478a8053057a07cc84381a506a203ac7b587a9070a350422a8d3d1d5d0696065915102723f3c3cb875903fa18a491682f51c263ccc1e880d5050a0d5c6fa8aa48273122c608402983aa42445758139019600a418184ab136206941a8862903fa45444ea8f6b0f52161426689c11fc6153c2fa8eba834b07f431485310d9214148a889d50c0a3f3c3cc87a10f021afc482883d137225ec237835711ee25144c7878f1e363dac22a817d04ca06942c644ab83fa18a4142837701cd122e8a888bb06f22f52073c6c90509032e0d0837101960c2c31690d90342122c2b4899b01ce2b62245c0cb06162c2424589cc86170c3c0fe86290615122e31690d9053f0684073c30f1bd607f478a8ded0c52039c07c82d906a203ac0318dd9106a477c3d28173055e06c40b78ee71e3a18e477a4285a2a20a1444f8bd50c0a1e42142c60906f2122c432402983aa00a40fac37d0c6500a68fc81d50272032c014898922a207f429885b305b23c5414f823905223cac13281f51f320a1214fd151053e06f44834029a3f2032c8a8915703fa18a425b802906a21cfc255923c8e7f09dc1c2873513aa20f44dc875f1f5d12de065915122ae07f4314802906a203ac255c065233e4262170c707050d03ae0fe923d043209dc0db8c8c805307f478a915707ee18a429882d91e660bdc17a8e49233e32d4014806502ce1a7473191811df9032e8ab81fd061e019c0d0862902d203ac17d81250196467a14fcb0f20c21bc453c41a1861e07f47dd41398a6207542d983f70ada1dd465a8777203607f416c91f905c2273405f9055179a18248e78beb202e3f6c55981a1053e051c0f981391de10b86459853103aa16cc1fb856d0d421a9c3ba8cb520aa07f41878067247a086413b81b716122734033830f22ae0fdc0fe86290a620b6464683511c921cfc72c8783233d075631682e103aa12ac04284b70c5615942ad8d051246231c61f84bd0c0a1e444e3921f054e0c0c1a68c550f463dec6f6875d1baa1fcc5fd44b785c212ac2ad8565182912ae31681d505c215a425587010aca3e7445c88890c0a18b425e879123f223f2255c2e10aca15a45af81d5201a17d41f484ab2129075631681d51f41122e23784b11b4e122c3cc430b854e21220eac30b21ba0752185c1d505c215942b4830b168e42d445284bd0aca22948fc89bd096e1e4605f835c896f34cc4e5435d8c62405c7ed87990a3e17646db430b86ba0c2c17091f90aca26ca185c2e109620c2a245cfd7053a427428e878e861707f42b2830b10f20de623780bf0c12369c3cc828d06f10c2e3148da70f421afc3cc828d1fae1e5c304856508de0c2c1bc80bb017e21ac45786c91272355a1bcc48b202d0d760ea90b505c215a46a2430ba13a14748d341d585c2156c2b28c1505c215942b48b5f06ba07548fc82e10aca2744170856506f23f3c3cc828d17a222dc23780bf0616122e28f848c86bb07541ae437997a212dc45b435d85c215948fc81fd0c52307c84b89d117a22ad445b860919850c2e5e8848b1835075618581d485c30d745ce862d06f202144428c250c56248c6198d05118212f4303862b0f222764153834d18aa0c0c0648c2b05c10de687a888516d20d745ce91f913b212e44a688c1017e0de461986050f23330c5fa917b15750de63c88d3306f23f7455d494d861e06544a64885973a4374442492389be3b52442c8850abe2e741ae862d124622f45888bf30abe18ac82c917b185237e425e90e4910b18b45ce835d0ad6248c87a88b9110a18148fc899d19862d3c8bd8a8aa1eb0d745ce8f9da12a0fa43c884df1f3a129417991dea12b16b42cb506b89b241aa491c0ef0e020214187806712453ece26e84fa9c8b27744628cc3157d313615782ff02da3532159c62908da17d42fc91df05fe0f4406a849e83ab455c0fe8629061e019c91e821903aa039e15980e697af4274626898e86bb2e745eb835d1c8a2fd21aec35d0abe2e745eb8e4517e52f5e1ae862d010a2e745d6855f17ae30a486e855f17e6157c5889095117a12dc8728fb2a12b157c5888d1f032a0c3c03389d7025e02ec25891cf1f67412c7e38df886bb2eb45ce835d168b062c33784e309f52aae6618aaa8f3f19bc74b435d973a2d1486e8aed097a47e40fe86291762)) (q (ReplayFast.packedGroup 6 0x7942118d79226d0c16022804902c507962878d4f074e42ea096c06324260794096812b82562e8a177c21d05de085a0f2cf7d00c504b60969047005104b6031812d034b19bc3af412d834a04b40f280631efe380444241e580c600a42be8aa1025a06947bf83051a2d06960318625124604b40d280631efa192c0f2830589ca2e3a0f2c6250b5614ba0d2c0290a4e14ac2888867025a17d43c8412d805217fc031863d0a1e463c848862503fa05fc6a5886510ce194c87c83c71af20a5c0d240f181e2157c86640f19342158c4ef40ef82624412031c0290942018c078855f06da278c07784bd025a263482590e506a225fc6cb89c4825b03c42af806306da43744e740f18052128407840ef86da00a403180ef0abe04b42508840825b00a4096806306da03bc2af89ae81e3018c07889b2825b0c0c0ed8305150a162c063898080c717c4096855f00c60db407c86c903ca330c31887971ece2ecc5dc8a9b17263f1c5e545f1825a157c1b68bb9025a157c1b680f10b4e018c2f884b1112a2ecc18785891e8517c62af8b84825b0db4077806301e2272c5da8bc3097a02fc8618fcf19860a643cc87970f023d9c5dd879b153903be1b6806301de03c42d389cb0be22fa446a8c3f096211bc187856316fe019c6d38f430f2e14cc3ac8195093e035409645f181e217c4418c4b117111bc632986c28be317c407885a711322eec18789748be303c45da45d98cfa3dca1b6c0f110de00a2031c02906da018c3bb89a909430c0c15381db0f450a7e0ed8edc80c7018c25e80630942157c1b6802901e221bc5dc80bf0c0a3f3c86190170f3217640db828d091a0eec26b8511053e2e4a031c02901e221bc250855f00c62252250c06301e2128425e8898894303c4014886f00c60db42f886070de2075c0db908d11aa1284418873f115e45ec435479b86863142378c36d0052018c078886f0be2226425e86f08eef1fcc81e906a8de3181c3188799051a02fc7ed85d9091a0eec26b85110c270a7c5cb45f1987e231c5fd80bf0c0a12f47ee917b1585128686e887886db03c4014886f01de04ae2af8b9e81df03c45d1406381de0c3c315802900c607740e6836d00ce04ac096872f02d6129a1b6c02900c607340ee81db036e03bc078886f0c5617fc451884f0eee17c47bf85270c8a184c157836d16a6158c4ef8c3f158612e4378436d8abe15ac5a84063894203bc187802901e221bc31585ff10e21914451877709ae43a41b68063113e1e6a442c88d110a2d4a451c02901e221bc446888516bd227e8cf83a70be122362af856b16b522162b18c1490e303bc014852901e21ddc437c5ad2181219e0ee81cd004d21966c690a103ba009a41ec4cd120515562aa8528816702cc8ec436d832a0db23c1c5811cf903c6014857d107a1e0c4178461116203c4430c67923a503c62be86c30c5243cc0fe820d01e1212e1a68ab081e303c417d484782ce211a424c067061e087241ec0290f0615f441dc6c3004620de8838b8e906b12c45c147f99ed22e3a3d2c4b1154626e47e28bce8f3b12c457b47918c5621ba3c1c0290c5a053a1c5c67b06a20e2c8578f6a8eef144473f475f8c4a0df4271852c8ebb0a442bf834f1fc91cfe7e787a10d7e1e6439183570de247144c745a58c82442a0eac4b1228500a601481d506e21692364c4bd0962228a014c6c90052158c59a402980521b245d447019622158c56d46c98ad200a487145a5973a00a42cbc55b173d139e2b48c0889c331f44e144b580960f32250c067061e0db40b4816b0f39122e2b18b3287232db42b18c2886ef06241a4814106771d9c03e8926861711d45be42f59ffa441c0a0912c85db476437a843083e746442c28f6b06a206448ee41398ca6433a075ce9302c5032e33c8b49070d00a631481d503fa00a46a580eb06120a5410a923d007e467c06540eb827247e407580e7005207f46a5843b0fe604e48fc80eb03e6266212dc4bd097220da075c0290272096c0fe8d4b08761fcc07582b389722cc212dc0eb027200a438090e081d7075401480eb01eb45f433685a504b62e3a075c0f501d600a409c81fd1a962b5c14fc43b0fe5068643b856910e103ae09c80ea81eb0684159829f005207f43028d4b05da03d421d87f306ee1e4455540f583fa03d2176c0290e0207f46a5843b0fe6224207ace8301e90a7e01481fd1a960a7a159c1a1005204e40fe8d4b0b0a0a7c7b5835106ae3e0c15780f4856321842b48866853f10ec3f98b9a834300a431481fd03423a0c2a8829f0562133425091be856300a40fe8a950bea49120d0c02903fa161414f8f6b06a2068407ac0f52221068601485850d3613347b583510bf206841768d20853f04e415841a5809a439a0d0c1fd01ea0bd209cc1d5005207f41f485971c1a169409c84e109ce36ea09cd00d0bea0fa468b402983aa18b409c848b005206848fc82f703ea069425a89a283eb45a44c541a583aa07d4014848b23f20bdc6d387970eb20bac0fe81a50c0a0bdc31485851ed60d441ab82b303de19041578c4d222205b47dc833b0ca23f520f7c9770ad225f20d0c02909160c2c17b84b1091606940ea81f50052122c18582eb03de06820f9c569138500a624581d5027200a46b581d50272122c01481f503e607f414f86c91f9e1e5c3ac82bd0c0a18a47b5835115ae) (ReplayFast.packedGroup 6 0x115480382e92305063630081d321ee0c644878e4f059d02860c680a105d60a140c8802901ce296a0c8c0290ad2288c073c60b053633da050c18d01421bbc2b48ecc814318140c683df00520a4c0508ee10ad60f3a050c35d052215fc2d981910142262c74685850b9219e407340a19f9e1e8435f87970e223d9c3cc8fd70472123c5768d19228a02820c8c57f0c4e46444fa858507161a6c8ee84cd02ce064473a8bea86bb00a4148857f0c0a0d3c313862d12da215405f9017148206dc23a82611a82087410b8323071646448ee854902ce05ac2564293831a0a4c1ef433d83124772149c0290ad23f3c14987971ece18b477082910afe01cc2b2823903e60c8c19e8e8d1a32161426685c9206e19e47958f3d04d201c4245433d834207d405f846483e73f3c3cc8781052215fc2b4919113ea19ec2c2838b067a087c0f9913b16b906361ef80290c5a0634175835d184212e445c80730c8213821aecbb1005215a45bd8a230a0a182c1ae852f8906279a0c6c18d0a5e12e459a452f8ad214ae1858b3089c345546cd42938ad2091e0148a14831b03e41ef8239091e00a43168293031a0c747e787990f2e1e847eb8f670e221afc27082470ad614ac58a44e185260f7c18e8fcf0f421afc3cb87111ece1e647eb80f90472123c2d984e10a573464050ce8d08aa401c8c1809b04d20a1c383904501421f543e98ff681433f0c05091bc89c30f7c149818d15d90c760148a2a831b0d3c18e828f031a28847a7429387be0d3c11c8531005215942b48ee10afe0a440c68fcf0f321e5c3d087811ece1afc50a82931d1a34642c284550b9219e48039183013609a414387030d821684482848b9f9e1e5c7b38d191d1a11543d086bf200e460c04d87f71fed0a4e2b4862d00523f3c3cc80730c0a07d456f829b0a0a1e3c2368ad718fa25a4266869b15fa10ea0c6c57f13ea0a4c33d838b031a0e5a1efc02907be122c2958285097a162c270894b185e296c55f82250a5e0c4c1198f1c8b1712f4293452b891614ac25c8ecc8a57122c1ef848f0a4e1e4472980290a56162c74685850b22418421d87f3172114ae2958a4a8f2314c43cd8fef056300a447a87d90f220ac40d18aec856329ec15887e50fc63a348038d070f511f6650588550fb61f6452a89f911ee25146838f6a8f3700a431680730ad62de452b894715763d847df822a8a5f48e458c448b805218b41ef848b00e612e4014862d07be122c039856b0ad20c64297837f0f361fe666e8c0c8f370dfc0c68a468a5f00a431680730ad214bc47a83191e651e4658981a315711cfe58481a3156514be014862d00e615ac2b489ed072a3032245c3190c02190415483991cae072c0ec80c71bb2301a1efc3df05d6122c31784b916da2dec8b0891e89c330448bd8bf889170bac5d880290ad2407a1efc3df09c2122c29786ef89722792245c4e107be149c4d680290a4e3f3c3cb871106a21ea42668f6b0b0a189c24590db053607a4666854f01aa3e3a2f8c8df045607ba270c3df005218b4270852f097201cc5ac917b056514be014862d0ad214bc37744e181f20f7c29880290c5a149c270873f0a5f0dbc03944e186a200a41bf852f0f521334270452f8be214ba39fc36f148a23c42724527805218b42b4879a87bf0f7c3c8852713ca00a431680731dc21bbc14a875e8a4f1e4477083df0a621fe44ce873f0a4d1fe6014862d0f370a8c039479187be123c29880290ad212e47e787910f2e3d9c293883f136225b43ea87d313163a348038d071a31149e0148605091e122c14d8fdb0a4e162c2f8900706b603ec66645278c0a0a6c7ed8fcf0f2e1c443cc8fd7005223d47b580bf0a4d1e4601485690ad6181439f83cf93b2295c1e788c08ebf29fc830473f8cf60a5488b448b9f9e1e647eb860510aa02fc80c9017148245ec47643df87be12e4770848b166a1bbe01486050dde265439f8307053606f482f8659227a1c743868585099a03543888acd1d511cfe302890122c22b7a377c963143a458447243df81f214c4014862d07be3b84039848b054626742f88a1887bf03e42478531005215a42508fcf0f2e1e847b386bf07be14bc2f889b10faa1f4c4c590071fce34648c185990b36026c8a645f19f9e1e5c3888f670f323f5c247829b0fd20afc2c58fe7237a3ec4050900f1a91162e830917b160114be830852ba2f629021efc31d07be4182250c56901f214c40148fcf0f321e5c7eb87230e22139424588f51ed6144429384a103dd149e3f490db053640646a48ccd0dde3e4c050451193f2282c4b6873f11dd122e18e848a89cb15ac2b480290c5a2de452b894704562aea250c1a31315122e14a91e288cb0a6c86143cf853633ca1bec07d02c50be65618563151d018e2b1855f123500a603181a5005104b61a78c68805300a4096812a839b37bc444402980c60df40318029039a19b4312852d05f204b42458b9e85f322c40ba82f886db05ac06d41cd825a0734095426da006058a0e6c06306fa00a40e6857d0d8647042888836839b018c33686250a5a05d40318029238209b42fb866d0c4a0bfc10381cc84db19b4312852d02ea09b20e6c465079d04b603181a500c600a409681cd03ba143c31285ff06da2c9c3fc436d80c64244599856b174504b603180290c4a07f46a7817f212204b46c690f90ca6))) (q (q (ReplayFast.packedGroup 6 0xbde3f481b7005218b403991c10a020bae4f384831b250af625c85630142139c4e785630ad6028460a80290142158c5268d930fd206dc8e085010a5d0ace91283328493136c124425b9a662722077cfdd0c6202ec3cc815d0e4603ba124c16f1bf907be0ed86f283472424589822b14f5033e14a860b0c621e5c3888a7f06a2436c0f487e9214a06dc05d82172006196a050c0a102fe02840d181db019e07bc0d180a1005243e4599825b04922b4c4888b39142a08b4543425ba1d20d341548247827e429a0f7c1a3019e07cc59940cf834602840ed81ef0142033c0d1856b097200a487c8d8d0ca643a45dd892d14622bcc5cb822d153a051c15490a683df068c0f781f3862633720f7c1a30142076c0d180cf014243e46c6864b08c60c4c1a282cf05ae03448d68e0d1b22082483f41a3819e00a431681f3034607bc31784b1048e26c44e9825b11b226144b189a1132e0654653827f134a0ac61ad91831ab62f2a123c1ef0c5e033c0f981a30052121c59d8247142a0a6c15f870d1ece2b4c1598b3905622cfa159c621124641645a042b186b62f2a124c4b11b1a192c1598e6d165d091e3168a171f822c3448a906104fe48c454841ef8346265405081f30346091c30587e9214a18c40db80bb0f321e8487c8d8d0e461afc32991191662244456981471fda2a1a0d1c1f3049212e42b580cf014200a40d181ef1a6618c43cc87a10e461afc51887e9214a06dc05d90f91b1a194c88c8b9715e624b40a38fed153907be8308c1b1616293c4a0822d1569068e29880291392068c0fa90a5017e22640ca81ee83eb00a451841a39616418460f8a4f03462ad20f9c1f503e644545994249819e15ac4d941f58ad607cc33880cf03ea2e5c26d8c5683eb033c5d141f383e612c425c8b3305660c5459741f383ea265406781f5005207cc5998b3116722cfc50a81970b12181414d8f6b1fb60d8405d8d57150d07d6067856b005207ce5d18197136607be4e486310f3228c45e18b97125a2eec39190a5045602ec6ab8a9c83431c343888fb0833305bc7d641859eb24612067c0a10c5a42440a740a1814234ac2b4856b175a4244050c0a1005218b40678ee116f215a42b584b918662f6c52b881d1036066411c8185162a06461ad8e8d03221ea20c2ca57068e0a3c606867d211e27640c28aa91181066601480cf1dc215a42b58c3314ae12e42988199162a0d6c3d481a3099a2aec5fa8e23147e06b46f141998052033c77085690ad6295c0508bdb097228f40cc88c1030a276418987f8833300a4770856b0ad230cc52b819913b218c4852879901761c8c5fa81931aae13920cccee10ad615a41a28c0d072a06640b790b0819f028406784b901e906361ad87b081eb12c459740cf831a2ec405080cf031a03d418e857f047216cc0148a3d052218c43cb8f6715da3a3468c85850b9219e46058817102a064207ac1a10cf6462c84780f4834327d42bf838b067906362b48b3f005202840678569031a18b40398641034218045408d9b169906860148569142a18b4039857f147a18c40d08e8d086616145a68679246906862b482bd03ea2b7c0cec46f03390636014862d0ad201cc06780a1031a00a4316856900e607cc5a58b7b0af611bc28289e7134906362b4802903e6288a067c527166a149c298818d019e0c740d08bb120c219e4576835b0cbd0686014831d11ea0a1415881a10f5213340d1895502f61d8455941a18342092453d40cf819e449429380cf031a00a418c81ee85271804891834d019a1bcc2f986da831b3fbc067c029014218b4067818d06460a4c1e28f368527105c1fe8e631e722c0c03441ef86fe23d4799418d8a4e02840c68029147a28ac8308195135a429405d8d571721063629380cf005206340f78285963230bc4a58abf045b089491c41ef8052028451e80cf06fe18c43cb87110f321c8c293818d11ea12847b587a908de161426681ef0be226c20f7d0db13ce07a4280854f1d8a17ac2618b90831b144452d40cf8a4e028452280cf052a0dbc3af40cfa486033a07ac02917be0bac142818514b5033e0148a3d1c8a18c43cc8fd720320bdc4b681ef049220fa050c0a11a5615ac2b48627019e248c60640cf81ea02861ef834f0142033c30080290c5a063425c8ee100e62d642bf8c5a831b1804014862d0ad23b84039857f0c82063455889fa831b15a40c68ee0819f028430083df069e189c067829303a608b45b6856b186615fc232422d83a618041a780290c5a15942b48b7f00e615fc148890f0c820aa40418261045a010c713429381420f7c01483cf09163b8450c835d0afe0a4a245c3cf01420f7c11c80290c5a15ac2458b7914ae207440d81d31ec21e5c7b38711095a15ec58a8e8d1a3206462cd8190895b00a452b86050a622aec15083611ed60b8c2c281e91d063e8c0d18b148917033c050860107be0d3c313857f03a61196148890f04c2350410b81fb20423fc4154808300861cbc0088a48879f033c050860107be0d3c31380290c5a15a477080730afe190415481d30522243c0418261045a010c6a0872f180e085c2a18a4886bb00a43168e5300e50a4e56d8fcf0f421afc7468585230609dc5ac86790b91033e1ef834f01420a4c0e9831905ae0b3c06791a105d316b42c8429387be0d3c0c680a083233d843d086bf1d1a) (ReplayFast.packedGroup 6 0x1c2a0cccf6f1eb609620c2c063019610cc1a7857f030a189c1f48315061643f42df843d033201e416181751ec90b0e8269062830b0b0c0658063086612dc148834f0afe00a4316844d00ce122c2508149079e07240c24149869e0522161c2c306161282161c4650052032c8488a3d0c5a018c2bf8291069e0f3c0db84b709420e440a0816b02ba02ec31887991fae0b0c4d5413b82763cca232c46502ee032c21990290943018c06584b7171d119609f864100c6032c219834f0afe1be486585e50bda17dc1f3854d0b7e3dd2219c34f00f61b2a1efcf5b1d790f3e8118f6e829305244b484c70bf21aba1cad023042d08b61a0802300362f8a0d1c6870ad9045e47188fe8197045c03180cb0cda118427189568197068c06540e9818a061c0748f208197045c0658063094211847168285072a08b42748b910ab61b24151422d80520f3c0ea8a99060e28ac576822d17550f3e014855b0d92033a1cac4e315910a1623087a681eb181c07a4117822e15f40658063050a1184430434783b637ca142c117034715f441d8062822f032c03181a3022e0d1c71683de822f032c0d18063072a045c31983cf00520a142ad895318762c841168ac6822f19e4230819715920a5408b86630b950e565d381a380c60dc425680290196435c83088b508ca10cc1ca8fcf1ed61e643cb87230e22132c0d1873f0a6a16548cd8ab88997032c2cb4465819612b445a90611fde11921cac02907291196265846506c212e2265c029145112e65cf855b156512b60318e2d0943032c5cf855b1739122e81e90c50859119601490d71f9e3dac3cb8a29173e26ac3889042886700a447a855b11c50f7e1ef855b097a23121efc4bd11950f3e0148a5b0ab6298a1caca4d0ab6292a1a3cc190ab63042142c28514b50bde14a88428197424403183710196018c84d83c10afa2e3c88386c28197018c1b880cb00c618b417b8347089a019c18c80cd22810bde03180cb20c20e545d38b8f05ee189c1f4847514910bde3ce82f712650e5631682bc85ef12c482a91490f49032e06582f685d70be40ec81cb05d50bde014906107162e9c5c78fcf0f321c8c17b87a9099a0e460a08d2f23610bde5d382f711c10e2e1bb8b8e86df18b41a3836f08990d1e31383e921fa0d1c1c5847714910e2e0ec82eb079a0844216436f863229921a3c34d06660b54068872f14910cce2fc8a48862b0fa43138c930a9a05d46c542f9869a1e8c16b80d123410bde4fb80ef14110bae1a68e9323420b4215eca45052a19ec22683e9069206241cb819982ee132a0c8c67b210a41ca078c3490cf60e2c0c4839681c70aa419f83990332038a077ca7304562bc2071c2a9067e0e647d58332819719e456080628143118406540738c4e152a031c0a100c601cc59b855f167501ce05080630ad6158c5da406380c60284014862d0322038c1a682bd06ba34ac03980ef01e20a4c32382eb0ab60e44380859513ca3a32175c62d069a0d745b28887097a0a8a15ec0e30142018c0c880290c5a41840e6807281c7018c07181cd8afa076c6f991c10bee40ca0c8c029069615fc48781d305223d6c1308217042a0c646a040f58c12182c51b40cf9766033c51640f1805228642ad8a1a81df02846e38b66819f24a4577822d1535018e050806301de03c477083470bfe16040eb834f019e09dc14780f50abe2ddc5708b5f065a2dfc7c590b681eb02847708581069e0d1c30585ff16e22dbc56e8b5b05620cb45ba40cf869e160406740f181de018c07a834f0afe0284316867906ba03c207ac34f0c5a0d740508b5b0ab62d62078cd2b05221c7a077c0630472028401485690ad6158c40180ef184a297c61b881f0bfe16047d484b90bde30541a785d9065a2c740c88c3e81df018c316834f06ba038e2b1856901422ea2067c26100f6144a031c06320c2033c07180f522f62cc2071c0cf00c60284071921b01e2267c2ad8a511339038e0678063014203bc1a39061039a157c0718b76839b0d1c3168d93017602fc5a88d57032a0732077c0cf00c61904050802920c20d0c151867919fa2d9c50c8b6501c7141c17540cf8972158c2b480630142033c4eb921b14a203c2067c5630ad6018c0508029019e297c305829b20c23f6c5fd80bb017e355c0ca88c6819f158c2b480630c82028401480cf0cf20d0c67e8a530c160a6c7ed80bb017e2fcc83c88bc819f4184031c2bd019e038c4ca80a10c5a03bc1a382f9097a073457182f70abe018c5bb831515c10bde5b78919062a2b72077c0290c5a01cc33c814f0c463a5c25740e3819e00a43168073057a028407189b101e2267c46c896312ee0894283822d0afa0a844c28acb0b0a0c046708aa106c204c44d285751331038e06782bd05ee02841a3860b05f203bc07190a50906157c4f3850716ed03be05083470c16065c1a4836f0abe018c0778b7686df2dbc077891885ef033c01482f714290be617c855f15190d1e0148a1b0abe287a071cb6f12322a341168adc819f12e40678563014226ba067c5630ad60af405083470c16033c17c894f186e08b458e8197069203ba067c3470c5a033c1b7814f1b261fa405d81b721e247042f4818b09c61fbc071436f8ac615a4050894318462adc116870086bb372c0a743478ac602840148a2c862b08947ae87251f6e39da15ec2bd1665)) (q (ReplayFast.packedGroup 6 0x159418e401980e604642b28b9d003204bc039860b0232159402b8063096204fc063806715c6033c5ec89bb15f22f1c158822d17bd033e033819507d2189c0c280e0803304bc03981190aca033c30589cd102a205c60587e91b2618c401b8483017a1e644f387230a1a142c00c863b0db21b940e1823920c22acc09a9104819f01cc08c80e70aca2eac5718565019d039e09781190aca01cc449811900e6159407389ac825f04bc03981190aca2e72097c063025e07d403981190aca04fe0ea830b097a22aa097c11900e615945d5856503e6033e5768b9101d2033c5d840e9828242ca067c5891d19031e1af807380c6033c063862d171e03a40978073106904be185844c81d304bc03180cf018e26ac0bf906103ba182c3188d930fd21e6405d81b70e46363432990eb02622e844929105152d01ce03983e903f603a48a9412f80c6033c0bf850f018e076c18a911f1b1a0f0432982d520c23a4c0fd8233036904ae18a81db1b1a194c16a864503ba143c2ff807303f6301a067c0570256031e03180cf02fe031c0ca801b80360314361864b01df13ec0b88d1c818f031c03180cf00ae0bd40ee817f0c16046407383071122223c44b822d096222746c986310b1202ec3cc8e8d0d362d84391901101dd031e03180c7019e015c17a81dd02fe182c4d886390c621e643cb87230eb226a446d8839134e0364237849d099a051436180d30ca62d84875897902620a8419740cf80c6031c30581190abe015c0678ae300ce26bc09f8179025e2ba45cd82b1172904fe08c855f018e018c4d7801b0176364c2588b84819f031c08c855f135e039c44a40c780c6076c18a834d05aa032481986cd1a260eec1a3864b017604fc7f480c70bfe046431680cf03f601cc0cc819d10ea20ac13f84ab1ac613340e7c18b09f5067630586310f320a341dd860b02321234183846d08de376c5738b8722e62e32067c1190abe033c25e8894819f04642af8029033a033c8bd8b92833b182c3188799051a157c246846f170904fe0e783671a260782074c0e91a25046619e802900ae046451840e199f61ecc09f90d101c237640b68a42825f122c3f94119833a0464031805700ce122c3f98b968233015c014825b02320b0c4d98831053618c485287e90f32120c3c7851d175904660ce806300ae0b0c4d9801b017620c46c9401b80ce0654790812f02da046432986c300363b0a161c063033a07d60668195069a05740b68d10818f076c18a831905a60b3c06386f083bf30cc2ad8c3e833b0cf40ce805706162e5a0cec2c300ae00a415b81df03ea216446688c1114a067442241f583be015c16181f5056e00a44b88a5706f228e20fac1df00ae0cda0efc05705860adc014825b03e607d40ef889883eb015c0fa41df80ae18b47b087970e221d645d68b9717122bcc23780d91b6612747cf84cd03be0a8a1afc0570c5a3e82161c05705862e8a19ec05717450bd688081850b590b0e16182f4866f039c4d942c380c60c5481981db069a0b5406486cd07820eec05d82c300ae184a161c02900ae096c15b86310f320a3416143158bee0aac1568d13223d0bd602b8029136628c402b80e711310b0e246846f171107760ee85c685630a6c2c482b11fce196413b87af036e085c3718acc857b11d426c9062856f12c425e88a4845b188482c41998c42138c76a418589aa05e62d5872a829312c45ed413f8bd617d486840f5918a21541ad887681e33b8c0828e608197147c3a34057819603c402b857f052217442e5866d0b6103c6031846100ae03c4065857f00520a440e98e050866243c1a38f5b116a085410b8313084a109c07a813f0c7a19b41af413f80523d6c03183f70b620dfc22988f50ab6045a02bc0290196015c31b9091027e0dfc0788fb50c020d3c2bf8063052212dc0e98e050866243c2e582612042393c11b82d5004205440aa836f029205861f48a7c8293161407b8179099a1a6c5d3413f819615fc0788601239203d202bc0f101960d3c031813f0afe0a440e9890f072a4084212855100ae16fc1af413f80c6118406580f101eb2a045c740f181960d3c03180290c5a03c4148857f02fe075c7af885d03323d6c31b8427042d03c6065829101e215fc31b843300c612dc1a780290c5a03d41e781c9171e05047ac84c9236240f421d83a902d6008c2158067225d03d606580f100c612dc5c780cb027e10cc1a78063205205240b5903d08760ea42d1842b00ce0bd2078c0cb01ea464407885b106ea0cf2078c0f500c6032c2bf84b721220a444fa862d057a03c45d340f5819610cc03184b705220d3c2bf80290c5a06140cc81b7039203d445a8067091605845cf8b8f1452416c2ad8f590e1a2c2482a84c31ece215c15b8c1082c3273c2ad89cc81eb032c316802900c615fc1a78291030a06640db84b701ea26ac014859702c21ae43d086310c16181c5294161a13a416c4fc40f581ea0614065862d0052018c2bf834f052206640e48433027e0584161817302d221ec0af872f07be47a481340f5819618b401480630afe0d3c1488185033206dc25b80f50c621e647eb84a1062a08b484e84b8862b18b4014857f069e0a440cc843320520b0e0bb8160845b00a407a89b1045a156c4d7422d93ae25b44dd897d0a0e402a0b0c13f069e00a4316822d066e0f7c0b0815f030e) (q (ReplayFast.packedGroup 6 0xdf209dc01f055a06c407b82ab0bee006c0f78005059204bc1d383e7223e27bc257911d01da31c40c5813b051a0e8211ac019173104ee1bf918d02760dfc799918911ea0be42b287fd142107be33a830a838f0dfc00c918914ce29ac7a98a6e83630ba417540e78fe6136417583af0945008e0668a008037006c1548bfd20c1006e175801b06f200141bf802306263f4c30d8f35174e2e7c2ca8ba080f32bd4519892f1b5e2ef2011c0050689006e002837f004601e400d81d306f606c200dc02500360e9c1d9911f000a0de41bf82350772008c0e04079800a2e9c514835b15d5008e00c85df1749006e189801b07162ff200dc07906f2006c07383130046009468983ab077600141bf8235227e17b43d181b70772071c3b58f670d562e9c5cf8ba1060e2e3a0e3c52118f2140c60940e780360eb400c83791f222e9200dc01b038e1e8c0028bfd06f2039c0ed8025046a0dfc1dc81c1974606262ac8b9e81cf14541b3854c80f300141bf801b00f200641bc80e7075a0624161879503de46245e481c085870f140734189800a18047c8923323ea19fc5fe913081cf006c1bc8005038e1e8c0ed82c308c60dfc07381891665039e07387d6858714547c8832e838f17e418b41c193f63d4200dc01b0585001e0e08007038d0ee61dc8c0c85870ea423182c3166506260c48f45081e3d2a1c5c5ed227d0dee16785ed08b10cbe23183c5065d0de618987170bbe16ba1a2d249174d0be617c8aa6865f10a416189ee862700645d2430d8c2219746be87ae85f30dec1b089f314e90b0e8518f6d1eae100c7aa428d84123a0a136cf030a3e3d2212bcabd18622c5c61a910d184d086600c8bc918822c7c7f38a6083e73d240efc3bd175d06ce3a180f68363006408bc5a7022d033e0678e8681e303c47994193919e21b44698833188a235a0c8c55911a5062620183fd1e8d03b6076825682df29ac06c8be6827b3d2420b8e64824b119c19889ee822f2f2479a40ed8ad615a446040e7822e157447a40e182da05cc19a40dd986a162461640cf83be157c2b28c28800b03840f9800480e701f42e04005800a074c1c540059fde0014189834505ae34241cc8073042a408c32581b080e700140398313068a062406d816f2006057a002c313068a34242f6885f000a0c4c68480730c020d1416b85f30bda17dc1558e8b01ba06cc067844d00320a6200dc3a9003503761f3837880e70c4c91f80050626478417c80730431033e1898345000a0b5c68480d1051901ce1f38469085d00161898005068a01cc0c980cd1c0a09b2039c2eb003e01a4002c31319ba033c68f8073061a0012039c0cf06260a9c039862b0c02039c06e82eb148e11dc2e7814b09922e3a073c0cf215a033c03991e101ce0c3404240cf862633740398313019e17cc8908ca50009033e18980cf027a0d140398f77062601cc07681db043103b631382c2819f0c4c1a280cf03220c4c039832f032603340768124865f0c4c0398ca5025327ec09440cf852a033c1a2831305a2034406480730c020bac5828ca50109033e067832e8773292c5598c0b127e340c60840cf85920aa42f6831300e60d140ec81b3019e064c3c28162865f0a5418987a30bda0d14039911b073206cc067c5ed0bf227bc4fd8a4908d6033c19742199a12086415581fe819f033c8d6400593f60012198c32f083e104c20c8e68863b242c6d08da48253118c1e28128862b3e14582802682530cbc1984073862a0c4c039834505ae083c18e839b01b6470c0b981291a810c760c98c88862b01cc06680d100d101ce18a80731fde0d141898cdd019e0c741ca407380e612bc7f7831319ba118c197839580322cf2197c32f081e105c73843918b5a154219bc3371cb1095e4698567118506c61c9839b02aa06c412b4379841238321b7c56b1c950d9e2f583b886bf3c540828eda868f3b84445433d867a14d429b8f3a867b3c3c2998f18866f3c3c2028f1286633b8459e432f9eae1074735431d878e118c1d38d90862f17dc1dc4315862e16a214ccbc905310c2e30d831b089d0c1e827883d21150bee23089fc85eb0d847bc42d390f6379a161c3eb14910ac612f91bc8533169c7a1428d8bda0ccc1f291a084eb160429485f7206637ca135c601109502e61b381e2816b03dc05a80b883bb02340ee425b8cee23ea124c023220d08ce0368e9e83630cc40d8422d8c1e09d2054c0a90c310246048826a83eb09a474441e18c2e354a0eec0350f190676205868e8333026c50641858d92397a09ec13d05f105e633c90aa827f09242ba412f8b5a48ca095c737096904660c5815c81e707ec2d68a9481cf0a9c314830303fa0bec30080f318be4562070c3450632033486f40cf83b2012c16b40c789fe1132039c0cd21d9018e13f898e80af19bc311401b88d210a200cc0290232157c00c8a2d00c6031c02b8073032a05fc00d40578232157c00c8029145a0384014806300e6031c06781190032015c28782f5144e28bc4b28851144a08b405f8609146a430c8e785550b120a644f8865322be3daa070c0c700c600640398057005218b417a8852819f00a400c81190abe28b40148063003201cc06380cf0a1e076c18a812b223e36341dd865305aa02ec0cc8a3d0c621e64146848d08de2892067c62d0256214a063c029003228a2039c0190232) (ReplayFast.packedGroup 6 0x3ac05c80f700324624070892f015609fc6af8f7881db0014008831b01a2001c0ed80ed04ea03da076c00501a2001c0ed8011063603ac13a8019231203840558f790f6a1afc1c2827f0ac22472075c007000a004418d801901a246240bf80f701c224bc13f83850e661c8c03c40e180322c9450981290b1218444ac40d1800a0064008831b000e012c06880b901ba2f245e28019176e03b4306865d0f6a1afc864892e81bb001c0ed80b90285034600c80110636022c0688c410ac22e02068c01900220c6c08b800500220c6c025808b0156006418d8561167902ae00c8a61043225441ad914a8117001c0ed82a9067e43e40bf90e9048d012e002801100320c6c57a4007800a004418d804b00322f240979189000e310c61e8c31165229ac6248acf0a0e183464787b10f5a1c8c5028e7308da0c9c602400780220c6c02580cf0096001400c801106362f24097837f2312169c18c80d103a63c1411c82bb01ba001c2ac80191192298456282190f5a1ebc39186e3182e39cc6d9813117c22fc45cc40078032462412b8c2d184e40bc55e8a59000e1eb428386e50e462814195808b015604d206ec31b000a0382068c01923122f2406e80f701c203440758951187208940c6412f80220c6c0978019022d06365308c390c22063209ec2a9204d04be154833f003244a45cc40eb8ab22b12070cb1f0ab22c5a068cf790f6a1afc2ac8abd1292018c58b40c980220c6c5cc404b80220c6c00c8bc501c2012c0c980c90bda17dc15582ad21a20d2c1f3802700f6062c07540c98096074c1a582d501a2064c09780c9079a0eac37f40c981920044070842d04160e42097c01101cf0c6c11a40c9800a0384008831b025e012c0e9834b05aa1f740c98019231203241f38e9303f606d410f813d0dfe039a0c9c01102df0c6c189413d8bea17ac8108324825f012c00c80110636045e5408b9881cf2fdc8b88c010f62162460240c980960d2c0e980e10c4e0fa487e80c9022e0b52064c3e9025d012e002801901c2004418d8319009604f41bf918902de039c002831b06320fdc29882cd042208341018683019104a600c8b25142624341158a8281930324094416f800a004418d8019027a4624025821106fe0da407b82c5040607640e581b701ba05bc07040c994da21d4071827f01923b2a0b7c60107d2058418a855108f214042c283e91fb210b426683bb0cc241a4290413d8022012c16282cb1f560aca08bc2e91d2503de00c895d15a231245968a6f235248ea025c34d000a004418d8019028646241bf80e10632045c0fd8207041606b402582d5055a04f407b80e7032629b443a80e31c7609fc064c10b1cb9012e1b4834d0c020324749804b01ee0f9c0738193085e11340b7858309e9045e002801106320c6c1a68019028646241bf80dd01c206cc16a80d10192058407b8297042e045c536885310ea038c13f83851e023c2c76f86bf0a3a0b6c16f847f0bb5039e073813b22e2235a0d9c0051c1a0f9c14b91a100ca085a025c62707d22924216804b0e5d045e1368eeb1e5e0dac7408116832746ac3588eea81bb006406e81931862252452c8c35162e452c7f34143867e0aa4830818b028600440d9839101060aa419f83fb0d5e13e20d9c005226d06c6282910882df05bc08681031c9905be72a81051dad050e0d682b2827b17b41f4833282533c6c7688f2f1cca3c7c0168ff51b3904960c5815e81c70adc57d40e180220c6c04280e300220c640708d41069a431c079c18b02c503b65198af506b62f12070c3c500220c6c07081d301da020c09240ed80220c6418d80050c020b1c068801901da0dfc4f7918906d21f740b780f3180d03b600880e100320c6c540812916a9038600883190636001400c80e101da0d3400c801106360c6430086410552020c0e581d91f5a2abc1698143160a12bc1518bf681c3001400c801106320c6c07080ed86fe27bc8c480ed097604f2070c0d100220b1c16680050032038c1a683190636180432080e103161f7414b8217036607ec1a38c07095e06c20d9c01901da12ec0d8c2a3126e30c458b827f1291064e58b8a5906b630d20b7c4af027904a6233833081bb0374618411782de234a073c8cf11a6162446b40e380220c6418d80e30422039c4f7836f1749039e863808281c7004418d83190251008e0ef85631d1d006e55e8225129100461a6860100360044011817901c501e603c8a9e8047004400d83710036004401181db0526045c002871706fe00648c480e6822f006c008811708c219e427b84d9197208d208bc005003632e401181db13de00648c4837f078a077c7984023800a0dfc00d801100320a4c33c82d7059e17e42f985ed19fa3f4c8c4802301ce0bac11a8aad029613241d783a91db1039e1e289ef095e07ca011c01b00220b3c2f68fd3003217e40738b988023008c00840f183962abc5cc4011800a006400d85e723120dfc08b801100470e640ec82a917fa006c0c5807d1fbd0046175802303622ff43d191f517fe06cc002837f003607bc3008019231203c41e883b107ce37dc257853f00223f240e340f1800a006c0f780192312008c3d18bfd0d0606c48fa8bff03660dfc2d6855103260814078413b919e21b446188d7190220ca011c01b004604ea066c0cd032a468a09dc2eb0276342c00d801f0316))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c2448f14802f3a94049818d041e3bfc28f80171e3216d40c487510da615cc25e8f14802f04d477b80f900d20634752820f1dfe071c28f8005006a115c6bf8d8102d60734363873d077e07dc1ce8017073e3c440e28f0f017e1104763854505d907363568e36838f04d40b28ef6831b3a9478485bb012604d477b818d08ba0706223816b1e2d06363a790711c6d04d60c681351d8e042478a4135826a396407c80ad000a1bd20d8c00501a506be0538eda831b3c540818eda831311240c64141883e3c5209ac10d1e29039e00289ab01ce28a409a81af173a417c386907b02822bac09a8239031106be189813502822bac0738a29036206bc13f8ba31f0204d40a08aeb01ce28a40d881af04fe2e8c2be82770ce617242c28005135606dc32c8c6d174d06c60a08aeb026a08e41a99061152d06be0a08aeb01ce28a409a8239070a1ccc3918189a0c22e846d78a9682df18541ad858f2179039e01480e682bf08942c4832906021aec2e987b5179505065c7813504720dda003cb0702de096c2d38006826b04d44928b8f0c7e0c4c69a8ba3069219dc6348b9d160e062209ac313124a2e3c0e38ba3026a09240a08b3303c607020a0c1350ac22e7a09acc6d02fe186c47c8141026a408428b8324826b0d3c0a3815f205228fc3b385f90269057e10f84cd17422e745d18a2903622e9a0a0c34f1c3e23e4002814102be17e491491b282bf23e40a0817f0c36001431f85fd17422e745d18a2913562e9c28286110536057c2fd846d0f1e1eb48898aea82bf17d428a91b2828306bc0a081c92125050630d85fd02be050469c41af800a06bc12482b8835f17dc30d81af0649057e7b4834f00f605ac0b8815e838307045ce41cb8a0a1ec42eb8300838f249469a863f171d06d613f8778808f011c1b584270fde03141e289811f5106ce6cd8466832700144ca40ed81da276a0c6c5b508b905be18f89f4815f058c0af80af0de903ce00c8bee808b064c0b7803f009a03cc8f6819302de0124022818d0d05064e2ff857d032e472434140f381e619e43418641068633f40b7818b060903ce0d5822f01e60d0c1ae8192832f418434140f381e61a0c2be85fd23922d0c5c740f382de01240228683068603cc0c9c16f008a01240c6caff171d05be0d5800503cd050e0de8786827f06f414e8772827b0114650903504aa13ba09dc02d117d04e66c28eb702721a540848e4682733adc34b8e3c826b05a46a6412f89662f72095cf0f08a23c5a094c29506e60db46724117a0e616c409c40f18c96194c1cd40ed93d215644f040eb8d6e1232073c8f91749038602481e681af3e1c4d840ab9fae1c8c05540d1815a44ba055c221193246d200dc01b051e29fc0bb8e3e8037006c0b88e3e81533d9c388822c80f3014405440738b122eca025c2f10439006e0cb83490675001e147838c800b001491b831300e600148fb8005000e00643108efb21662e62008c75b093d001606b800501ce44d4002c01901ae00141548bfd01e20e62002c0d7000a004447c80d7000a004400c801b174a1ddc5cc401b80322e943008019000a035c00884eb054e0d3414f8d1f18aa02ec76e81b703961a0c00d837111362e2c25982988037006c5cc80ab1749006e1e280dd095e3c9400d80eb0ee21adc246846f1715001689a80d7000a2ff400c80ed1749001689a83130c7a0d3406b8601065a00141538625053e347c62a8edd0256160c025872b050a16f46958c890661012e312863d16e644cc10280e1085a0f5469540058c020d34196866f01ae0064002804b022e076c0ec8583025201e439584df0b7a255a03cc683036e01e42308b9901a213f203cc3c5095e0374792801b01d61dac83d807882530d3416890eb0bda3bea08bc01901ae0d3407682ce81ef187c68d40e791f2004206ec1df16d5006e00d8c2c81af0c6c039c019174a01cc181800701ce40c4068c4db0cde052c06b80d080e7006418d8ba5069a01cc0e980dc81db03b45cc407380e605ba076c5f90bda04fa075c52118f2140c61c40e188c234ac1e283f3063901ce1a680e103b201ca070c34d01bb0c0c003866f05aa17b477d815d02d6034206bc5eb0ae903460b4852c819b009c39780ad094d032621f8ec11ca203f476940ab910214643f9404b869a0332003c007039a0014025812f00220c6c045c0192311012e0c98005025e0dfc003804b0afe02aa025c01900220c6c5e280110636006451980070022064c18d80190116012c06882a101ae05ec0648761099a136466c80d91715035e1508611070e1c84687916f0e6a11543718ced0ede0b92068c011025e0c6c05cc019153d02ae300834d0cf209ac77491ca8117012c00c812f00220c6418d886d10661f1c42d87c50c22233c09d822b044a166c2cc87230fce1ccc13e868d070d020e0818386800f004418c831b000a001c0ed80190156310c4698b2914d631240418acf01162f247f387ad0f6a1c8c35f822b069a3f844ad408b959e29ac308850f02fe256c11587250d761b8c3da8db32336461c06b8be68107020c06e808a8107001c0ed808305520cfc008831b000a00640558b29189229ac62185a7179230f47f385070f5a1e0405c9103027902e67f387b50d7e1eb43c0835b1886256c2bc821f070a3e5c11d823d02a23a8a055c005000e004418d80d101da) (ReplayFast.packedGroup 6 0x3ce33a84fa80d703c469a8fcb00d601bc07988f31d5640f4742812902b2051c26084bf1f2a3ab40b68e9509321fb440687e11026204440783570b12072a0acc43d1d5504a6074843c81e719d40e780f302e208ca079c34f01e6049208bc3b5087903ce0798147087903ce83a84c1097e05b4078903d1f2a34d407485ad204240f4035843b076e155c40180f30ff6045c63a8e98822f01ac24984991d6103ce7538eb50a7a3aca078cd0d07c6190411b8744816301c403780b1200a0d8a058c0db000a02c2077c14d08ce229a058c11701e602c423080ef02f603c2077c67501dd03ce05886751ff60dc40c584fb02e219d427d834322c604a40ac900302ea049c09c80f3107104a6401806d00d601bc74e8f710b563a6c29a8ea0822f19d448940b18fa202c47fd81171c2e20043fa8567100d045e33a80a70c6a200c035806f0f961fac403880504861bf486940b1990a0d0c3e880f3017e02c43ef40f380d601bc3dd87b70f72386c3938227048a090c3e080a70f8503c6035806f0fd61f2c40382430daa370a06dcc03101502c653b8e1a807f334c66385b919ad005e08b9091052a02c44fa85a90cf603e407885d106d6426c06d82150ffe00fc02a8461084a079c21d802121fa05842f58017098603ca06dc1b10163045c14a80f9043a086c0f880f11596151c2a0812920e6036c328816707c202c4385412982e605a41d04117852a071c10d82f70252045c17981f9043a27d40e6876d01c20f820e6c1c705ee04a42d84117852a045a0e3c295038e0a542d481cd038a081400a81d306ea41cc1c9864d105e21f4212845b0a6e3ce20e9c205052a467421285b10679073607c8c89052a071e0d88214838b00645db41c1804e0ad419c41b39992332c32a40f1872605a407841b18416337407341af8ab2157459d41a1832e001405f804e832f01144638fa511790646339857f2081062614d87291f8505ae002832282af20a42bf85fd1b360d3c28d887f077a0f146ef838f1a823e3208ec50f0239054e889829b0c221eb47eb878f09063f0a0a7ccf10285008e1fb8022828312f4607413d942a04d647c8029167904ae6768b2e823b186c0f284d682270d840af40ed8052013c5db80bf0089039663280e681bf19d407340b58c820d0c7fd90608167039c053c0a703161d82053c37109c615f433c814f0e2e2c6c1e9820d0e3d02761e191270169024e0028970811f35040574077a2c6039a02ac025003e079a027d21d01d9011e1ad90bc808300b43c94033a106097200bc5c509d9005600a8ec7090e3c5200ac017002a3c340208f1300663a940aa8ef702a23bbc04e81810dc2420486a8e590dbe406c49580de8083005478680331d4a055477b80170082396404a81810dc24204815404180663a9402180e71afe36040208425036601f2020cf0f002a3c341cf8f1500aa00cc75281551dee0544777806d02b2010c0738d7f1b0201f4020825304a2092c2778eff1e0e3c5c01c819f09221d04321803d035d010611c80171afe3604784809b03021b8482b86c709223c5c09e84ef1dfe093c01c8f07033e1d9200ac0331d4a055477b81590086039c00a8041009e011c72c404f9e1e005c04a81810dc21a04840804f1dfe1c242048f14809f1fbc6bf8d8107fe093409e8f091e0e04ac027401580663a940aa8ef7002e3c4c04e81810dc2420403b80151cb20cdc81c40159e2601dc787844500663a940aa8ef7002e027478a8401002901de0198ea502aa010c07383a700ee396421184ff00d2192c1f780c510ca1cea03bc0331d4a055477b80171e2602740c086e1210240e40c48f12808310842258cb907920d74233403380663bdc0208e59002e1034370908102822482019c04101ce052c7778033002e01dc2788f171e2a3a44362901b125501de72c8f130056005c20e80b28083039c05380411e26039c03b8f0d011e3c5400b80931e1e10042228015802a037e01e8eda802b060424a80150db9024e21180e4808301dc786842700820394787404180ee3c340208edb002e039c0478427023a3bdc0c086e1208a3c546c0849512623bbc0a983c51ff2119a047c093011e3c4c77b819506d501de0738077011e029e0c58ef680ef3c5403b8edb014e005c20a89210d461a0420681c0814f00f472c4077806a005c03b814b0efe3bda03bceef014e00d403b82fd0d5102ce490808d0ef50056809902d07b6005406f403d815a00f408981b081230a6c0d08fc2808b01148e688c2808b156c0c8404182260daa00bc1351dee005c72c816706bd005e09a8ef70316005c78980f9026a3bdc0208ec7218e109400286f5015a01140b58144808b04d477b816b1e2a129422d8f890e5a19cc2ef8bed0b5e0cf2020c1c51db603fc78a4017802e04d477b8f1502aa3b1c07f803382ce3b6a00bc1c5002e0d7c72c4017826a3bdc0b58f17038a3b6c02280171e1a3a9407c8041041e01a478a80051dfe0fdc21180ff09263c3c76380b3006646c447584391e21011678480f904361ffc10a81c51db604d477b80171e1a3c5407f8ec708463c3c222805501f216ec0028ea51afe36040488f071ffa28ec0ab85250a463ea432a8045032e179c279901d01c5071609a81c182ce3bda0c6d1951839062620d8f14802f103c75280171cb200d409a8ef703821d4a00bc017007a)) (q (ReplayFast.packedGroup 6 0x3761098de9016a01dc012821320a2037c003402581ba008c05a85ff0bc217742fe8553010a170c0128023016a17fc2fe80850b860154003840302ba31fa011c055004608241038c6a8047053405a807707e6053401180b5000e17fc2fe80851b0e0a445db8569128505362f085dd0a9e037605a80550bfe17f41048019078a037463940558bfe02d41e28007083e06ba011c0b5000e01dc2ff85e10bba180411c802300aa083c1e5820121760fc40c94023847202d403b8023029a05cc0c783ed003e06d403e8c4a836b02d403b818f07da007c2258007082e01f465441af882e382a0cfc031005e35820c7c173016a001c0c787ef0327064c6df8c7683270ff42058c72831f32ac2058c4a82e7084c8018ca2829b05cc0a6815d842637a20a6c1730046053405a800702ba31fc2058e1482e7008c0a68239016a001c801884d02bb02d4003896b0661053605a85ff196205341e28ca8829b02d420780068287105c095c40f18fd008e11c812b029a008a012c0070bfe3854207920a804702d400385ff0bc217742fe80250286381c20b8c770412154c0114025816a01dc1f680250461054e1e28e08829b02d4003840707fa382c0a1c0b5240504ae05a85ff078a04ac05a85ff0bfa04f600c80dc8257358411f8da2820f415460740d18f3e039a05ac0f7025603441098135020e316405a816d027902d60688213020e04ac62c80f7026a3ae405a813d98a6040c641410781ee04ac09a8107027a02d466d81051a8d04f63288cbb02ba03f40b68cda820f03dc09581350ca20404083813d02ba05b465b413d81ee04ac09a810d020233fc05ac6510c0202d209ac5fd025b006444d40d1825603dc1fb8d31025a31ac04a8769014731ac69886510c92193c30080a3020e05b406881b2825b01dc2f085dd041200540968de10a6e154c2fe8bb70d9237aa096c6490bfa10940638dea8257062c07340f78032039c32485fd031e3ecc5cc40a3814633ba06fc40f1bb902d6056816d225d028e63581011a61021e0f285ae80ef479c0734007800e01dc1ca4007800e2cda023c35b05360afc7eb80178e66005c1c3403793060e1a00bc35b0e361ccc3d68fb119d20e1468c8fe704e6026c2678040800f07c40038017006e2d5c0a983950c7e011c1a78ffa808f2d8c01bc3950c7a34ac335812c802f04d40038017036a247c5b18007000a26945728153072a00dc59a80b3190a2cec632887f04fe2cbc02387d70f162a4a023c641029900de0a983950bfa156482f8b3b0e1a38448e4871118ca21fc3eb812b1525005e1ca8c6d1445001e00b8007000a011a00bc007002e054c1ca85fd006e001446c897701be25ba01bc007002e054c01b80b316760bd43d687b5000a1c8c35f88d90326075c1a79048806f0d841508007002e18341ca8b35035e14ac59780051c22236443f888301b21614172917f191d001e00b8395027a001c01b80b30ce62cd4708887f010e04dc59740878a060d843068ced0e361a647eb8723140a1ed482d86fb08e6323c0dc826f0b2a08a201bc13d000e0d8414d80170c1a2cec2c782f500de1eb43d78fd70e461e04371905b04421bec37582e305ca00dc051819f03da24ac11486d70a0e34540b983a51409001e00b8911027a054c1ca80070c820d047fd80e6800f02d459d858f05b2195c2988a89069e054c1ca8ffb0b4e001c3eb8086816b14c41ca85fd0eba2a2200bc0170279011e07b8962802f02d40238b35002e156459d40178a06001430683951c2221fc00b898520be0a6c389870d0cce1acc072c481028502d60238b35000a054c1ca85fd06b6156459d8e1110fe02d47f387ad0f5e3f5c371905f01ce4724632812b12ed02d60028395008e2cd42ac8b3b0ce60d6c0a985850b2a172413b83850e663f5c82f89b0808f08e430680b31676163c05a827f008d02d61ca80b31676039434c87b505ea054c0f880b514e103961ca819303e207cc43f81f501ca2cba0fac29b072a0b6432b815319d202d43eb41f382520e520c9c395000a300c4c240f7872a0c4407b899a82a7064c0f88ad303e6194c325864502a62cd46348395217e2cec59c891104fe41bc09e41f3967e06d6636839482a7146c48b81f115a60e540da8b3b1672054c2ca83d3166d054e1ca81b51676054c48881bd0cb241920dac153122206f40da864b072a349450a415381ce054c49e839482a7194c1ca864516562cec28d81f1142a245c59c8ad30a0a054a0f8cc03072907be30883610156464a0f2cb4501cd078e71a80e10005005e18f801683b7082c08e40e981ce03a45cc404180821a320ecc0412299074e02081f480f3010403c41cf808238c20e6c04104f1072e0208c90838f010421b41b180821af20c6c0410d1105d6020875482e701043324161808216320acc0411fed03ce0798dea82a30ef44ca414d86863fea094cc8501cd045e08b823f0482366208bcd51047a3552079c487199103c63248651072e1d2a077c70f059a1d8a06dc197031a22d40a08559176d02c60588f2d0b763d02058c5b50b6e3ca2038c1d517b901be3088ebe80830064020406d800a26c2035c705131d010640580e701b601b4038806f0cea02c41a780f11a6a3fec035824f01e63bcc0a8814d1d923be40778f2709fe0fdc0208e5b084e122479140f3887a1374079814d022d) (ReplayFast.packedGroup 6 0x17f401586d30d421c1c353828b1a020e0407c816a804f35b41018de8804b00bc8ea8d750d4a06f40d140138bfe001c0a1841d02a5003e00185ff001e001c0a191fa801f000c63f85bb1906000c32485fd21fe244c7674003804617fc2fe800308ce009c216800f18ce320c02f8217002647941f48c8b0b6e052461840138006008c013800f18ce017c2ff85fd003230c42db80871915003e2338027085a000c00980230bfe17f40128dd11aaa370428f800f0d4a1a1c10b8033003230c401483e501ce17f400c8bb7004617fc90b80cf1cf6163c6eb40298046355428f83f70ca2193c3e483f51b92007c3348c9f00524092019c3f70a620112012c0030046085c23383f70006009c009809700ba1a9434380250a62479401985b71ae6383c28f8045803215ba019c53107ee00ae00c8570804b009423383f70006009c00985ff0bfa18040278019005616dc1348c311aea06f401940358bfa2f02019c4851ac100ae0128467004e10b42428e391c1d00a62fe85ff00463d6c014884901b604d48f3812e804b119c1fb8003004e004c04b805d0d4a1a1c81d842d1ade382c28f8025005600cc2db8e391c6500ce2ff85fd186202040148f5b1b5900ae1fb853123ca15b42db8e32804f009c019802b1c4900ce8d780b48057119c1fb80271906008c6e880031ade00bc8ea869d2026108470c83a31a52016c29880871c65009e2338421004602340628289004e012c04a80351a59009e001802708ce10842ff87b305120314046802507ee025c015802f23aa011435186811b2a055412e8d3a8057025c21083f70c023594022802d197e47640aa80f91a4600cc680402785120314046800308ce10840128027009603746b28c950056011206ec02705120fdc01791d50d3e41c402280c3195501161fb80230bfe17f4694874d0a6207fc25988490089012e001802508ce0fdc0118dc51aaa00bc3a688bf092a14c4675804b03fd0316046800308ce0fdc01180c5235e35a46e4802f23aa1a8c34084690316097469f40c5811a000c23383f7004e008c05a8d691b9232bc3d58a69018502d62ff8651075202d2046c5ff0ca2023463d83a9235e02d670e84b5141e3e9a046c02318ce192404687ef08d208e40c58c5909f606640bb8c6e811b0a24233842118ee000c62e802318ce00941fb86510bfa193c1308c4b0482030c356905707ba476c298848f03fe2124536405f98ba147c63940598046045c64f8c950476326a024cbc91bae35cc11d8db4804b000c012400f87ee008c02e800f00be009c696810b02aa331a01cc3c51c1500d60118097004e05542438cc6804f008c04b808d193d009601182168027067c639803918b9000e001804d016a009410185fd0bba17842a98019176e16ac6c3400d87ee0f12001c035000602ec328800d0232039a006c16d030e049a001c0030bfa17fc7d04003806a03e406e8025004617fc32485fd01c20fa41018003022a047c0068c671ba233ac6968d7b012a36246de817709f6009c6e9400d806a009406e80e10406000c08f811507d214c407c85ff0c9217f40098c8318a600340bb84fb190e009e7678107092615945e9400d98b2318462980230bba179432886490bfa0bfc6378397248e0b7400684b11425004e01a802501ba0fdc07083e70406000c08f8115009214c407c80971a021a7435186a5196a1a0481d80ef01fe004c0d580c5004d004e04b8dad1aee339c9068d890026367c02c8177092636c207fc2390c92098c6ce82831a4e0e0c6c180fd82ee13ec07340ef812e047c02480f90bfe18040f3819b241a060469340038a6203e401185ff0c02313c66a8cc7199e330445682650d3a1a7c65a90711b3a088c662819b000607740f140038046331c11c824d10d2000a01ac0350275027629b8bb680ab334429b8cc0806b00d406e8025004617fc2fe8c831ba2382c04b8031115a1a7c35290712076015466a82030e1e03bc6c780ad0472099467f828300ea0e04659816b02aa0b6464b8d4680ab00c41fb85ff0bfa068429883e900aa33fc07e812c80ab008c6e88651040602746c782d900a900d606e8025026a04146398035189e03fc0848c5302ce316201ac02318ce17fc2ee85e50bfa080c38780ef18c202b411c826518a6040c62c8155189600d437b816907020bfc0b54105826a0fdc01185ff020a0434101870f01de02b411c8ceb19c609940a6410d826a04340858105196e059c65d414d829a1c1c8408d01115a041467a414d812e17742f285fd05060e040b5802905fe226c082810d02d2336a09dc42d01b903862f085dd221d037606e800701bf105c2098c8281bb001c639841f1c1500960128c6b1bba013405a8de101ba14c429985ab1be103766ee804d016a378420580231b72025c2ff86510c92193c30091fd0752379409d83dd03661d247fe86a701f2340205ac5ff07910156132900923a9009601280230bfe1944324864f0c0236e46358df104d200c410d81a90b6e105c6ba823901c206cc2448dea804b00941dd842d08cd009601185ff0ca219243278601043606a40128ca31b7231ac456869f20e237ac24481b301c208e44344025835217fc3008e350a9216bc0e48c71034a11a2011c077016a001c02a8023004a414406e8c730f12050a06ec077004602d401283ed003e01a406e85c31e7d))) (q (q (ReplayFast.packedGroup 6 0x1094844800f001a000c00a8009084a4224011864f0c92172403380130bfa038c0c28d87041637c42db8db8802b00340018067002600242f086490bfa008481f8015018d008600680030012008c324864f0b9a019c01080130bfe17f40128dd71c1e38bc6f885bb229e0844618851f1ae5009600680030012008c324864f0b9a019c00985ff0bfa036c009800d0006009403380090046192432785cd0bfa015c8a78bc8804b00840068003004a10a403386011ffa0fd2012c003001a00841fb80130012008c24380f319ae333c01f8211041632fc0658cc08043000c00680090846422400985dd0bfa178c0338021001f12a4243803d19ae33448a7800e8043000c00680670012108c84480230c9e19242e48427002617f407181851b0e082c05840138012008c32786490b92004c00480030bfe17842ee85fd0042019c01e8deb19aa082c2a781a08043002400185ff0bc217742fe80248027002400185ff0bc217742fe801300420096042854f041637aa010c0090046481a009c0091c66008c6e883f719fe01440018013084a074c7154013801238cc2fe8e19211214cc0e2400f8a662eda004c0030012084400c800900060084007820b0025003e243800e8043003c00680190006109421184870046192432785d10bfe17f46e880211add003e00680190012000c01185ff0c9217f4327800f041637446b78013084a108c2e880219c56382c2dd851f1861004e6c785e10bba17f470c85530139003e00186510bfa180407b800f015e004c00ac18b0899004e00186510c0247bc057400f8bfa006407b889b001a002400180230bfe1784327820b002600540078cbf0a3e0504259882f00e2015c87785ae801f000c01d85dd0c9217f43008ffd02aa1bd401e8021001e033427d844c802b000c6678155007a34dc0818cf48027000c004820b001a006401185ff0bc2177432485fd0c9e0dac21185d10aa6036c5db84ff02aa0152006c0090006001c0098121002a3354203841319a200346674015802600240018023004a082c11c811b01f2005432484871a8e374467f8d8f07f203f46ff40258006400c00180090026048400a865102c5004e00980158012000c328812300d2059482e401380061944300808e801f002400180230bba17940bb8e6f01e1002600480e6801b000c2ff91fe8013480400480030bc217742fe800d084a37ac6f0800f002a154c29b8bb71e7e453a007c003001a109c6ee8deb001217fc2fe85e3040a356428f91e71e7e075437f8b98801b119c004c5ff0bfa003c2308007078a377400c81de8007000c0068009002500360068007083e001c90180df18e5004e001800f80464882006cc830bfe00e420b80068013118407340038046002410b8003001a001c2ff8431085e0134503400d8bfe0fdc00691fb000604ac006c003001e00349078e2a801f106c20883f72406382a006c5ff001900260048003004617fc2fe8601002637340278019004a009c00781bd047630c46d4827f1eb60c2458b400f8046000c0079219001217fc2fe8013010a0fdc01280270f561a9481d82031b9a194432786010056098412c8f5b05de0c3c0768dfb19a604cc0aa8d42804b000c6f480138046003c00485e50ca2004c014802d047200947ad8f7106120bbc18782f1066a008c2ff85fd0c0200640768197006633ac6638101029634b2019c5ff0bfa18042dd8c31165245e46ae8cbf0706052c691402580b200640198035061e034401240358bfe17f43008197034232fc0aa804301a6348c056810119bd00ce00c86010bfe17f40278023037a30c42dd85b51bae16bc019830f05e203b40228196806700642fe85ff0c02013c0de8c310b7607fc01080d1004617fc2fe8601034244ac663402d8052004c01180090ca2193c01983091eb600b2019c0290026008c00780090bfe19442fe864f0c0200cc7ad82ef061e0bc400c802b01da065c13080450b7600d45948cbf1aba0e0c0aa8d22808b008c6638ceb02aa040469640359c821a9c348802f083a16ec6ba808908bd00ce009802300121944327802d84b200ae2ff85fd0032311a014c01300460872012cf5b004617f42d380488027008c1018db9003216ec01a400f801e080c635400f801200642fe85ff0046319c0018c7f0b7630c44118601009e027c328864f18ba017c8bc81bd04c209648d78f5b18f60bbc2218c6f04ce0562004c00f004600241018db8801f003c011800918ce000c6e6841d0a62355472086a50d0e00aa007c0230012319c0018dcd083a001c04c85310ca2193c2da8dd70a923714215800f04063554720802f0d3e22fc8388dc9235e327c13081ad00b201d2007c0231b7200262988003001e00242db85bb1c5e15240018e150816001c21580232432009c01787ab117e1a7c7109071235e030c6584009801e14c4001801307ee00941348029040600ac01192190a621dd435090130d4e01743d58009004e35cc03085491ac900a601282690a62003c001801307ee37a40198df10eea1a842a490130d4e3784926800900c10096298800f0006004c1fb81fb03fa18044d98023243217fc01280270052087401986d30d421c1c3538287249a380c11c802d03c500ce1fb8531000619242fe857103ca01dc073818b1276255c69880a3018e13340c187a911a900a61fb80232432) (ReplayFast.packedGroup 6 0x24468c8fe706b61154139838500460e1a009c1e50902039c04e8fc30e2a1b4438687590e220a6c009809f0c06013406c900119d200b424f810f02220d64228817d033901360738033171901260068461018a0132000c0010b2a009451740018002165403640458cae0b6441c80e7013a26f406c835b096611bc8ad84cd108e0124004c06b1dd5000629a80010536167c004835b1f62011438d86e31fae1cd482d80790709002600080090a060a6c2ca858f0c1a161402d80ab00fa11bc3c7871b005a02c401e80548013000482f87130e1a1acc07290768003165400080090115010603e800b8066039a004c0010b1e165400440018b2a163c005803d00820a6c3868fb70e2200047d8404181664514466400b8b2a2eaa000c60d0b3e167400080530a7207ac02b91bd06b61cd43d78387070a346413e829b00823f0c005870c808303ec020405786b60a6c38d86990dc63f5c3c787b50e6a416c7e180a51a320e140dd827d039a073c342847109a1002e333849703b100062ca858f0b0a000400480690162015a004c0b300b5000614d858f0b3e18341ad800900a20004005807f0dd61c7437181c30e6a1b1c1708384801316142c785950196031c04c835b053616742cf860d012e3ec48de853901aa002426680730e661e3c23684a681970a6c2ca859d0b1e167c2c280cb0199002668780091ac5032e059835b007a02c441687cd0195033601e835b119a2084065c09719d1031e5f280b3016224d204bc6e30e6a01ce1c380090709017603980968087010c02e403f807e0172062ce2900b900f601e805c814707b4134830c80f3140c05181b9037e026c03c81bd06b60a6c30880c500a61bac0c4871b09061e3a062c09b053605640c68dab0d021eb43d781811fae1b8c15840798536184422a8fe70f5a1ebc7eb878f0dc63f0c8de80fb00f1028e281835b0536184489e8d1919b232b468781b9037e1eb404d8fd71f86097c03cc0792151025e5dc8bc30b0e2efa039c0970b1e01ca04bcbbb178616545da405d8146039a01dc03b12e60172046c097013e0274073401b8036023200ac1910029030e0ab80148173006c07a40b79f96005205ac137002902c64418014815f318c00a40ada2c60052055d06d0029029e7e880148147179c00a409f9f7a005204ec6750029026630e8014812f186c00a408b80362c4a040c01b140501f600d8ae680f7006c4c3407580362bba035c01b06fd01a600d8b1480cf006c4394061803621da02fc01b1321017600d899280b7006c59140598036258202bc01b1211015600d8826809f006c3f8404d802a04dc3ab4027802a31940134043802a08440ed403f802a081c106811c807b0c8400a403b8036257c85c403398ca0052012c8f90029007e0a889ac802b005400dc01b01cd0066237860f0ccd0056033804f000a016c02c802500f6007c00a801900be02e405b8357069e039c0198e431ace04c405d80bf1ec604b2019c35702f602ac3d6910d17960714307805d0086021a00ac01f00b2009403d805f017202dc0348e670262160403a807d1f9a0052012c0590472007c012827f012e00cc05c8357053a057c02d403386860abc01e805b00ba162430790bd0102297200fc01f00ad009600f8057004a0794027805b00f601648bb8060804b007c02b80b900ce00cc030804f016e009402d403380b2019c045801f0172025c026805700c20d3c073804f00aa00cc05d80bf017a04b40ca8f63015604c438d8733002e00ec03791bd007e0a042c981c6806718441a782390442359c386817b1ece1c4483d81ef221a1bb200fc0e7000a017c035801f014e00640388033016e04fc02d401f803e02e2035c059012e01ac042c0e700e200ca035c01f00d602dc059801903ca013c073800f010a04b405f90530e261ad404c827717ae02e204cd07d00b616148b580b880d70eec0db90f100d60062042c3bb014e0bec09e406980b21aec3da806880eb16042fa80750f062a8203ec43b002900f601e90608093020402440458536184438c401f803e039a01bc0bf006d007e022801d8686020400e85f90552005421d801f21d601f465e8ffc803b02041a190a7003a01f4092407b808a02da03bc58917963ffc2bb40458102039c1a1812501ce01ec0428045009201dc0e04097800a017a047c1e10f5d0236002898c800f12ec003408987ae001a043c567000d00562648014810b137400a4081828e005203bc47b002901d623e801480e318fc00a4069a21a01a200bc35b002d013614e829b009901ae0de80b680d305fc0e2401980322eba033c01901d1018600c8a3280bf00644da405d80322e2a02dc0191779016600c8af480af00645e0405580322022027c0191789013600c89fe809715740034049898a0052022c1450029010e15e8014807f09ec1aa403da2f6005201dc06b1ccd00e60758714806f06f40a74003800605e201ac0030b4900ce0018d9a805b185c173402b9aae005611a8c03002a2ba2012c2a10225005600289a9002a04a411a40218ac2001a00ac0e70042289c11a86751122009400a402985360d6c0e84027a2c62e12012c0132289008e04d81d8804323e411a401583ca2e6a009c35b0e1a3f5c7b38733006e3462007c3bd000d003633c80e68013026c0ac40038bc617f42ee80030012004c0068067002a)) (q (ReplayFast.packedGroup 5 0x540738461000e030a00fc0090042029c04c8025007a006c00f8025007a209425988e8804300240f28025003600840de8a35010218340008f9b01ce00d44f840218012008401280e7096e239a010c009004a00f400d800f003e0214473401f806e214200ec0011fe5006e073803d1072005c00380090166006c01a89ac803700240598017003e0f1401e8839000e00940f2803b00d63d2200bc0e706e20022009c0b3001300f400481e5113a0094004801b0026005c44b882922ee214200bc01701ce3ea42f780b680370024033401783ca00240028839004a019c0738033113a224c428888f0f7a0a6c308846f002e1e3c282889680272264004c005001202fc009400981ce00240f2801b004a013c02c401b83ca002416c803b06a202bc2f691648013004c2438008803312cc03e4009801205a407380090032002c0b3817b03ca3bac06c804d137e26f439c80268013039c00980bb013a0024423813880130024032809d002602ec27d81711d85002600e80e7000e006c00c81e50026015406c800705b202ec0158008803b039c01980070036004c05d89bd004201545c2807d010e26ec021817f007e032413f88dc8037039c019801902ce02340f2801b13c626fc06c801c8037079400c80e70066023402980d7011a05ec022916d003501160b3817b008a1ce403e404581b20112029c9eb13be26f4000808901b2023c6474019804a2592009c013004a00144b280e700660014012801303ca00644d88053136e00140128967134e01c4259846f01b20a9426789b300f61f3c05b8bcb20de26b43d7828104f601dc21a81e080a701ec027d175136d0136002802500b2036403e4019800a004c03d8013004a259402680130032039c056804f04fe236a027c16f135d013600981e5136d0116298801d81120fcc776401981ce0094009803301f2079405785eb000a024c4f5804500bd004e01280190026020200cc0e7004a014c02780190026007402688e6803b00744f84055813a211a029c04f002601c405b8025145602b42ac8a2c809f004c0128a30809b33e4031401983ca004c0128a348027079414d80130032013c005807d01b2185c23784b307121b3c38d875b021e0444674802d093a127c04a827108a206c434984d280330064386914480331844009829b0e221d6402680e7006601f400c80d919d200b42378389093a0d940d3849f0d9e133c29d810f022202540b0404d802612cc02040139f861c347eb87110e66004c02981e5002612cc0264053a37a0d6c04140139f861c5435b870d0e220a6c0f280e70066004c24685d508de1bac5c680239f863f5c399870d1ece) (q (ReplayFast.packedGroup 4 0x40f280e7001216c40244001800a004c04681e5004a00f400d800b000200440018819117a00345294003800228b4008801b00160a6c001913d0ef2196401490670e3a416c22a82690136014438681750e221a2c3be8fb08007006c00081bd1252004401e800b000e000400d80e70006225402e8ff2800f0f14005801106b6003c01e800100d63d240038894801b02fc006401180022ee2006c0470045002e0738001015a01d2000c001002e012a000c015001207940068013004a00f400d800b016a0044000801917be007403e4019817e185414d846f01b20e24367871b0eb604440878ce9005a127c04a83d90396420473c802f006200e416040018c2a0a6c46280610f7e02e44508001216e3f9c18680a308de1eb43d787b503d61ba47eb86e70d7e142429d8fc3070e126c06080bd0136133c0e74011853600240f28011118a018405c88a1015222cc39880a08023006400e84b317bd002e00880070015004600d8015053607940098025007a231403080b90002196485b8fe7061a06dc13b87ad0f6a07a47eb86bf042e3f0c1c38d41017605ec0ad813100de373c431400b803600540f280130022007c0058bde803f006c00a8011003a0102008c615053611bc06c80890712004200ac025002628ac01084850042002401e801f0472) (ReplayFast.packedGroup 0 0x11a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32204 : (runProg 6 (evenMask 217) (s32204,get4 s32204 0) p32204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h78 h79 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have good : Claims4 f s32204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4531 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),Z5431,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1823,(R (R Z5833 u45 45) u117 117),Z1823,Z1823⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4840,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1202,Z5518,Z1202,Z1202⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6012,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3317,(R Z6891 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z551,Z5235,Z551,Z551⟩,⟨Z1421,(R Z5626 u45 45),Z1421,Z1421⟩,⟨Z2507,(R Z6220 u108 108),Z2507,Z2507⟩,⟨Z3531,Z7513,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5336 u117 117),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1606,Z5707,Z1606,Z1606⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4709 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5452,Z1025,Z1025⟩,⟨Z1845,(R Z5852 u48 48),Z1845,Z1845⟩,⟨(R u121 Z3055 121),Z6654,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4870,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5551 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6060,Z2233,Z2233⟩,⟨Z3353,Z6931,Z3353,Z3353⟩⟩,⟨⟨Z586,(R (R Z5259 u38 38) u102 102),Z586,Z586⟩,⟨(R u84 Z1440 84),Z5646,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6292,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,Z7659,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z819 1),Z5360,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5734 u38 38) u48 48) u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2848,Z6460,Z2848,Z2848⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5482 u45 45),Z1088,Z1088⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5868,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4891,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5577 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,Z6118,Z2339,Z2339⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5295 u48 48),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u126 Z1535 126),(R Z5672 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2652,Z6328,Z2652,Z2652⟩,⟨Z3644,(R Z7762 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5390 u45 45) u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1741,(R (R Z5750 u38 38) u102 102),Z1741,Z1741⟩,⟨Z2913,Z6502,Z2913,Z2913⟩,Z4027⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4814,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,Z5501,Z1128,Z1128⟩,⟨Z2073,Z5978,Z2073,Z2073⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z516 u15 15),Z5208,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1362 u28 28),Z5595,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u79 Z2434 79),Z6180,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3471,(R Z7244 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5314,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1566,(R Z5691 u48 48),Z1566,Z1566⟩,⟨(R u52 Z2672 52),Z6370,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3752⟩,⟨⟨Z908,Z5410,Z908,Z908⟩,⟨Z1790,Z5809,Z1790,Z1790⟩,⟨(R u121 Z2951 121),(R Z6542 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4545 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),(R Z5436 u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1827,(R Z5838 u48 48),Z1827,Z1827⟩,⟨(R u57 Z3021 57),Z6610,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4846,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z5525 u48 48),Z1206,Z1206⟩,⟨(R u42 Z2151 42),Z6020,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨Z559,Z5241,Z559,Z559⟩,⟨(R u84 Z1425 84),(R Z5632 u48 48),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2521 57),Z6240,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R Z7578 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5345 u48 48),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5722 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2827,Z6424,Z2827,Z2827⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R (R Z4773 u38 38) u102 102),Z35,Z35⟩,⟨Z1046,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1046,Z1046⟩,⟨(R (R Z1865 u108 108) u116 116),Z5856,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z3059 121),Z6672,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4875,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R (R Z5559 u45 45) u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2239 u108 108),Z6070,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,Z6975,Z3372,Z3372⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5263 u38 38) u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5650,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u116 116),Z6300,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5738 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6474,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4798,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5487 u45 45),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5872,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3200 126),Z6753,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4896,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1322,(R Z5581 u117 117),Z1322,Z1322⟩,⟨(R Z2346 u110 110),(R Z6130 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,Z7112,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z641 79),Z5301,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5678,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2658,(R Z6336 u108 108),Z2658,Z2658⟩,⟨Z3651,(R Z7772 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z891 84),(R Z5394 u45 45),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u102 102),(R (R Z5792 u45 45) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2926 u116 116),Z6510,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4209 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4822 u117 117),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1139 7),(R Z5505 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z5988,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩,⟨⟨Z523,Z5213,Z523,Z523⟩,⟨(R Z1366 u28 28),(R (R (R Z5600 u38 38) u45 45) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u79 Z2443 79),Z6188,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3498,(R Z7256 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5319 u45 45),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1577 u15 15),Z5695,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u52 Z2680 52),Z6378,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3763⟩,⟨⟨Z917,Z5415,Z917,Z917⟩,⟨Z1799,Z5815,Z1799,Z1799⟩,⟨(R u121 Z2955 121),(R Z6550 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4611,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1010 84),Z5440,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,(R Z5842 u48 48),Z1831,Z1831⟩,⟨(R u57 Z3031 57),Z6628,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),Z5530,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,Z6040,Z2194,Z2194⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5247 u38 38) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1429 84),Z5638,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),(R Z6256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z794 79),Z5349,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1653,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1653,Z1653⟩,⟨Z2831,(R Z6436 u108 108),Z2831,Z2831⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4781,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5461 u38 38) u102 102),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5860,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6688,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4882 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5565 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2245 42),Z6082,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3378,(R Z7018 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z5267 u38 38) u102 102),Z599,Z599⟩,⟨Z1484,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1484,Z1484⟩,⟨Z2613,(R Z6310 u28 28),Z2613,Z2613⟩,⟨Z3614,(R Z7733 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5369 u38 38) u102 102) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5742 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6482,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4802 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5492 u48 48),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5960,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),Z6782,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4900 u117 117),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1337,Z5586,Z1337,Z1337⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),Z6142,(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,⟨Z3437,(R Z7141 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),Z5305,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R Z5682 u45 45),Z1553,Z1553⟩,⟨(R Z2662 u116 116),Z6354,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3691,(R Z7793 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z899,(R Z5400 u48 48),Z899,Z899⟩,⟨Z1765,(R Z5799 u48 48),Z1765,Z1765⟩,⟨(R Z2930 u116 116),(R Z6518 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R Z4271 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5509,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5996,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3294 126),(R Z6874 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5218 u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1375,(R (R (R Z5604 u38 38) u102 102) u117 117),Z1375,Z1375⟩,⟨Z2489,(R Z6196 u28 28),Z2489,Z2489⟩,⟨Z3505,(R Z7328 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5324,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1585 79),Z5699,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6392,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3782⟩,⟨⟨(R Z940 u20 20),(R (R Z5420 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1815 u67 67),(R (R Z5822 u45 45) u48 48),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2959 121),(R Z6566 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4673,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5448,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1835 52),(R Z5846 u48 48),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z3045 121),(R Z6638 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4856 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R (R Z5536 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2207,Z6052,Z2207,Z2207⟩,⟨Z3339,Z6916,Z3339,Z3339⟩⟩,⟨⟨Z578,Z5253,Z578,Z578⟩,⟨(R u84 Z1434 84),Z5642,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2556 u117 117),Z6272,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z803,(R Z5355 u45 45),Z803,Z803⟩,⟨Z1657,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1657,Z1657⟩,⟨Z2839,Z6450,Z2839,Z2839⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4788 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5478,Z1076,Z1076⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5864 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6713,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z436,(R Z4887 u48 48),Z436,Z436⟩,⟨Z1282,(R Z5573 u117 117),Z1282,Z1282⟩,⟨(R u42 Z2256 42),Z6104,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R Z5286 u45 45),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨Z1498,(R (R (R Z5659 u38 38) u102 102) u117 117),Z1498,Z1498⟩,⟨Z2626,Z6320,Z2626,Z2626⟩,⟨Z3620,(R (R Z7750 u28 28) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z873,(R Z5383 u48 48),Z873,Z873⟩,⟨Z1706,(R (R Z5746 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2888,(R Z6494 u28 28),Z2888,Z2888⟩,Z3995⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4810,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1124,Z5497,Z1124,Z1124⟩,⟨Z2036,Z5970,Z2036,Z2036⟩,⟨Z3231,(R Z6808 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z503,Z5196,Z503,Z503⟩,⟨Z1341,(R Z5591 u48 48),Z1341,Z1341⟩,⟨Z2428,Z6172,Z2428,Z2428⟩,⟨Z3446,(R Z7198 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z695 78),(R Z5309 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1558,(R Z5687 u48 48),Z1558,Z1558⟩,⟨(R u52 Z2667 52),(R Z6362 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3716,(R Z7823 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z904 84),Z5405,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,(R Z5803 u117 117),Z1782,Z1782⟩,⟨(R u57 Z2947 57),Z6532,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4345⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4835,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1184,(R Z5514 u48 48),Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z6004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3304 126),Z6887,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z546,(R (R Z5224 u38 38) u102 102),Z546,Z546⟩,⟨Z1390,Z5619,Z1390,Z1390⟩,⟨(R (R Z2502 u108 108) u110 110),Z6208,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3521,Z7428,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5329 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1592,(R Z5703 u117 117),Z1592,Z1592⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3795⟩,⟨⟨(R u84 Z945 84),Z5425,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,(R Z5827 u45 45),Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z6580,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4535 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),(R (R Z5432 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1824 52),(R (R Z5834 u45 45) u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),(R Z4842 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),Z5519,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6014 u108 108),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩,⟨⟨Z553,(R (R Z5236 u38 38) u102 102),Z553,Z553⟩,⟨(R u84 Z1422 84),(R (R Z5628 u45 45) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z6224,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7535 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z5339,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1614,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1614,Z1614⟩,⟨(R (R Z2821 u102 102) u117 117),Z6414,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z5453,Z1027,Z1027⟩,⟨Z1848,(R Z5853 u117 117),Z1848,Z1848⟩,⟨(R u121 Z3056 121),Z6656,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4871,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5552 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u108 108),(R Z6062 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3355,Z6958,Z3355,Z3355⟩⟩,⟨⟨Z589,(R (R (R Z5260 u38 38) u45 45) u102 102),Z589,Z589⟩,⟨Z1443,(R Z5647 u117 117),Z1443,Z1443⟩,⟨Z2596,Z6294,Z2596,Z2596⟩,⟨Z3591,Z7661,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),Z5361,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2850,Z6462,Z2850,Z2850⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4795 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5483 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5869 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),Z6739,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4892,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5578,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),Z6120,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R Z7072 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z631 78),Z5298,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5673 u48 48),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2655,Z6330,Z2655,Z2655⟩,⟨Z3645,(R (R Z7765 u28 28) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z887 u20 20),(R Z5391 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1754,(R (R Z5751 u38 38) u102 102),Z1754,Z1754⟩,⟨Z2914,Z6504,Z2914,Z2914⟩,Z4039⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4815 u38 38) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1132 7),Z5502,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5980,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3257,(R (R Z6844 u28 28) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R Z518 u15 15),Z5209,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1363 u28 28),Z5596,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u79 Z2437 79),Z6182,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3472,(R Z7248 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5315,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1568,(R Z5692 u48 48),Z1568,Z1568⟩,⟨(R u52 Z2674 52),Z6372,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3754⟩,⟨⟨Z909,Z5411,Z909,Z909⟩,⟨Z1791,Z5810,Z1791,Z1791⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4547 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1004 84),Z5437,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1828 52),(R (R Z5839 u48 48) u117 117),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3022 57),(R Z6614 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4847,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1207 u20 20),Z5526,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6026,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3323,Z6896,Z3323,Z3323⟩⟩,⟨⟨Z561,(R Z5243 u117 117),Z561,Z561⟩,⟨Z1426,(R Z5635 u48 48),Z1426,Z1426⟩,⟨(R u57 Z2524 57),Z6244,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7579,Z3550,Z3550⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5346,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1637,(R (R Z5723 u38 38) u102 102),Z1637,Z1637⟩,⟨Z2828,Z6428,Z2828,Z2828⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5458 u38 38) u102 102),Z1049,Z1049⟩,⟨(R Z1867 u116 116),(R Z5857 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3060 121),(R Z6674 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4877 u45 45),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1270 121),(R Z5560 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u108 108),Z6074,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,Z6976,Z3373,Z3373⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5264 u38 38) u102 102) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5651,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),Z6304,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3609,(R (R Z7693 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6476,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5488 u48 48),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5954,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R Z6754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4897,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1325,(R Z5582 u117 117),Z1325,Z1325⟩,⟨Z2347,(R Z6132 u28 28),Z2347,Z2347⟩,⟨Z3428,Z7119,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z679 78),Z5302,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1544 126),Z5679,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2659,Z6340,Z2659,Z2659⟩,⟨Z3663,Z7777,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z892 84),(R Z5396 u45 45),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u106 106),(R Z5795 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2927 u116 116),Z6512,(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4823,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5990 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3291 126),(R Z6859 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 Z525 79),(R Z5214 u45 45),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1368,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1368,Z1368⟩,⟨(R u79 Z2446 79),Z6190,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3500,(R Z7261 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5320 u48 48),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1578 u15 15),Z5696,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u52 Z2683 52),Z6380,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3775⟩,⟨⟨Z932,Z5416,Z932,Z932⟩,⟨Z1805,(R (R Z5817 u45 45) u48 48),Z1805,Z1805⟩,⟨(R u121 Z2956 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4427 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),Z5441,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1832 52),(R (R Z5843 u48 48) u117 117),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4853 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5531,Z1223,Z1223⟩,⟨Z2196,Z6044,Z2196,Z2196⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨Z574,(R Z5250 u45 45),Z574,Z574⟩,⟨(R u84 Z1431 84),(R Z5639 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),Z6260,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7592 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z796 78),Z5351,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1654,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1654,Z1654⟩,⟨Z2833,Z6440,Z2833,Z2833⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5462 u38 38) u102 102),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6698 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4883 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5566 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2246 42),(R Z6086 u108 108),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3382,Z7019,Z3382,Z3382⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5278 u48 48),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1495,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1495,Z1495⟩,⟨(R u52 Z2619 52),(R Z6312 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3615,(R (R Z7737 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5370 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5743 u38 38) u102 102) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,Z6484,Z2878,Z2878⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4804,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z5494,Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),(R Z6783 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z490 u106 106),Z4901,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R (R Z5587 u38 38) u102 102),Z1338,Z1338⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6150,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,⟨Z3441,Z7191,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z684 78),Z5306,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1554,(R Z5684 u45 45),Z1554,Z1554⟩,⟨(R Z2663 u116 116),Z6356,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3696,Z7798,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z901 84),(R Z5401 u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,(R Z5800 u48 48),Z1770,Z1770⟩,⟨(R u57 Z2939 57),Z6522,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4289⟩⟩,⟨⟨⟨Z247,(R (R Z4827 u38 38) u102 102),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5510 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5998,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3301 126),Z6884,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z535,Z5220,Z535,Z535⟩,⟨Z1384,(R (R Z5605 u38 38) u102 102),Z1384,Z1384⟩,⟨Z2490,Z6200,Z2490,Z2490⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5326,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1586,Z5700,Z1586,Z1586⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6398,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3783⟩,⟨⟨(R Z941 u20 20),Z5422,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5823 u45 45),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2960 121),(R Z6568 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4681,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5449,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1836,(R (R Z5847 u48 48) u117 117),Z1836,Z1836⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4857 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5537 u38 38) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨Z3341,Z6919,Z3341,Z3341⟩⟩,⟨⟨Z580,Z5255,Z580,Z580⟩,⟨(R u84 Z1435 84),(R Z5643 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,Z6276,Z2560,Z2560⟩,⟨Z3574,(R Z7601 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z5356 u48 48),Z811,Z811⟩,⟨Z1658,(R (R (R Z5731 u38 38) u45 45) u102 102),Z1658,Z1658⟩,⟨Z2840,Z6452,Z2840,Z2840⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4790,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5479,Z1077,Z1077⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5865 u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6731,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z440,(R Z4888 u48 48),Z440,Z440⟩,⟨Z1288,Z5574,Z1288,Z1288⟩,⟨(R u42 Z2257 42),Z6110,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z5288 u45 45) u117 117),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1499,(R (R Z5660 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2629,Z6322,Z2629,Z2629⟩,⟨Z3633,(R Z7753 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z881,Z5384,Z881,Z881⟩,⟨Z1712,(R (R (R Z5747 u38 38) u102 102) u117 117),Z1712,Z1712⟩,⟨(R u52 Z2897 52),(R Z6496 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z3999⟩⟩,⟨⟨⟨Z163,Z4811,Z163,Z163⟩,⟨Z1125,Z5498,Z1125,Z1125⟩,⟨(R (R Z2052 u38 38) u48 48),Z5972,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6823,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z509,(R (R Z5197 u38 38) u102 102),Z509,Z509⟩,⟨Z1355,Z5592,Z1355,Z1355⟩,⟨Z2430,Z6174,Z2430,Z2430⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5310,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1560,(R Z5688 u48 48),Z1560,Z1560⟩,⟨(R u52 Z2668 52),(R Z6364 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3718⟩,⟨⟨(R u84 Z905 84),Z5406,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z5804,Z1787,Z1787⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6536 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4347⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4836,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1191,Z5515,Z1191,Z1191⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),Z6888,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z547,(R Z5227 u45 45),Z547,Z547⟩,⟨Z1391,Z5623,Z1391,Z1391⟩,⟨(R (R Z2503 u108 108) u110 110),Z6212,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3522,(R Z7440 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z758,(R Z5333 u48 48),Z758,Z758⟩,⟨(R u79 Z1595 79),(R Z5704 u117 117),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6406,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3799⟩,⟨⟨(R u84 Z947 84),Z5426,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1820,(R Z5829 u45 45),Z1820,Z1820⟩,⟨(R u121 Z2964 121),Z6582,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4519 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4539 u38 38) u102 102) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),Z5434,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R Z5835 u45 45),Z1825,Z1825⟩,⟨(R u57 Z3019 57),Z6600,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4843,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1204 u20 20),Z5520,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6016 u108 108),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨Z555,(R Z5239 u45 45),Z555,Z555⟩,⟨Z1423,(R Z5629 u45 45),Z1423,Z1423⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7538,Z3546,Z3546⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z5340,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5720 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z6416,Z2825,Z2825⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4769,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5455 u38 38) u102 102),Z1032,Z1032⟩,⟨Z1851,Z5854,Z1851,Z1851⟩,⟨(R u121 Z3057 121),(R Z6658 u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4873,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z5553,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u108 108),(R Z6064 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3357,(R Z6961 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z593,(R (R (R Z5261 u38 38) u48 48) u102 102),Z593,Z593⟩,⟨Z1458,(R Z5648 u117 117),Z1458,Z1458⟩,⟨Z2605,Z6296,Z2605,Z2605⟩,⟨Z3593,(R Z7663 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z825 1),Z5362,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1677 1),(R (R (R Z5736 u38 38) u48 48) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2856,Z6468,Z2856,Z2856⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4796,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5484 u45 45) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5870 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),(R Z6744 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4893,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1316,Z5579,Z1316,Z1316⟩,⟨(R Z2344 u110 110),Z6122,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3424,(R Z7078 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z632 78),(R Z5299 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1539 126),Z5674,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2656,Z6332,Z2656,Z2656⟩,⟨Z3647,Z7769,Z3647,Z3647⟩⟩,⟨⟨(R Z888 u20 20),(R Z5392 u45 45),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5752 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2924,Z6506,Z2924,Z2924⟩,Z4041⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4819 u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1135 7),(R Z5503 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5984,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3258,(R Z6852 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z519 u15 15),Z5210,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1364 u28 28),Z5597,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2439,Z6184,Z2439,Z2439⟩,⟨Z3488,(R Z7251 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5316 u38 38) u102 102),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1571,Z5693,Z1571,Z1571⟩,⟨(R u52 Z2677 52),Z6374,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3756⟩,⟨⟨Z910,(R Z5412 u117 117),Z910,Z910⟩,⟨Z1793,(R Z5811 u117 117),Z1793,Z1793⟩,⟨(R u121 Z2953 121),(R Z6546 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4599,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),Z5438,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1829,(R Z5840 u48 48),Z1829,Z1829⟩,⟨(R u57 Z3029 57),Z6620,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4848,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),Z5527,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6028,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3324,(R Z6897 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z564,Z5245,Z564,Z564⟩,⟨Z1427,(R Z5636 u48 48),Z1427,Z1427⟩,⟨(R u57 Z2525 57),Z6248,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z790 79),Z5347,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1638,(R (R Z5724 u38 38) u102 102),Z1638,Z1638⟩,⟨Z2829,Z6432,Z2829,Z2829⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R Z5459 u38 38) u102 102),Z1054,Z1054⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5858 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3071,Z6680,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4879 u45 45) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5561 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z6076,Z2241,Z2241⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5265 u38 38) u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5652,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2611,Z6306,Z2611,Z2611⟩,⟨Z3610,(R Z7696 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5367 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R (R Z5740 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),(R Z6478 u108 108),(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5489 u48 48),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z6755,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4898 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,(R Z5583 u117 117),Z1328,Z1328⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3430,(R Z7128 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z680 78),(R Z5303 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5680 u45 45) u48 48),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2660 u116 116),Z6348,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3689,(R Z7778 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z894 84),(R Z5397 u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5796 u48 48),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2928,Z6514,Z2928,Z2928⟩,Z4229⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4824,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5507,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5992 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3292 126),Z6864,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u79 Z526 79),(R Z5215 u48 48),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1370,(R (R Z5602 u38 38) u102 102),Z1370,Z1370⟩,⟨(R Z2448 u103 103),Z6192,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3501,(R Z7274 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5321,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1580,Z5697,Z1580,Z1580⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6382,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3776⟩,⟨⟨Z935,Z5418,Z935,Z935⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5818 u45 45) u48 48),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2957 121),(R (R Z6556 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4649 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5443 u38 38) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1833,(R Z5844 u48 48),Z1833,Z1833⟩,⟨(R u57 Z3033 57),Z6634,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4854 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R (R (R Z5534 u38 38) u45 45) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z3333,Z6905,Z3333,Z3333⟩⟩,⟨⟨Z575,(R Z5251 u48 48),Z575,Z575⟩,⟨Z1432,Z5640,Z1432,Z1432⟩,⟨(R u121 Z2547 121),Z6264,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R (R Z7593 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5352 u38 38) u102 102),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1655,(R (R (R (R Z5728 u38 38) u45 45) u102 102) u117 117),Z1655,Z1655⟩,⟨Z2836,Z6446,Z2836,Z2836⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5463 u38 38) u102 102),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5862,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z3119 u116 116),(R Z6700 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4884 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5569 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,Z6100,Z2250,Z2250⟩,⟨Z3384,Z7035,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),Z5279,(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨Z1496,(R (R Z5657 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u52 Z2620 52),Z6316,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3616,(R Z7740 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z859,(R (R Z5371 u38 38) u102 102),Z859,Z859⟩,⟨(R u65 Z1703 65),(R (R Z5744 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2884 52),Z6490,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4807,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5495 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6784,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z493,Z4902,Z493,Z493⟩,⟨Z1339,Z5589,Z1339,Z1339⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6154 u108 108),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3443,(R Z7192 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z689 78),(R Z5307 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1555,(R Z5685 u45 45),Z1555,Z1555⟩,⟨(R Z2664 u116 116),Z6358,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3708,(R Z7799 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z902 84),(R Z5402 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z5801 u48 48),Z1771,Z1771⟩,⟨(R u57 Z2940 57),Z6524,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4291⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4829,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),Z5512,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z6000,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6885,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 Z538 79),Z5221,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1388,(R (R Z5606 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2500,Z6202,Z2500,Z2500⟩,⟨Z3517,(R (R Z7358 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5327,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u79 Z1589 79),Z5701,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2735,Z6400,Z2735,Z2735⟩,Z3793⟩,⟨⟨(R Z942 u20 20),(R Z5423 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5825 u45 45),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2961 121),Z6572,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4471 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5450 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1837 52),(R Z5850 u48 48),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z3047 121),Z6650,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4858 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R (R Z5539 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨Z583,Z5256,Z583,Z583⟩,⟨(R u84 Z1437 84),Z5644,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u52 Z2564 52),(R Z6280 u108 108),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3575,(R (R Z7648 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),Z5357,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1659,Z1659⟩,⟨Z2842,(R Z6456 u28 28),Z2842,Z2842⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4792 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z5480,Z1079,Z1079⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5866,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6733,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u42 Z450 42),Z4889,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5575,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2258 42),Z6112,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3390,Z7044,Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5289 u45 45),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u126 Z1530 126),(R (R Z5661 u38 38) u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2632,Z6324,Z2632,Z2632⟩,⟨Z3635,(R (R Z7755 u28 28) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z882,Z5387,Z882,Z882⟩,⟨(R u42 Z1726 42),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2907,Z6498,Z2907,Z2907⟩,(R (R Z4005 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4812,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1126,(R Z5499 u117 117),Z1126,Z1126⟩,⟨(R Z2053 u38 38),Z5974,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6830,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),Z5199,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1358,Z5593,Z1358,Z1358⟩,⟨(R u79 Z2431 79),Z6176,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3469,(R Z7228 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5312,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1562,(R (R Z5689 u48 48) u117 117),Z1562,Z1562⟩,⟨(R u52 Z2669 52),Z6366,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3719⟩,⟨⟨(R u84 Z906 84),Z5407,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨(R u121 Z2949 121),(R Z6538 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4371⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4837,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1196,Z5516,Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z6008,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6889,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z548,(R Z5231 u117 117),Z548,Z548⟩,⟨Z1392,Z5624,Z1392,Z1392⟩,⟨(R Z2504 u110 110),Z6216,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3527,(R (R Z7449 u28 28) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z775,Z5334,Z775,Z775⟩,⟨(R u79 Z1598 79),Z5705,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u126 Z2809 126),Z6408,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3800⟩,⟨⟨(R u84 Z952 84),(R Z5427 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1821 52),(R Z5831 u45 45),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4521 u38 38) u45 45) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4543 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1001 84),(R Z5435 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1826 52),(R Z5836 u45 45),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z3020 57),Z6602,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z313 7),Z4844,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1205 u20 20),(R (R Z5521 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6018,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨Z557,(R Z5240 u48 48),Z557,Z557⟩,⟨Z1424,(R Z5631 u45 45),Z1424,Z1424⟩,⟨(R u57 Z2518 57),Z6236,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7568 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5341 u38 38) u102 102),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5721 u38 38) u102 102) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2826,Z6422,Z2826,Z2826⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4771,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1038,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1038,Z1038⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R u121 Z3058 121),Z6664,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5558,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z6968,Z3359,Z3359⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5262 u38 38) u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1461,(R Z5649 u117 117),Z1461,Z1461⟩,⟨(R Z2607 u116 116),Z6298,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3594,(R Z7674 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5364 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5737 u38 38) u48 48) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2872 u103 103) u117 117),Z6472,(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4797,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5485 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5871 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3199 126),Z6749,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z469,Z4895,Z469,Z469⟩,⟨Z1317,Z5580,Z1317,Z1317⟩,⟨(R Z2345 u110 110),Z6126,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,(R Z7097 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z635 78),Z5300,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1541 126),Z5677,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2657,(R Z6334 u108 108),Z2657,Z2657⟩,⟨Z3649,Z7771,Z3649,Z3649⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5393 u45 45) u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5790 u45 45),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2925 u116 116),Z6508,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4043⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4820,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1137 7),(R Z5504 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5986,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3259,Z6856,Z3259,Z3259⟩⟩,⟨⟨Z522,(R (R Z5211 u38 38) u102 102),Z522,Z522⟩,⟨(R Z1365 u28 28),(R (R Z5599 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u79 Z2440 79),Z6186,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3491,(R (R Z7253 u28 28) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5318,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1574 u15 15),(R Z5694 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u52 Z2678 52),Z6376,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3757⟩,⟨⟨Z915,(R Z5414 u117 117),Z915,Z915⟩,⟨Z1794,Z5814,Z1794,Z1794⟩,⟨(R u121 Z2954 121),(R Z6548 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4607 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1008 84),(R Z5439 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u52 Z1830 52),(R Z5841 u48 48),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z3030 57),Z6626,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4850 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5529,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,Z6036,Z2189,Z2189⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R Z569 u28 28),Z5246,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1428 84),(R Z5637 u48 48),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2535 121),Z6252,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z791 79),(R Z5348 u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1649,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1649,Z1649⟩,⟨Z2830,(R Z6434 u108 108),Z2830,Z2830⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4780 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5460 u38 38) u102 102) u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5859 u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u52 Z3079 52),Z6686,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4880 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R (R Z5562 u45 45) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2244 42),Z6078,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3376,(R (R Z6997 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5266 u38 38) u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5654 u38 38) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z6308,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,(R Z7701 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5368 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z5741 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6480 u108 108),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R Z5491 u48 48),Z1112,Z1112⟩,⟨(R u7 Z1993 7),Z5958,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z6760 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z480,(R Z4899 u117 117),Z480,Z480⟩,⟨Z1336,Z5584,Z1336,Z1336⟩,⟨Z2418,Z6138,Z2418,Z2418⟩,⟨Z3433,(R (R Z7133 u28 28) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u78 Z681 78),Z5304,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5681 u45 45),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2661 u116 116),Z6352,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3690,(R Z7787 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z897,(R Z5398 u48 48),Z897,Z897⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5798 u48 48) u117 117),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2929 u116 116),Z6516,(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R (R Z4269 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4825,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5508,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5994,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3293 126),(R Z6865 u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z529,Z5216,Z529,Z529⟩,⟨Z1372,(R (R Z5603 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2488,(R Z6194 u28 28),Z2488,Z2488⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5323 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u79 Z1582 79),(R Z5698 u117 117),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6386 u108 108),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,Z3780⟩,⟨⟨(R Z938 u20 20),Z5419,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5821 u45 45) u48 48),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2958 121),(R Z6560 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4437 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4651 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5447 u48 48),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1834 52),(R Z5845 u48 48),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z3034 57),Z6636,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4855 u38 38) u102 102) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5535 u38 38) u48 48) u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2202,Z6048,Z2202,Z2202⟩,⟨Z3337,Z6910,Z3337,Z3337⟩⟩,⟨⟨Z577,Z5252,Z577,Z577⟩,⟨Z1433,Z5641,Z1433,Z1433⟩,⟨(R u121 Z2548 121),Z6268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z800 78),Z5354,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1656,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1656,Z1656⟩,⟨Z2837,Z6448,Z2837,Z2837⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4787,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5476,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z1897 u45 45),(R Z5863 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z3120 u108 108),Z6708,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4886 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5572,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,Z6102,Z2252,Z2252⟩,⟨Z3385,Z7038,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u45 45),Z5283,(R (R (R Z623 u14 14) u15 15) u45 45),(R (R (R Z623 u14 14) u15 15) u45 45)⟩,⟨Z1497,(R (R Z5658 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u52 Z2623 52),Z6318,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3619,(R (R Z7744 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z864,(R (R Z5372 u38 38) u102 102),Z864,Z864⟩,⟨(R u65 Z1704 65),(R (R Z5745 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2885 52),Z6492,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z3983⟩⟩,⟨⟨⟨Z141,(R Z4809 u117 117),Z141,Z141⟩,⟨Z1123,Z5496,Z1123,Z1123⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨Z3211,(R Z6789 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z496,Z4903,Z496,Z496⟩,⟨Z1340,(R Z5590 u45 45),Z1340,Z1340⟩,⟨(R (R Z2427 u15 15) u45 45),Z6166,(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3445,Z7193,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z690 78),(R Z5308 u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1557,(R Z5686 u45 45),Z1557,Z1557⟩,⟨Z2665,Z6360,Z2665,Z2665⟩,⟨Z3713,(R Z7808 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z903 84),Z5403,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5802,Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6530,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4319⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4832,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1182,(R Z5513 u45 45),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z6886,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z543 u67 67),Z5222,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1389,(R Z5618 u48 48),Z1389,Z1389⟩,⟨(R (R Z2501 u108 108) u110 110),Z6204,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3519,(R Z7413 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5328,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1591 79),(R Z5702 u117 117),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6402,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3794⟩,⟨⟨Z943,(R Z5424 u48 48),Z943,Z943⟩,⟨Z1818,(R Z5826 u45 45),Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z6576,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4485 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4697,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5451,Z1023,Z1023⟩,⟨(R u52 Z1838 52),(R Z5851 u48 48),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z3048 121),Z6652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4869 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R (R Z5540 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨Z584,Z5257,Z584,Z584⟩,⟨(R u84 Z1438 84),Z5645,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u52 Z2576 52),Z6284,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3579,(R Z7656 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z817 1),Z5358,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2843,Z6458,Z2843,Z2843⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5481 u45 45) u48 48),Z1082,Z1082⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5867,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6737,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4890 u117 117),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5576,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z3412,(R Z7049 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5292 u48 48),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u126 Z1533 126),(R (R Z5662 u38 38) u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2651,Z6326,Z2651,Z2651⟩,⟨Z3642,(R (R Z7759 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z884,Z5389,Z884,Z884⟩,⟨(R Z1735 u38 38),(R (R (R Z5749 u38 38) u102 102) u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2912,Z6500,Z2912,Z2912⟩,Z4025⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4813,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,Z5500,Z1127,Z1127⟩,⟨(R Z2055 u48 48),Z5976,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6835 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z5202,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1361,(R Z5594 u117 117),Z1361,Z1361⟩,⟨Z2433,Z6178,Z2433,Z2433⟩,⟨Z3470,Z7239,Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5313,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1564,(R Z5690 u48 48),Z1564,Z1564⟩,⟨(R u52 Z2671 52),Z6368,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3722⟩,⟨⟨Z907,Z5409,Z907,Z907⟩,⟨Z1789,Z5806,Z1789,Z1789⟩,⟨(R u121 Z2950 121),(R Z6540 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4379 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R (R Z4838 u38 38) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1197,(R Z5517 u117 117),Z1197,Z1197⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6010,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3315,Z6890,Z3315,Z3315⟩⟩,⟨⟨Z550,Z5234,Z550,Z550⟩,⟨Z1393,(R (R Z5625 u45 45) u48 48),Z1393,Z1393⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6218 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3528,(R Z7491 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z5335,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R Z1601 u87 87),Z5706,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u126 Z2813 126),(R Z6410 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3801⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5429,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1822,(R (R Z5832 u45 45) u117 117),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6586 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4523 u38 38) u45 45) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32204 ok32204)
