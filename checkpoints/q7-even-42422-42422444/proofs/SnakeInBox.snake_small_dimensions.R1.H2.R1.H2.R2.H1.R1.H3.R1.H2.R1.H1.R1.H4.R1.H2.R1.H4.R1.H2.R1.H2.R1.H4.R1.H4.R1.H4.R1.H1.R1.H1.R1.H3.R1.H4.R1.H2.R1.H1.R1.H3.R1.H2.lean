import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412490000317058220056) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 9372026952319524274228) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 1103489670912180246) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 972858889278373908) (lf 17248821441) (lf 17248821441))) (node (node (lf 114359947894924) (lf 900814488306286620) (lf 114359947894924) (lf 114359947894924)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 16845094960) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394327) (lf 15435874332) (lf 119307817394327) (lf 119307817394327)) (node (lf 1468229558448218178) (lf 117661166649416) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16175177957) (lf 87963480621064) (lf 16175177957) (lf 16175177957)) (node (lf 3375481) (lf 1071967769371164710) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 131952938975276) (lf 12013887651) (lf 12013887651)) (node (lf 1071971074416656582) (lf 8855446081551400173658) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 7969687071156861091852) (lf 2023543) (lf 2023543)) (lf 1080963975456096310))) (node (node (node (lf 1597603) (lf 7084387477402337886232) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 6107586587) (lf 137999447097376) (lf 6107586587) (lf 6107586587)) (node (lf 3260681) (lf 7969849205141493235732) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 981883680853491740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866551) (lf 8486511182484352008250) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 138001997611078) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 855771894291660832) (lf 3457353) (lf 3457353))) (node (node (lf 120409073868947) (lf 1117015860944044060) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933703852103) (lf 9371981927318366765128) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090855) (lf 107756703236104) (lf 132507192090855) (lf 132507192090855)) (node (lf 83571943637016) (lf 909835981346619440) (lf 83571943637016) (lf 83571943637016))) (node (node (lf 58827831861283) (lf 7379517383576880857140) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085524113) (lf 9150639029324633423974) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 7010528436916257636364) (lf 16577781975) (lf 16577781975)) (lf 963880280480464968))) (node (node (node (lf 107762072780933) (lf 126454038577176) (lf 107762072780933) (lf 107762072780933)) (node (lf 16711606425) (lf 131953610063926) (lf 16711606425) (lf 16711606425)) (node (lf 69825364451415) (lf 138000118136870) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 7305604289999667413014) (lf 3490073) (lf 3490073))) (node (node (lf 1252030384833749010) (lf 1080963973643681820) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12953575585) (lf 8855337980866691924032) (lf 12953575585) (lf 12953575585)) (node (lf 15504023753) (lf 882782497342062600) (lf 15504023753) (lf 15504023753)) (node (lf 3244383) (lf 7969885240535582031904) (lf 3244383) (lf 3244383))) (node (node (lf 10805829787) (lf 8043591158634331406380) (lf 10805829787) (lf 10805829787)) (node (lf 14564335817) (lf 128657491050586) (lf 14564335817) (lf 14564335817)) (node (lf 202317723713616) (lf 891817184522125320) (lf 202317723713616) (lf 202317723713616)) (node (lf 123154362794012) (lf 8781587032269226901566) (lf 123154362794012) (lf 123154362794012))) (node (node (lf 1351106279510409228) (lf 105565196386356) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775720983) (lf 16442064904) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105595) (lf 675621310516346900) (lf 2105595) (lf 2105595)) (lf 15704612970))) (node (node (node (lf 11611021453) (lf 8855446045267516456984) (lf 11611021453) (lf 11611021453)) (node (lf 103916399583387) (lf 9371972910223507357750) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622460577) (lf 138004682096678) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 882787994900496406) (lf 3440941) (lf 3440941))) (node (node (lf 1253401) (lf 1008911876090232860) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 81370168852488) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 1071975465952673828) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454623) (lf 9371783753541599313964) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713357) (lf 131956831289446) (lf 13624713357) (lf 13624713357)) (node (lf 2007251) (lf 1071975465952673800) (lf 2007251) (lf 2007251)) (lf 864790093830291508)) (node (node (lf 909351) (lf 136351522422836) (lf 909351) (lf 909351)) (node (lf 9076770979996205891734) (lf 1103490769752735756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358887615) (lf 7305631310497920057364) (lf 141304358887615) (lf 141304358887615)) (lf 819738698689249304)))) (node (node (node (node (lf 1106053) (lf 9371720692151699734552) (lf 1106053) (lf 1106053)) (node (lf 12550824099) (lf 8264979114614571089974) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 1103469879971020826) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 7305676346494193844244) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 1008900880973791260) (lf 5570207763) (lf 5570207763)) (node (lf 4362592311) (lf 117660227125306) (lf 4362592311) (lf 4362592311)) (node (lf 15772475619) (lf 1103490773108179006) (lf 15772475619) (lf 15772475619)) (node (lf 3473729) (lf 7305676349792728727578) (lf 3473729) (lf 3473729))) (node (node (lf 14563877013) (lf 17046683676) (lf 14563877013) (lf 14563877013)) (node (lf 118211393167559) (lf 126457259802696) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676909) (lf 936836688792256520) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 1071975465952673830) (lf 3473785) (lf 3473785))) (node (node (lf 55528894275619) (lf 8412697176895033917484) (lf 55528894275619) (lf 55528894275619)) (node (lf 184725470322760) (lf 8855473103149164445786) (lf 184725470322760) (lf 184725470322760)) (node (lf 8121147447) (lf 7305631306099873546252) (lf 8121147447) (lf 8121147447)) (lf 1035930177937129530))) (node (node (node (lf 1409359877) (lf 9371783742546483036184) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578646) (lf 109963377180726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 1103492970118201376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 882786897133862932) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 1080962874132037660) (lf 29139004497941) (lf 29139004497941)) (node (lf 1144019871287689398) (lf 8634112156672061128762) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 13208400242012121219142) (lf 134704133816400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 891800691847512096) (lf 3244363) (lf 3244363))) (node (node (lf 981886983751221386) (lf 1053968763756265500) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 44535120437257) (lf 9372062992111659581512) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735759) (lf 118753161691144) (lf 140203907735759) (lf 140203907735759)) (node (lf 963853892201398296) (lf 972888576092618800) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 129205167022243) (lf 8855256909476329340980) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 9150666053121420951658) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 972854491231944716) (lf 2039929) (lf 2039929)) (lf 1035937874518523976))) (node (node (node (lf 1188989885655097348) (lf 139648178307096) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1581209) (lf 8265105215404137693238) (lf 1581209) (lf 1581209)) (node (lf 1843297) (lf 138001460477990) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7305631311597431685142) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 900822184887795740) (lf 100615582834835) (lf 100615582834835)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 675621309442588680) (lf 1974503) (lf 1974503)) (node (lf 3514795) (lf 130849265991716) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 7084369473998944649260) (lf 12819095707) (lf 12819095707)) (node (lf 181426532737090) (lf 125359358771296) (lf 181426532737090) (lf 181426532737090)) (node (lf 16175194321) (lf 1071961172301299720) (lf 16175194321) (lf 16175194321)) (node (lf 131950455947292) (lf 891820484667686980) (lf 131950455947292) (lf 131950455947292))) (node (node (lf 129753983303820) (lf 8855301945472603127860) (lf 129753983303820) (lf 129753983303820)) (node (lf 103367511432038939215151174) (lf 134703462531080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105581) (lf 7674521155976508391444) (lf 2105581) (lf 2105581)) (lf 1008923973335646294))) (node (node (node (lf 1187975) (lf 8634112137980363456536) (lf 1187975) (lf 1187975)) (node (lf 9224227824150620029098) (lf 9150639002936354357302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 134702925594672) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391797) (lf 7969849206241004863510) (lf 3391797) (lf 3391797))) (node (node (lf 18143619768329) (lf 1116998268757737500) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953940559313576148996) (lf 9371954901322555981888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630361895557480490) (lf 82465922400264) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 118753161773094) (lf 3285391) (lf 3285391))) (node (node (lf 864779649745617040) (lf 8855301941074556616748) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15906414733) (lf 136355146301546) (lf 15906414733) (lf 15906414733)) (node (lf 2023635) (lf 7969660049559096819724) (lf 2023635) (lf 2023635)) (lf 1008905281637974068)) (node (node (lf 62126769446957) (lf 9371909858729212428340) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348809) (lf 1103512759985618956) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153061709118619838) (lf 81366410887188) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 981868287690506264)))) (node (node (node (node (lf 1597573) (lf 7084369463003828371480) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 8855274924974350483510) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 134700509560858) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 891794094777827348) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 1116987273641295900) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 126456320278586) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 1103496271069052996) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7305793443383040573466) (lf 3195205) (lf 3195205))) (node (node (lf 32437539397651) (lf 1008926169741606940) (lf 32437539397651) (lf 32437539397651)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574827) (lf 3221520392) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 7969885246033140170794) (lf 3219847) (lf 3219847))) (node (node (lf 10773132750418740527108) (lf 8634103141776224976940) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15101206735) (lf 9372026973210245202010) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 76968364376076) (lf 7986798679) (lf 7986798679)) (lf 12886040640))) (node (node (node (lf 2483134469) (lf 9150449835259330035736) (lf 2483134469) (lf 2483134469)) (node (lf 16577388695) (lf 9150485880549023481910) (lf 16577388695) (lf 16577388695)) (node (lf 1126020317460381850) (lf 16441983012) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277077) (lf 891794096388620308) (lf 3277077) (lf 3277077))) (node (node (lf 83572884127876) (lf 864791188308672540) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581121) (lf 9371999934020294885434) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 1103512765085892696) (lf 15504007367) (lf 15504007367)) (node (lf 3342673) (lf 891800691847594016) (lf 3342673) (lf 3342673))) (node (node (lf 2214830107) (lf 1117021358502264860) (lf 2214830107) (lf 2214830107)) (node (lf 12101460473106039095304) (lf 126458199326806) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203773452495) (lf 104457765781512) (lf 140203773452495) (lf 140203773452495)) (node (lf 1116976279532273688) (lf 7305793463174249873470) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 8633913990596238000266) (lf 102266661453876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 134699569741832) (lf 14698602707) (lf 14698602707)) (node (lf 25233924184) (lf 7305793435686459179020) (lf 25233924184) (lf 25233924184)) (lf 1144024265575612488))) (node (node (node (lf 1269899) (lf 8634040080386325397528) (lf 1269899) (lf 1269899)) (node (lf 1116998272919437464) (lf 8265123229802647207990) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332690018337) (lf 134703730999334) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 82466593603606) (lf 3244321) (lf 3244321))) (node (node (lf 100615985488019) (lf 1053944574500093980) (lf 100615985488019) (lf 100615985488019)) (node (lf 13356277955) (lf 128655746220096) (lf 13356277955) (lf 13356277955)) (node (lf 16175112393) (lf 81366410756104) (lf 16175112393) (lf 16175112393)) (node (lf 3424613) (lf 1071961172301299748) (lf 3424613) (lf 3424613))) (node (node (lf 35736342732825) (lf 8633895976193365557292) (lf 35736342732825) (lf 35736342732825)) (node (lf 15772246211) (lf 136354475212896) (lf 15772246211) (lf 15772246211)) (node (lf 974947) (lf 107758448312328) (lf 974947) (lf 974947)) (node (lf 11543830572) (lf 972886377472131142) (lf 11543830572) (lf 11543830572))) (node (node (lf 401451) (lf 9371846808334429126708) (lf 401451) (lf 401451)) (node (lf 119311441748119) (lf 134704670638088) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941693) (lf 7231817312605183361044) (lf 1941693) (lf 1941693)) (lf 1144031962157006934))) (node (node (node (lf 1695883) (lf 9371999915328597213208) (lf 1695883) (lf 1695883)) (node (lf 9224227823600260169882) (lf 9372062982216054931510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 138001997414448) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7674737329858134196246) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233365) (lf 1035937872303685660) (lf 48930482233365) (lf 48930482233365)) (node (lf 13490495621) (lf 9150620994035402981440) (lf 13490495621) (lf 13490495621)) (node (lf 9224444023324234498250) (lf 891795194289242120) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457393) (lf 891820483057057830) (lf 3457393) (lf 3457393))) (node (node (lf 8265006124671624741008) (lf 8043681230626878980140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129755929673868) (lf 139654620758136) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056371) (lf 6272568601973985820684) (lf 2056371) (lf 2056371)) (lf 12214919222)) (node (node (lf 3959857203) (lf 9150566944242804670516) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 137998641790996) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067249) (lf 936830091722522644) (lf 17249067249) (lf 17249067249)) (lf 1053925882802176024)))) (node (node (node (node (lf 1204363) (lf 8633895965198249279512) (lf 1204363) (lf 1204363)) (node (lf 12685058227) (lf 7896071254737473241142) (lf 12685058227) (lf 12685058227)) (node (lf 1794139) (lf 1103490770692259866) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 1071938082557001748) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 864790088797028380) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 139650460008506) (lf 140200686117051) (lf 140200686117051)) (node (lf 195719848542276) (lf 1103492972668338246) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 972862188216320026) (lf 3211591) (lf 3211591))) (node (node (lf 1270064576834265106) (lf 1080983764853276700) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 118753161674760) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 891820483057057840) (lf 3408255) (lf 3408255))) (node (node (lf 6912663591) (lf 9371999926323713490988) (lf 6912663591) (lf 6912663591)) (node (lf 16174948553) (lf 9150639028225121796196) (lf 16174948553) (lf 16174948553)) (node (lf 16712130775) (lf 891789696731234316) (lf 16712130775) (lf 16712130775)) (lf 1080969473014235200))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (node (lf 12953510041) (lf 123157516910646) (lf 12953510041) (lf 12953510041)) (node (lf 191321466421276) (lf 16844718116) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277079) (lf 7969930269934786052116) (lf 3277079) (lf 3277079))) (node (node (lf 98966248267908) (lf 981884780365135900) (lf 98966248267908) (lf 98966248267908)) (node (lf 1441187619047604256) (lf 109964048269376) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526599) (lf 693631310173929480) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 8781505950983259668512) (lf 3359063) (lf 3359063))) (node (node (lf 2214830101) (lf 1144050653250650140) (lf 2214830101) (lf 2214830101)) (node (lf 14027399367) (lf 139652339056726) (lf 14027399367) (lf 14027399367)) (node (lf 1144046262788341966) (lf 114354578391048) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 102263641554972) (lf 7674737351848366751806) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 26941055131661) (lf 8486340042399976734772) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 137999446966280) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 7969885229540465754124) (lf 2089211) (lf 2089211)) (lf 15033524320))) (node (node (node (lf 1206988891270258692) (lf 8634058094784834912280) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1414164371814629402) (lf 9371927874227233570870) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 134704670638118) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 891795194289373206) (lf 3227941) (lf 3227941))) (node (node (lf 7895918115861830975622) (lf 900825483422728220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624729795) (lf 8043744292016778559552) (lf 13624729795) (lf 13624729795)) (node (lf 2040049) (lf 882786895388639240) (lf 2040049) (lf 2040049)) (node (lf 3408231) (lf 972886377069330468) (lf 3408231) (lf 3408231))) (node (node (lf 1297071879269613592) (lf 7084387488397454164012) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 14027415749) (lf 131956697071716) (lf 14027415749) (lf 14027415749)) (node (lf 679987) (lf 1071965570347876360) (lf 679987) (lf 679987)) (node (lf 981879286095626284) (lf 972891875030270032) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 352295) (lf 125356405981236) (lf 352295) (lf 352295)) (node (lf 118211661586583) (lf 137998104821772) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438225983) (lf 693635712783958036) (lf 69826438225983) (lf 69826438225983)) (lf 1080990363466727526))) (node (node (node (lf 927828394321723526) (lf 810742494416699420) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953559221) (lf 8412580091001303466042) (lf 12953559221) (lf 12953559221)) (node (lf 6778806307) (lf 138002668585008) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 8781623039076013375510) (lf 3391803) (lf 3391803))) (node (node (lf 10330573011789929414664) (lf 14362001436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 47833655337027) (lf 9371999937318829768768) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177963) (lf 82469680496648) (lf 16175177963) (lf 16175177963)) (node (lf 3391859) (lf 936857579513495590) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 16040730831) (lf 9371981935014948159574) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 8781325796003048243212) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981884783653765174)) (node (node (lf 3691405347) (lf 9150593965840568942644) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 137998775926806) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018081) (lf 81367081992212) (lf 17249018081) (lf 17249018081)) (lf 6862963498122637312024))))) (node (node (node (node (node (lf 286739) (lf 8633850929201975492632) (lf 286739) (lf 286739)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 1103490770423824406) (lf 136904298930391) (lf 136904298930391)) (node (lf 9482770504547611443392) (lf 1071938082556919828) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1204243) (lf 11543085084) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 8486403096093294919738) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 134706147213360) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 7969714100451206758426) (lf 3375425) (lf 3375425))) (node (node (lf 14563877015) (lf 15704342556) (lf 14563877015) (lf 14563877015)) (node (lf 1468229559387750471) (lf 119860189937736) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1974509) (lf 87964151709704) (lf 1974509) (lf 1974509)) (node (lf 3408249) (lf 972891874627551270) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079)) (lf 1116992772206690358))) (node (node (node (lf 7158066364012550996100) (lf 102264782405656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638307581975) (lf 8633941017687197483062) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107521051) (lf 1130507970812559392) (lf 6107521051) (lf 6107521051)) (node (lf 3293449) (lf 7305793440084505690132) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 1008905279020367900) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 8634085135074296856634) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099008066820260036) (lf 1103496271471706186) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490121) (lf 936836688792289312) (lf 3490121) (lf 3490121))) (node (node (lf 837756402512576650) (lf 1144037459110920220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 44535120453641) (lf 8855491107652069310536) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735787) (lf 108856349081608) (lf 140203907735787) (lf 140203907735787)) (node (lf 900803497418096664) (lf 936857579513495600) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353681) (lf 9371999958209550696550) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943)) (lf 981894678989979720))) (node (node (node (lf 1237127) (lf 128653061865496) (lf 1237127) (lf 1237127)) (node (lf 1581237) (lf 136351656640566) (lf 1581237) (lf 1581237)) (node (lf 1576312652513886294) (lf 16442064934) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3162395) (lf 720658406167543830) (lf 3162395) (lf 3162395))) (node (node (lf 1252047977019793426) (lf 1116992771199516700) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12953559201) (lf 9150485886046581620800) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 891789696731021320) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 7969930276531855818784) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 8486313016404165951532) (lf 10805829783) (lf 10805829783)) (node (lf 972891882211819716) (lf 131956025983066) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 202317723713584) (lf 936853181466918920) (lf 202317723713584) (lf 202317723713584)) (node (lf 125353386082332) (lf 972881979425620030) (lf 125353386082332) (lf 125353386082332))) (node (node (lf 103915460059277) (lf 8043645206227906461748) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 16844718088) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 675621311187435540) (lf 2056429) (lf 2056429)) (lf 16107233392))) (node (node (node (lf 11610988677) (lf 9371954879332323426328) (lf 11610988677) (lf 11610988677)) (node (lf 105015911276715) (lf 8855473083357955145782) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345441441) (lf 134701583302698) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457325) (lf 891795194289455126) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768341) (lf 1035933474257109020) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 8634058116775067467840) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1071938082556772360) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 104457765781542) (lf 3441003) (lf 3441003))) (node (node (lf 123705863905425) (lf 7379562415175108132908) (lf 123705863905425) (lf 123705863905425)) (node (lf 15906513093) (lf 136354877866086) (lf 15906513093) (lf 15906513093)) (node (lf 2007219) (lf 666609713215078412) (lf 2007219) (lf 2007219)) (lf 900818890580885556)) (node (node (lf 909375) (lf 139650057355316) (lf 909375) (lf 909375)) (node (lf 1108004270018969750) (lf 1103492968776024076) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204310388927) (lf 7674566191972782178324) (lf 140204310388927) (lf 140204310388927)) (lf 864774695634042904)))) (node (node (node (node (lf 1138821) (lf 6715425574329711493144) (lf 1138821) (lf 1138821)) (node (lf 12550824083) (lf 8412553067204515938358) (lf 12550824083) (lf 12550824083)) (node (lf 123709622395033) (lf 134700509462554) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 7674611227969055965204) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1035922479140667420) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 119859250413626) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 1103496270666399806) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 891797393312710682) (lf 3522881) (lf 3522881))) (node (node (lf 14563942553) (lf 1008923970718318620) (lf 14563942553) (lf 14563942553)) (node (lf 127008023060679) (lf 128656283091016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941677) (lf 972865486348091400) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 891806189405732906) (lf 3506553) (lf 3506553))) (node (node (lf 29140078338053) (lf 9150566939844758159404) (lf 29140078338053) (lf 29140078338053)) (node (lf 184725470445649) (lf 9371981937213971415130) (lf 184725470445649) (lf 184725470445649)) (node (lf 8523800679) (lf 7969714092754625363980) (lf 8523800679) (lf 8523800679)) (lf 1080966174210916410))) (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (node (lf 11437512780695877238806) (lf 8043681236124437119030) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 137453652033738) (lf 1103496268653133856) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244301) (lf 8781532965983954173972) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465157) (lf 1116991671687872540) (lf 29139004465157) (lf 29139004465157)) (node (lf 1144019871287689374) (lf 9150620990736868098106) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13208400242012121219110) (lf 138002668699728) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 936836688792305696) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 1080990361923141660) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933166948361) (lf 119861129461846) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485287) (lf 6308544520) (lf 140203773485287) (lf 140203773485287)) (node (lf 1008889888475185176) (lf 972891874627551280) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 837764100167843978) (lf 9371765743541136310324) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151171) (lf 9372026982006338224234) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 76972122570764) (lf 206716307161176) (lf 206716307161176)) (lf 1053952273028038728))) (node (node (node (lf 145140366778372) (lf 8043744270026546003992) (lf 145140366778372) (lf 145140366778372)) (node (lf 2040001) (lf 8486466144289054965814) (lf 2040001) (lf 2040001)) (node (lf 6510338137) (lf 134703328296998) (lf 6510338137) (lf 6510338137)) (node (lf 3391773) (lf 7674566193072293806102) (lf 3391773) (lf 3391773))) (node (node (lf 118207768879251) (lf 12482723868) (lf 118207768879251) (lf 118207768879251)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 693635708220506120) (lf 2040039) (lf 2040039)) (node (lf 3539297) (lf 108856349163556) (lf 3539297) (lf 3539297))) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 14698537163) (lf 126458870415456) (lf 14698537163) (lf 14698537163)) (node (lf 16175177937) (lf 891820483057057800) (lf 16175177937) (lf 16175177937)) (node (lf 136348502523932) (lf 7969930296323065118788) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 1062952877763674252) (lf 9371810779537410097204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151126) (lf 138001997414408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105533) (lf 7969669061156398088212) (lf 2105533) (lf 2105533)) (lf 1035945571099918422))) (node (node (node (lf 1302673) (lf 9371981900930087698456) (lf 1302673) (lf 1302673)) (node (lf 9224227824150620029082) (lf 9371999931821271629878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589619360) (lf 138001460478000) (lf 140752589619360) (lf 140752589619360)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233367) (lf 1144019866924613660) (lf 48930482233367) (lf 48930482233367)) (node (lf 13490495683) (lf 8634103152771341254720) (lf 13490495683) (lf 13490495683)) (node (lf 131407411962059) (lf 765694402843820040) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375473) (lf 891817184522125350) (lf 3375473) (lf 3375473))) (node (node (lf 1008894837821472912) (lf 9150449846254446313516) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129756332376260) (lf 139653681234026) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023603) (lf 666609716973174796) (lf 2023603) (lf 2023603)) (lf 1116991672695062580)) (node (node (lf 1369155863667154988) (lf 8265123228703135580212) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 66526963769431) (lf 134700106809364) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153061709118554302) (lf 765693303332306964) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1008889885857382424)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (node (lf 169328347856932) (lf 9150422830154240180278) (lf 169328347856932) (lf 169328347856932)) (node (lf 1117012018962432152) (lf 137999044444186) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3482023) (lf 909808493555744788) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 1144008871808172060) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 128655343566906) (lf 8523341879) (lf 8523341879)) (node (lf 8634112179769926238370) (lf 1103500669115629636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 7453376403172240179226) (lf 3227973) (lf 3227973))) (node (node (lf 50031738724379) (lf 1026940568519524380) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 107756703219720) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 891817184522125360) (lf 3416479) (lf 3416479))) (node (node (lf 10773348923200854310916) (lf 9371972904725949218860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16174948559) (lf 9372063002007264231514) (lf 16174948559) (lf 16174948559)) (node (lf 7986798647) (lf 891789696731217932) (lf 7986798647) (lf 7986798647)) (lf 963875882433953856))) (node (node (node (lf 4630618117) (lf 9371810764144247308312) (lf 4630618117) (lf 4630618117)) (node (lf 1107989974220161174) (lf 9371846809433940754486) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794715) (lf 16844636196) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 8781541973183208931348) (lf 3162391) (lf 3162391))) (node (node (lf 98966248267922) (lf 900819985864507420) (lf 98966248267922) (lf 98966248267922)) (node (lf 35738356162593) (lf 9150666026733141884986) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 138004682096734) (lf 16577847527) (lf 16577847527)) (node (lf 3227987) (lf 936836688792387616) (lf 3227987) (lf 3227987))) (node (node (lf 15944730714125) (lf 1144042956669141020) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039078920) (lf 128657222615126) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1144046262788374758) (lf 107756703318024) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 94567060045852) (lf 7674728344649111994430) (lf 94567060045852) (lf 94567060045852))) (node (node (lf 1053944578863022218) (lf 7896044232040197341236) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134467) (lf 134700240912392) (lf 14430134467) (lf 14430134467)) (node (lf 2040055) (lf 7969876222341210996748) (lf 2040055) (lf 2040055)) (lf 14362402902))) (node (node (node (lf 1400971) (lf 9150548914451132366872) (lf 1400971) (lf 1400971)) (node (lf 1531963) (lf 8412697182392592056374) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 138002265882662) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 891795194289356822) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 1080966172666970140) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 131954281152576) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 765693303332175880) (lf 1974501) (lf 1974501)) (node (lf 3457381) (lf 891820483057057828) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777241) (lf 8855256905078282829868) (lf 53328528777241) (lf 53328528777241)) (node (lf 15772377291) (lf 139653010145376) (lf 15772377291) (lf 15772377291)) (node (lf 974899) (lf 936857579513495560) (lf 974899) (lf 974899)) (node (lf 11543863340) (lf 8781623065464292442182) (lf 11543863340) (lf 11543863340))) (node (node (lf 401447) (lf 117659824472116) (lf 401447) (lf 401447)) (node (lf 135804250415303) (lf 138003205521416) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058959936815292) (lf 7305604288900155785236) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1117015861950873696))) (node (node (node (lf 1302663) (lf 9150666008041444212760) (lf 1302663) (lf 1302663)) (node (lf 12953559227) (lf 7379562422871689527354) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 134703730999344) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7969885235038023893014) (lf 3424567) (lf 3424567))) (node (node (lf 48929945329673) (lf 1053952271081603100) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543813) (lf 9371981922920320254016) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498218) (lf 909809593067159560) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3482023) (lf 972885277557686310) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453030032) (lf 9371846803936382615596) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 129756332327052) (lf 8634058128869695373398) (lf 129756332327052) (lf 129756332327052)) (node (lf 1859795) (lf 675616913140924428) (lf 1859795) (lf 1859795)) (lf 12214951990)) (node (node (lf 3557187619) (lf 9371927873127721943092) (lf 3557187619) (lf 3557187619)) (node (lf 66526426882073) (lf 1130507970007253012) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249067233) (lf 972858889278357524) (lf 17249067233) (lf 17249067233)) (lf 1080947480969052184)))) (node (node (node (node (lf 1597579) (lf 8855256894083166552088) (lf 1597579) (lf 1597579)) (node (lf 12148170901) (lf 8043645207327418089526) (lf 12148170901) (lf 12148170901)) (node (lf 6376087627) (lf 134700912132128) (lf 6376087627) (lf 6376087627)) (node (lf 3178761) (lf 7231979442191768993812) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 900818886352863260) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117047) (lf 8265105217603160948794) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719848542244) (lf 1103496271203270726) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 87963480653856) (lf 3293511) (lf 3293511))) (node (node (lf 102815008776339) (lf 1117012562409111580) (lf 102815008776339) (lf 102815008776339)) (node (lf 44535120453701) (lf 9371927884122838220872) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 93461307244552) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 936856480001851440) (lf 3441023) (lf 3441023))) (node (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 9150666049822886068324) (lf 16175079633) (lf 16175079633)) (node (lf 17114783975) (lf 909804095509151756) (lf 17114783975) (lf 17114783975)) (lf 1116998269764829248))) (node (node (node (lf 10000375941) (lf 119856968712216) (lf 10000375941) (lf 10000375941)) (node (lf 16711688375) (lf 125356540198966) (lf 16711688375) (lf 16711688375)) (node (lf 53332690034775) (lf 134702925594660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 936830092662407188) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 1008906378532012060) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 8043681241621995257920) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 720652908340805640) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 7305793446681575456800) (lf 3277145) (lf 3277145))) (node (node (lf 2214830093) (lf 6715425585324827770924) (lf 2214830093) (lf 2214830093)) (node (lf 14564270279) (lf 123159932829786) (lf 14564270279) (lf 14564270279)) (node (lf 1144045712696983758) (lf 118753161773064) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 109960223064092) (lf 7969885257028256448574) (lf 109960223064092) (lf 109960223064092))) (node (node (lf 24741897609229) (lf 8855274923874838855732) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 16441966600) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056427) (lf 891789698342109196) (lf 2056427) (lf 2056427)) (lf 15301927012))) (node (node (node (lf 147336437276676) (lf 9150566928849641881624) (lf 147336437276676) (lf 147336437276676)) (node (lf 1414162721943142426) (lf 8486511180285328752694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287299617) (lf 16442441766) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 936831191234166806) (lf 3260709) (lf 3260709))) (node (node (lf 7896026202252887867526) (lf 12885426204) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161600707) (lf 8855401031261475225664) (lf 14161600707) (lf 14161600707)) (node (lf 1974473) (lf 891794094777597960) (lf 1974473) (lf 1974473)) (node (lf 3424615) (lf 1071965570347876388) (lf 3424615) (lf 3424615))) (node (node (lf 1297089471455658008) (lf 7379535393577343860780) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15906513099) (lf 136354743648356) (lf 15906513099) (lf 15906513099)) (node (lf 1666396739890462770) (lf 972891874627551240) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035922481355735084) (lf 8781623070961850581072) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 516139) (lf 126455917625396) (lf 516139) (lf 516139)) (node (lf 1108004270019068102) (lf 134699569954828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1720444884563640414) (lf 720657306790133780) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117019160485757030))) (node (node (node (lf 10805715085) (lf 819749693805658140) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 8486367067296275890234) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 134704670638128) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 720660605190799386) (lf 3440955) (lf 3440955))) (node (node (lf 10268893333) (lf 14630469660) (lf 10268893333) (lf 10268893333)) (node (lf 56630687899719) (lf 9150666030031676768320) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 720660604922314760) (lf 15906726117) (lf 15906726117)) (node (lf 3424627) (lf 972886377069330470) (lf 3424627) (lf 3424627))) (node (node (lf 3422855203) (lf 125355869110316) (lf 3422855203) (lf 3422855203)) (node (lf 13893198023) (lf 9150666042126304673878) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 693631310979350540) (lf 2040053) (lf 2040053)) (lf 1008906381149601846)) (node (node (lf 3691405331) (lf 9371954894725486215220) (lf 3691405331) (lf 3691405331)) (node (lf 66526426767385) (lf 134700241125398) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018049) (lf 882786895388786708) (lf 17249018049) (lf 17249018049)) (lf 94568200896536))))) (node (node (node (node (node (lf 548883) (lf 8855211858086892765208) (lf 548883) (lf 548883)) (node (lf 12282388643) (lf 102266795671606) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509721) (lf 1103492969447112726) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 765693303735009300) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 963864884028997660) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 9150485882748046737466) (lf 4362592315) (lf 4362592315)) (node (lf 15369789635) (lf 138004682096688) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 891797393312612378) (lf 3408193) (lf 3408193))) (node (node (lf 10805780629) (lf 16107044892) (lf 10805780629) (lf 10805780629)) (node (lf 1468229559387742274) (lf 123158724870216) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175177901) (lf 882793492458504200) (lf 16175177901) (lf 16175177901)) (node (lf 3424633) (lf 114355518177318) (lf 3424633) (lf 3424633))) (node (node (lf 124256760709283) (lf 139649520484396) (lf 124256760709283) (lf 124256760709283)) (node (lf 62128917192777) (lf 9150612001129799385178) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147495) (lf 720652908743622668) (lf 8121147495) (lf 8121147495)) (lf 900822189115768890))) (node (node (node (lf 1089541) (lf 7896044216647034552344) (lf 1089541) (lf 1089541)) (node (lf 11437260579116744491030) (lf 8855301946572114755638) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905995) (lf 1103489671583268896) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 15944596496403) (lf 1026919677798285340) (lf 15944596496403) (lf 15944596496403)) (node (lf 140200551833759) (lf 9371954898024021098554) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 138002266046538) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 972865486348124192) (lf 3162443) (lf 3162443))) (node (node (lf 981871590588432522) (lf 1035953265466703900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964745) (lf 9371999941716876279880) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090831) (lf 111055640772616) (lf 132507192090831) (lf 132507192090831)) (node (lf 10201653272) (lf 972886377069330480) (lf 10201653272) (lf 10201653272))) (node (node (lf 129204227498147) (lf 8043600170231632674868) (lf 129204227498147) (lf 129204227498147)) (node (lf 8855446076609906933904) (lf 9150666050922397696102) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577650871) (lf 891789696731316236) (lf 16577650871) (lf 16577650871)) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (node (lf 1482905) (lf 139650191573046) (lf 1482905) (lf 1482905)) (node (lf 12913288357932669026390) (lf 16844718118) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195163) (lf 720658406301761558) (lf 3195163) (lf 3195163))) (node (node (lf 1252047979033067543) (lf 1144014369366392860) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1153027620231151776) (lf 9371846814931498893376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081639) (lf 972854491231649800) (lf 16712081639) (lf 16712081639)) (node (lf 3342687) (lf 8781623044573571514400) (lf 3342687) (lf 3342687))) (node (node (lf 12819112095) (lf 9371756731943835041836) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 202317723467824) (lf 972881979022753800) (lf 202317723467824) (lf 202317723467824)) (node (lf 126452897726492) (lf 7674737355146901635140) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 103365704237196) (lf 8265006135112823734324) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232641372183) (lf 134702925594632) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056381) (lf 7231799298206673846292) (lf 2056381) (lf 2056381)) (lf 16107266160))) (node (node (node (lf 774698310208405636) (lf 9150611964845915668504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015911276699) (lf 9150620988537844842550) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345375905) (lf 138000118186026) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 936831191234248726) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 1053947873035026460) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530236715075) (lf 9150566950839874437184) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098538) (lf 693636807732150280) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 108856349163558) (lf 3457387) (lf 3457387))) (node (node (lf 123708011454617) (lf 105564659515436) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027366541) (lf 139653412798566) (lf 14027366541) (lf 14027366541)) (node (lf 2056439) (lf 666609713886167052) (lf 2056439) (lf 2056439)) (lf 12080701492)) (node (node (lf 4362477613) (lf 8043744285419708792884) (lf 4362477613) (lf 4362477613)) (node (lf 1108003719927611542) (lf 1103496267310956556) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619886) (lf 7969714097152671875092) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 10200776728)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930329) (lf 134700509478938) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293443) (lf 7969759133148945661972) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 1053936877918584860) (lf 5570256915) (lf 5570256915)) (node (lf 8523358271) (lf 123157785346106) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 972862187813339162) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134356) (lf 1026938369496236060) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 127008023044291) (lf 131954818023496) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 87967238717448) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 7969849217236121141290) (lf 3539321) (lf 3539321))) (node (node (lf 55528894341157) (lf 8486511174787770613804) (lf 55528894341157) (lf 55528894341157)) (node (lf 1513271053890756680) (lf 8855491117547673960538) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 8523800663) (lf 720652912501719052) (lf 8523800663) (lf 8523800663)) (lf 900825487650652224))) (node (node (node (lf 4630585349) (lf 7896071238244798824472) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503480342) (lf 8486403093894271664182) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 137453652033690) (lf 1103500666699710496) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195157) (lf 7674737328758622568468) (lf 3195157) (lf 3195157))) (node (node (lf 10182728842672787832836) (lf 1144013269854748700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1144019871287656606) (lf 9371981919621785370682) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13208400238163494748198) (lf 1103512764549021776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178833) (lf 972865486348140576) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236565) (lf 1144040757645852700) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852041) (lf 123159664394326) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411994831) (lf 130849265991688) (lf 131407411994831) (lf 131407411994831)) (node (lf 1035911486239457304) (lf 118753564753968) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 1053936882281627786) (lf 7084387492795500675124) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839151123) (lf 9372063010803357253738) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 7969849200743446724620) (lf 25233924214) (lf 25233924214)) (lf 1080973870792310856))) (node (node (node (lf 145140366901257) (lf 8265105198911463276568) (lf 145140366901257) (lf 145140366901257)) (node (lf 16711688345) (lf 8855401025763917086774) (lf 16711688345) (lf 16711688345)) (node (lf 6510338081) (lf 134703462531110) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 7969714098252183502870) (lf 3178785) (lf 3178785))) (node (node (lf 118208171548823) (lf 981886979388424220) (lf 118208171548823) (lf 118208171548823)) (node (lf 5570601027) (lf 125357211287616) (lf 5570601027) (lf 5570601027)) (node (lf 1892553) (lf 720657306387382280) (lf 1892553) (lf 1892553)) (node (lf 3375461) (lf 114354578391076) (lf 3375461) (lf 3375461))) (node (node (lf 855771900802187414) (lf 8264961094718503436332) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15772278987) (lf 128657893703776) (lf 15772278987) (lf 15772278987)) (node (lf 17248952529) (lf 936856480001851400) (lf 17248952529) (lf 17248952529)) (node (lf 819749699509993516) (lf 972885277960503364) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 1062952877763674252) (lf 109963242962996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511405016791359471638) (lf 134703730999304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007277) (lf 675621314274443284) (lf 2007277) (lf 2007277)) (lf 1080981567373705302))) (node (node (node (lf 1695889) (lf 8855491081263790243864) (lf 1695889) (lf 1695889)) (node (lf 9224227824150619963546) (lf 9150666024534118629430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589553824) (lf 134703328297008) (lf 140752589553824) (lf 140752589553824)) (node (lf 3473717) (lf 7969876227838769135638) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 13422362652) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369543875) (lf 9371972915721065496640) (lf 15369543875) (lf 15369543875)) (node (lf 131407411962027) (lf 82466593488904) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 972881979022753830) (lf 3408241) (lf 3408241))) (node (node (lf 1008911880453079192) (lf 9371810775139363586092) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 114362766885004) (lf 136355548954736) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056419) (lf 675616912335618060) (lf 2056419) (lf 2056419)) (lf 1144013270727770164)) (node (node (lf 1466419) (lf 8412697181293080428596) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 134700106825748) (lf 53332287348761) (lf 53332287348761)) (node (lf 1148555360443678910) (lf 81367081975828) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1026904284635299864)))) (node (node (node (node (lf 1335431) (lf 7896026202248525037592) (lf 1335431) (lf 1335431)) (node (lf 169328347856916) (lf 7379562420672666271798) (lf 169328347856916) (lf 169328347856916)) (node (lf 9150593986187843141784) (lf 1130507970409906202) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3514795) (lf 936830091722620948) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 819754091852234780) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 131953878499386) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 138001863393348) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7674737332057157451802) (lf 3342661) (lf 3342661))) (node (node (lf 1270046982634954770) (lf 1035947767908483100) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8486466157489772093574) (lf 8265123239698251857992) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 108856349065224) (lf 7584211047) (lf 7584211047)) (node (lf 3359103) (lf 972881979022753840) (lf 3359103) (lf 3359103))) (node (node (lf 3691307043) (lf 8855473077860397006892) (lf 3691307043) (lf 3691307043)) (node (lf 123709085573321) (lf 8855491120846208843872) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 972854491231846412) (lf 7986667575) (lf 7986667575)) (lf 1008911878707740736))) (node (node (node (lf 2483200005) (lf 109961363914776) (lf 2483200005) (lf 2483200005)) (node (lf 1499317) (lf 117659958689846) (lf 1499317) (lf 1499317)) (node (lf 745501) (lf 138000118136868) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 7969903248337021779988) (lf 3211543) (lf 3211543))) (node (node (lf 810731505810817156) (lf 12214255644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 9372026955618059157562) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 666609712007053320) (lf 16040911047) (lf 16040911047)) (node (lf 3277139) (lf 972865486348222496) (lf 3277139) (lf 3277139))) (node (node (lf 1946378261) (lf 1117024657037197340) (lf 1946378261) (lf 1946378261)) (node (lf 114912455614661) (lf 131955757547606) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913796814) (lf 108856349163528) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 94567328481308) (lf 7969876249829001691198) (lf 94567328481308) (lf 94567328481308))) (node (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 134700509380616) (lf 14430134419) (lf 14430134419)) (node (lf 2105593) (lf 7453376395475658784780) (lf 2105593) (lf 2105593)) (lf 14630871130))) (node (node (node (lf 1663115) (lf 9371909843336049639448) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 8634058111277509328950) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288977) (lf 134704133701670) (lf 6510288977) (lf 6510288977)) (node (lf 3326241) (lf 972859988789985302) (lf 3326241) (lf 3326241))) (node (node (lf 118209782210711) (lf 1116994970222805020) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161584323) (lf 136352327729216) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 81367081844744) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 972885277557686308) (lf 3539301) (lf 3539301))) (node (node (lf 53330676293661) (lf 9150404810258172526636) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 126459138850916) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 972886377069330440) (lf 811091) (lf 811091)) (node (lf 963864887317676076) (lf 972888576495386698) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 516145) (lf 119858847760436) (lf 516145) (lf 516145)) (node (lf 119311441649815) (lf 1103466580496564236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7674539170375017906196) (lf 2089087) (lf 2089087)) (lf 1035953267681312868))) (node (node (node (lf 1695879) (lf 9372026936926361485336) (lf 1695879) (lf 1695879)) (node (lf 12685107381) (lf 105565599039546) (lf 12685107381) (lf 12685107381)) (node (lf 7181475939) (lf 138002265882672) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 891795195900248086) (lf 3522871) (lf 3522871))) (node (node (lf 48930482233353) (lf 1117002666804314140) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026930679425286276) (lf 8855491103254022799424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 936831191234035720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539313) (lf 107758448312358) (lf 3539313) (lf 3539313))) (node (node (lf 1335331) (lf 117659287601196) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 9150611998930776129622) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7305586270103599759372) (lf 1859763) (lf 1859763)) (lf 963870384875814966)) (node (node (lf 3557187603) (lf 8486511179185817124916) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 134700241027094) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067201) (lf 81370168983572) (lf 17249067201) (lf 17249067201)) (lf 1143997876691763224)))) (node (node (node (node (lf 1335443) (lf 9150404799263056248856) (lf 1335443) (lf 1335443)) (node (lf 12685058197) (lf 8265006136212335362102) (lf 12685058197) (lf 12685058197)) (node (lf 6376087579) (lf 137999447015456) (lf 6376087579) (lf 6376087579)) (node (lf 3211529) (lf 7305766418486741418004) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 12080021532) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117023) (lf 8265123232001670463546) (lf 140200686117023) (lf 140200686117023)) (node (lf 195719848296484) (lf 1103500669249847366) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 765699900402073632) (lf 3342663) (lf 3342663))) (node (node (lf 120407194820755) (lf 1035951066443415580) (lf 120407194820755) (lf 120407194820755)) (node (lf 48933166964805) (lf 8634112164368642523208) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735147) (lf 3221536776) (lf 8523735147) (lf 8523735147)) (node (lf 3473791) (lf 972885277557686320) (lf 3473791) (lf 3473791))) (node (node (lf 7181017131) (lf 6863008549512073887796) (lf 7181017131) (lf 7181017131)) (node (lf 15101206673) (lf 9372026978707803340900) (lf 15101206673) (lf 15101206673)) (node (lf 17114783959) (lf 972854491231862796) (lf 17114783959) (lf 17114783959)) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (node (lf 1499289) (lf 126456051843126) (lf 1499289) (lf 1499289)) (node (lf 69825498701915) (lf 134703462531108) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408153) (lf 972858889681436692) (lf 3408153) (lf 3408153))) (node (node (lf 47830433718291) (lf 1035927976698888220) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953575613) (lf 8486403099391829803072) (lf 12953575613) (lf 12953575613)) (node (lf 1108016365720846534) (lf 76968364179464) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 882793494203629600) (lf 3178845) (lf 3178845))) (node (node (lf 1946329101) (lf 7379508371979579588652) (lf 1946329101) (lf 1946329101)) (node (lf 14027399365) (lf 125358956118106) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 6308626440) (lf 1974385) (lf 1974385)) (node (lf 1105948) (lf 7969903271426765963326) (lf 1105948) (lf 1105948))) (node (node (lf 26941055082509) (lf 9371783757939645825076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 16441982984) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7969930265536739541004) (lf 2056411) (lf 2056411)) (lf 15436144742))) (node (node (node (lf 147337511018500) (lf 9371927857734559154200) (lf 147337511018500) (lf 147337511018500)) (node (lf 105016045559979) (lf 9371954895824997842998) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738332016672) (lf 16845094950) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309861) (lf 972859988790001686) (lf 3309861) (lf 3309861))) (node (node (lf 7896026205551489900678) (lf 963875879145439260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15235342531) (lf 9150548936441364922432) (lf 15235342531) (lf 15235342531)) (node (lf 2040009) (lf 936830091722391560) (lf 2040009) (lf 2040009)) (node (lf 3457383) (lf 972891874627551268) (lf 3457383) (lf 3457383))) (node (node (lf 1297089473536073752) (lf 102266124582956) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 14027415693) (lf 139653278580836) (lf 14027415693) (lf 14027415693)) (node (lf 2023669) (lf 114355518177288) (lf 2023669) (lf 2023669)) (node (lf 1035922481624170540) (lf 1071975465952723032) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 909355) (lf 128654940913716) (lf 909355) (lf 909355)) (node (lf 972895731106496662) (lf 1130496974353940492) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884563640382) (lf 720657307461222420) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117024658043895920))) (node (node (node (lf 14026940557) (lf 837764092583575580) (lf 14026940557) (lf 14026940557)) (node (lf 12685058221) (lf 8855301948771138011194) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 138003205521456) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 720660605325017114) (lf 3473723) (lf 3473723))) (node (node (lf 119307280507029) (lf 15033171996) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630687883331) (lf 9372026958916594040896) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941739) (lf 84664945688584) (lf 1941739) (lf 1941739)) (node (lf 3473779) (lf 108857959956518) (lf 3473779) (lf 3473779))) (node (node (lf 6644080675) (lf 126455380754476) (lf 6644080675) (lf 6644080675)) (node (lf 16040714443) (lf 9372062999808240975958) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7231817308207136849932) (lf 2007269) (lf 2007269)) (lf 1035927978913873974)) (node (node (lf 12550840499) (lf 8855473082258443518004) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438467608) (lf 137998776008726) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248952545) (lf 891794094777745428) (lf 17248952545) (lf 17248952545)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 1161964990027153412) (lf 9150359763266782461976) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282388627) (lf 8043618185729653817398) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 1103496267982045206) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195139) (lf 7010528441314304147476) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 981879282806915100) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 9371846811632964010042) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 1103489673596534846) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 891797393312628762) (lf 3440961) (lf 3440961))) (node (node (lf 119307817394325) (lf 16643981340) (lf 119307817394325) (lf 119307817394325)) (node (lf 118210990497987) (lf 125357748158536) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941733) (lf 891800691847462920) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 118753564753958) (lf 3449251) (lf 3449251))) (node (node (lf 29140078338083) (lf 8855401020266358947884) (lf 29140078338083) (lf 29140078338083)) (node (lf 184724396580936) (lf 8634112174264247173210) (lf 184724396580936) (lf 184724396580936)) (node (lf 8121147479) (lf 7231844329804901122060) (lf 8121147479) (lf 8121147479)) (lf 1008908580172857402))) (node (node (node (lf 872488965) (lf 8855274908481676066840) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1103490771094913056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465171) (lf 1035926877187244060) (lf 29139004465171) (lf 29139004465171)) (node (lf 864796144299327646) (lf 9371972912422530613306) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808136231) (lf 1103500669920936016) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 87964151758880) (lf 3195211) (lf 3195211))) (node (node (lf 981886983952621706) (lf 1144039658134208540) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 48933703852101) (lf 9372026963314640552008) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 114354578309128) (lf 140203907735783) (lf 140203907735783)) (node (lf 10201686040) (lf 108857959956528) (lf 10201686040) (lf 10201686040))) (node (node (lf 129205167038635) (lf 8264961099116549947444) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 9372063017957162926262) (lf 936825693676109836) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1026930675263766600))) (node (node (node (lf 145137145552900) (lf 136349643374616) (lf 145137145552900) (lf 145137145552900)) (node (lf 2039989) (lf 8043744286519220420662) (lf 2039989) (lf 2039989)) (node (lf 1576329145255452758) (lf 134702925594662) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3244315) (lf 720658406972850198) (lf 3244315) (lf 3244315))) (node (node (lf 1252047979033059346) (lf 864793387331960860) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 76972122275848) (lf 16175128777) (lf 16175128777)) (node (lf 3490145) (lf 108856349081636) (lf 3490145) (lf 3490145))) (node (node (lf 10671579287) (lf 6863008545114027376684) (lf 10671579287) (lf 10671579287)) (node (lf 181425458995266) (lf 139652607492186) (lf 181425458995266) (lf 181425458995266)) (node (lf 17248952559) (lf 104459913379848) (lf 17248952559) (lf 17248952559)) (node (lf 128651921014812) (lf 7969885260326791331908) (lf 128651921014812) (lf 128651921014812))) (node (node (lf 129754989961386) (lf 8486367063997741006900) (lf 129754989961386) (lf 129754989961386)) (node (lf 65426780905495) (lf 134703328296968) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 7305586274501646270484) (lf 2105589) (lf 2105589)) (lf 16644104312))) (node (node (node (lf 1187979) (lf 9371972893730832941080) (lf 1187979) (lf 1187979)) (node (lf 105015911211163) (lf 9371981917422762115126) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589619408) (lf 1130507971483648042) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375413) (lf 972859988790083606) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346069) (lf 1080969471201902620) (lf 48929945346069) (lf 48929945346069)) (node (lf 1459205866317692932) (lf 8634085138372831739968) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1630363545428901930) (lf 720658405899026440) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539307) (lf 114354578391078) (lf 3539307) (lf 3539307))) (node (node (lf 123708011454609) (lf 8633941012189639344172) (lf 123708011454609) (lf 123708011454609)) (node (lf 15906513037) (lf 131957099724906) (lf 15906513037) (lf 15906513037)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651)) (lf 12080734260)) (node (node (lf 7583834161) (lf 8265105214304626065460) (lf 7583834161) (lf 7583834161)) (node (lf 1777753) (lf 134699570413580) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 720657310548230164) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 963853888912588824)))) (node (node (node (node (lf 1335429) (lf 6863008534118911098904) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 8633913996089433210934) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 137999044362266) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326211) (lf 882786895388868628) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 1080958476085461020) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 125356808634426) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 1103492972534120516) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 7969849208440028119066) (lf 3178821) (lf 3178821))) (node (node (lf 1269787) (lf 1053959967663112220) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 136352864600136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929895) (lf 93461307228168) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 7674737340853250474026) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275589) (lf 8634085127377715462188) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448521) (lf 9150639022727563657306) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 8781370831999322030092) (lf 8523800631) (lf 8523800631)) (lf 12886007872))) (node (node (node (lf 1409392645) (lf 8633941001194523066392) (lf 1409392645) (lf 1409392645)) (node (lf 12819292311) (lf 8855337975369133785142) (lf 12819292311) (lf 12819292311)) (node (lf 137453651968154) (lf 134700912590880) (lf 137453651968154) (lf 137453651968154)) (node (lf 3227925) (lf 7969885233938512265236) (lf 3227925) (lf 3227925))) (node (node (lf 810731505810817156) (lf 837769590141796380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1144019321196298398) (lf 9150639005135377612858) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16040911075) (lf 134704670687320) (lf 16040911075) (lf 16040911075)) (node (lf 3244369) (lf 855771894291759136) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236557) (lf 1080992560946429980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101460473106039095364) (lf 125358687682646) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485263) (lf 93461709930504) (lf 140203773485263) (lf 140203773485263)) (node (lf 1080947482513244184) (lf 1071975465952673840) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 1053944578930204810) (lf 7379535397975390371892) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12470404365078690807826) (lf 9372063014101892137072) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 206716307161176) (lf 8781505939988143390732) (lf 206716307161176) (lf 206716307161176)) (lf 1117002667811340360))) (node (node (node (lf 1155211) (lf 8412679151501408124952) (lf 1155211) (lf 1155211)) (node (lf 2039961) (lf 9371909859828724056118) (lf 2039961) (lf 2039961)) (node (lf 53332690018385) (lf 138001997414438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 765694402843934742) (lf 3211553) (lf 3211553))) (node (node (lf 118209782161559) (lf 1008908577555300380) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033746499) (lf 126456722931776) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 81366276538376) (lf 16712081637) (lf 16712081637)) (node (lf 3391845) (lf 972881979022753828) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 14698504387) (lf 131956428636256) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731837136) (lf 972885277557686280) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 900814492534374444) (lf 7969930297422576746566) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 129754989961356) (lf 8486403092794760036404) (lf 129754989961356) (lf 129754989961356)) (node (lf 119311441748167) (lf 134704133701640) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007229) (lf 693635709025861652) (lf 2007229) (lf 2007229)) (lf 1117010364392734806))) (node (node (node (lf 1302667) (lf 9150638986443679940632) (lf 1302667) (lf 1302667)) (node (lf 9224218816401005428890) (lf 9372026953419035902006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 134703462531120) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522869) (lf 8781532967083465801750) (lf 3522869) (lf 3522869))) (node (node (lf 18143619751945) (lf 981894675969933340) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369576645) (lf 8855473088855513284672) (lf 15369576645) (lf 15369576645)) (node (lf 131407411765419) (lf 882787994900283400) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441009) (lf 1071961172301299750) (lf 3441009) (lf 3441009))) (node (node (lf 1008911880453079184) (lf 109962706092076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129756332376204) (lf 139654083887216) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056403) (lf 675616912469835788) (lf 2056403) (lf 2056403)) (lf 900819990092513334)) (node (node (lf 3691421747) (lf 8855419039062914973748) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 134700106907668) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067257) (lf 891794094777729044) (lf 17249067257) (lf 17249067257)) (lf 1035911484024258584)))) (node (node (node (node (lf 1597575) (lf 8264961083723387158552) (lf 1597575) (lf 1597575)) (node (lf 169328347742228) (lf 105565330604086) (lf 169328347742228) (lf 169328347742228)) (node (lf 1117015867454455960) (lf 1103489671180615706) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3547567) (lf 972858889278455828) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 837768490630152220) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405471) (lf 136351925076026) (lf 106115691405471) (lf 106115691405471)) (node (lf 55531981545509) (lf 1103512763743715396) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 7969885237237047148570) (lf 3162439) (lf 3162439))) (node (node (lf 1270064574820999186) (lf 1053962166686400540) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 8486466157489704943750) (lf 8486484168583169130568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751535) (lf 114354578292744) (lf 8523751535) (lf 8523751535)) (node (lf 3383707) (lf 1071961172301299760) (lf 3383707) (lf 3383707))) (node (node (lf 56628540137507) (lf 9150620983040286703660) (lf 56628540137507) (lf 56628540137507)) (node (lf 15101206729) (lf 9150621013826612281444) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 882782497342275596) (lf 17114800375) (lf 17114800375)) (lf 1080969472745799744))) (node (node (node (lf 4630683653) (lf 9150485864056349065240) (lf 4630683653) (lf 4630683653)) (node (lf 1581239) (lf 119858981978166) (lf 1581239) (lf 1581239)) (node (lf 794653) (lf 16442064932) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 909808494898135060) (lf 3227927) (lf 3227927))) (node (node (lf 98966046916740) (lf 963870381587218460) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028256) (lf 9372062984415078187066) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 675616911396012040) (lf 16577781959) (lf 16577781959)) (node (lf 3342675) (lf 7674701306558673305632) (lf 3342675) (lf 3342675))) (node (node (lf 18143888187405) (lf 1144046255204073500) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 136353804124246) (lf 13490512069) (lf 13490512069)) (node (lf 1144046262788374734) (lf 111055640854536) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 98965375057948) (lf 8781532989073698357310) (lf 98965375057948) (lf 98965375057948))) (node (node (lf 26941055131685) (lf 8264979113515059462196) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 134700912082952) (lf 14698569923) (lf 14698569923)) (node (lf 2040025) (lf 7674737324360576057356) (lf 2040025) (lf 2040025)) (lf 15033491552))) (node (node (node (lf 1155085) (lf 8486484142194890063896) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629418) (lf 9150566945342316298294) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288929) (lf 138002668584998) (lf 6510288929) (lf 6510288929)) (node (lf 3195173) (lf 882787994900414486) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 1144016568389681180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235326147) (lf 139650862661696) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 855765297221763080) (lf 1876169) (lf 1876169)) (node (lf 3359079) (lf 936857579513495588) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293657) (lf 9371765739143089799212) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478159274122) (lf 128658162139236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 108857959956488) (lf 811059) (lf 811059)) (node (lf 963864887586111532) (lf 8781623067663315697738) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 909361) (lf 123157382692916) (lf 909361) (lf 909361)) (node (lf 135804250415255) (lf 1103469879031496716) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975096895) (lf 7969687075554907602964) (lf 69826975096895) (lf 69826975096895)) (lf 1053968765702455398))) (node (node (node (lf 1695903) (lf 9372062965723380514840) (lf 1695903) (lf 1695903)) (node (lf 12685107373) (lf 8043645209526441345082) (lf 12685107373) (lf 12685107373)) (node (lf 6778806339) (lf 134704133701680) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 7969930271034297679894) (lf 3359035) (lf 3359035))) (node (node (lf 10330573015638421454868) (lf 1144024264971190300) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 972859988789870600) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359091) (lf 1071964470836232230) (lf 3359091) (lf 3359091))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 9150621006130030886998) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7969669056758351577100) (lf 1728691) (lf 1728691)) (lf 981884783385329718)) (node (node (lf 3959873587) (lf 8855446060660679245876) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 134700241043478) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018097) (lf 1071938082556903444) (lf 17249018097) (lf 17249018097)) (lf 6715389545532692463640)))) (node (node (node (node (lf 1597587) (lf 9371765728147973521432) (lf 1597587) (lf 1597587)) (node (lf 1098981675319574676) (lf 8412580088802280210486) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6107586635) (lf 134700912214048) (lf 6107586635) (lf 6107586635)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 963869282075574300) (lf 14161240211) (lf 14161240211)) (node (lf 105015911309471) (lf 9150566947541339553850) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789637) (lf 134703462727750) (lf 15369789637) (lf 15369789637)) (node (lf 3424585) (lf 87964151742496) (lf 3424585) (lf 3424585))) (node (node (lf 120409073901723) (lf 1053965465221333020) (lf 120409073901723) (lf 120409073901723)) (node (lf 40136939708425) (lf 8855473093253559795784) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 104457765699592) (lf 8523735143) (lf 8523735143)) (node (lf 3539327) (lf 107758448312368) (lf 3539327) (lf 3539327))) (node (node (lf 58827831877675) (lf 7084369478396991160372) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948497) (lf 9372063007504822370404) (lf 16174948497) (lf 16174948497)) (node (lf 17114783927) (lf 76972122488844) (lf 17114783927) (lf 17114783927)) (lf 13422911560))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (node (lf 2039991) (lf 128655075131446) (lf 2039991) (lf 2039991)) (node (lf 69825498701911) (lf 134704670638116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424537) (lf 8781623037976501747732) (lf 3424537) (lf 3424537))) (node (node (lf 47832447000599) (lf 1053942375476805660) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691421857) (lf 8633977051981774651456) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175128805) (lf 76969035268104) (lf 16175128805) (lf 16175128805)) (node (lf 3342685) (lf 7674737335355692335136) (lf 3342685) (lf 3342685))) (node (node (lf 10477894764999764770828) (lf 98967589650476) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14564270277) (lf 126458467762266) (lf 14564270277) (lf 14564270277)) (node (lf 62129856716849) (lf 882809985133166600) (lf 62129856716849) (lf 62129856716849)) (node (lf 1138716) (lf 7969930293024530235454) (lf 1138716) (lf 1138716))) (node (node (lf 1351106279510458404) (lf 7379562419573154644020) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 16844636168) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 5903633724897170210836) (lf 2056379) (lf 2056379)) (lf 15704580202))) (node (node (node (lf 9731940485) (lf 8634085116382599184408) (lf 9731940485) (lf 9731940485)) (node (lf 105016045559963) (lf 9150611981338590085174) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441489) (lf 134706147213350) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391789) (lf 765694403246637078) (lf 3391789) (lf 3391789))) (node (node (lf 7896026205551422750854) (lf 981890277923356700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 8265123235300205346880) (lf 15235375299) (lf 15235375299)) (node (lf 1117024664420122824) (lf 972858889278226440) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359083) (lf 118753564753956) (lf 3359083) (lf 3359083))) (node (node (lf 123705863954585) (lf 8043618180232095678508) (lf 123705863954585) (lf 123705863954585)) (node (lf 15906463941) (lf 128658296356966) (lf 15906463941) (lf 15906463941)) (node (lf 2007267) (lf 118753564753928) (lf 2007267) (lf 2007267)) (lf 837768496066019380)) (node (node (lf 516135) (lf 131953475846196) (lf 516135) (lf 516135)) (node (lf 1108004270019068054) (lf 134699570036748) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1720444884563509310) (lf 7231844334202947633172) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 774702701744455704))) (node (node (node (lf 14027071633) (lf 864785690750451740) (lf 14027071633) (lf 14027071633)) (node (lf 864795044787683500) (lf 9150449853951027707962) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6913024035) (lf 16442441776) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 7231844337501482516506) (lf 3522875) (lf 3522875))) (node (node (lf 10805780631) (lf 15301640220) (lf 10805780631) (lf 10805780631)) (node (lf 1468220762355195970) (lf 9372062987713613070400) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15906726061) (lf 84665616777224) (lf 15906726061) (lf 15906726061)) (node (lf 3252619) (lf 1071965570347876390) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 2007221) (lf 7305604284502109274124) (lf 2007221) (lf 2007221)) (lf 1080963975187660854)) (node (node (lf 12148170915) (lf 9371981916323250487348) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 1130507970141470742) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17248952513) (lf 936830091722539028) (lf 17248952513) (lf 17248952513)) (lf 8264916047727113371672))))))
set_option maxRecDepth 524288 in
private def p29626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c2de856d0aca16e42e085c30b760bdc07e854f18c212f40f581af188a129c5c58b8683d714fc0d740fd81fa0c8c16385bd0b7216ec2868c1d050214dc29d84c7098a2c6c33a8b1881fb03f47ef41af8b7a16e42dd8b91171a14645c440fd81fa319c62e40fd81fa066c7fc81d9188903f62df812b0b72307415582b106fa01c419185bb189206cc0d7801d02ea06d407e81d318a630cc015804b0c36187c38786ff0d2e199460981eb094a403207ec075025631d461c82cf0056012c30d870f0d2e181417f8007077a0f141df808717fa31f45f880fd01b131267e68c64983b307461a4c41809e01541b746a78e221a9a610c5bd0b760d5e02a8356983b07540ef8c4497f316e42dd8ffc858f0b1c20e8cb303c23172356c02700b90b1e09585bd0b76107460e80551f220df41ab8ca1058e0b4c64a831f0d5a32ac02a837d0b7a16ec1ab80170b722fe429b46ad8b7216ec29b853b0a7a12941c486ad17fd307620e84231949304e1678bff86460c02589c5bb0b7e014c0d9801516252fe602a8bf8962717142e185bb0b7e014c58981ae97f30e7c03c4b1380f201f40e7456f81d2030a095c12b029615bc0ef8bfe8adf04ac0a5856e825704ac319cbf903a62ff2095cb130c6604ac5ff4c0f88c23e0237cc7130df2156a5ffc1d318d504ae319812b1fae074c6104b1383be18ce0958c1d1fae15be62481d5188904ae6098c0f025601dc2dc85bb1fbe14ec29b8c5d029e02ec2b285c10ade400c25a84c718ae11b462783e508a60f141918b12825704ac0e98c38825703a40958c230c36187c38786ff0c6619440ae8bff0116030c6208c6783a63202620c5bd0b7210ec21f8feb10b9303e2dc85bf0562303c11082a91827053c05d812b0299303e074812b1826303c80f86330e1e186c6198c238056011a609c0e91826407c319870f0c3603a402381d3005630e2609c12b17ff074c609412b80de16f42dd85bf02562ffc8128c4097ff04ac0a481db18912fce229838c825704ac0a48bff03be319c0a4814100de16f42df8bf3184603a4023861b0e1e18cc06080830251319e633814902562ffe0ef8bfe98cf052403785bd0b7616fc11181d918ce40960d9801d0251408e31b86468d271bfc349469d8d021a72810d019057505667fb8158a03f022c060501d850e0ad280dc7190cf31c4c33c50198e0a1a1a80bc9dd1f63210c05489028cef3ec433b47058e0e1c1280ac0e30429404e0f88214986b31ac0e98c48982b304c61a81d518293ed615a8fb50ced40467dd8212a01f0e6c2a7500d8a7a14ca805c58d087e177a804c1f10425401e2c185ac8257051c0954bf380a216f42df802917e60244094500583ee0a3c12c50038b7216ec1bc85490a6d1c5638b87151f8540060f882591fff19dc38b87010b593ff625a853a9ff70de403c4ff983a23f360e98c408de301ac03786f0855f16e42df82ae986b30d47ef42af855e08e41554c358b7216ec7e680770a76132429b4bdd8086052c11780d697b330d45ec8bdc986b06f40dc8c349fef19447fac6ff0c3d3f7e63081d71fbd3fce7d582589fe31c5c33b4fef85a60dca7f6c1bd00b93fae2df85b9049208f41544fe99f7616b25ecc1b717b13f9e01480469f7b3ef42d646298e2218a27f2cf6b0d993f462ad8fd10d993f8e027807d00c92e2e2888b8a924b222c453818d12493f861608168860b0b3c1e283049fbf31840f08c449f9b16fc2dc8fcd055504ae028812a9fbb01547edc37500f118de37f8636990b1c3c31946498dd21922630cc8503a63182322c7110c893f6638786968c9b19340ad4fd78b7e16e40a282c105553f56319870f0c353f4e388862c9fa31c5c37b4fcf80a606ba7e6c237055d3f2e38c86e18e261b82095c5bf0b7a04aa7e4c5bf0b7a049e02881268257025c09546f180760192309c6130de118662c186190bb93f1e1c1836a9edf014409546758b063dba30bc6170ce93eae7d586768c33186438a4fc58b0a16aa7e1c5830bbd3e967d286769f8307c47dfc5af1f7b08547ddc7030cd31c4c33446118e0a184434382b48c33186438085ae9f73164417d83c89f6f160c2d74fb58c321a0a7d9c58f0bbd3ec630c8683056d3ebe15b82290d0619c638b86708cd719ac15b86110d0d3eb638a8fab8e2e199a7d4c1ef04293e9e05f82288df71bec2ad46418b72165c2f346158c2a19027d2c7170e013e8e308867304511ae638b86b89f431c1c3354f9f803a007c2494f9d830606b21e5c0bf07953e6e17380070d1e1c3c3024f9989fa0d4c1b54f978e2a1c5c3754f958b1e0a2c1134db39b6606f478e4f93853209aa7c8c05506f60b641ab426f8b7e09dc1374f8f8b7e09ba7c6c5b90bea3e2e13d85d29f1301b403b816a8c731ba431c4f87808a0dec7c2c311096212dc2bc43dd8b420f74022837b06213e0e022837b061d3e062db810b082d3dfe04a83ba9efb159c2b983de820f041c20b417380d201cc0b7416d82e601ac0b64f7b870e1ab634b870f0d590f8e1f1856907b93de623285d29eef16b424d8f758e061b3e38986ce9ee715bc2b083a18a16174a1cac395074201e27b8c583097a14347b7c5ad0bba3db63808f6b8e2e1c527b4c09f02493d9e5a783eb16693d962c485ae9ec716bc2a982129ec307a42a24f5f83ee0a0c12b41bf83d206fa197c2fb065d) (ReplayFast.packedGroup 6 0x3e8e7d1871aa1c317d42f450dda1ba08a286fc2290b5e437630b870c84f315fc13c50db874a0dba86cc4350e7d434e02a805121a53ebe2c481f705063eba86bc5230a9d43560998d8aa1a70ec421850d19faa0302867c181030615e2866c1770c09432e0bb8190a19305241338122a18f162c2ee50c5828a01e21afc35f0ba5430e1bf83148e2b1c5438050c1893a42fe7ba85aca163010c85850bda14a01e40288f8ea177410c27250b98a8642de3098708a16b41447b250b381ca03cc73350b1808a0f8a116c37f0bc908961128553045942be0e981d71c050b7616e85e509720c42736c32d065239b2856c08b022942ae07f83dea1531c1c06150a7806e02b2852c05300f1428e27e84f297870cac5e18048a143181c30e509f808e1ab630e86290d5942762f985e4a137122c84cc5a30af1425e13d850b212b01840e54f2185960b2479050938a0e128a848c147012e037a83cc37b20f1423e0a48267054d423613381aaa1171394844c281210f066c13450859f421a1a841c473093542062fd85d281730ec421640b381720034059507f8a22177283ec57b0bee3da283dc4f90ba541e616c8310a0ef1a9437150758bee174a839c66f042541c61a99026a0df07f47c7506d8b4a0f92835c5fd0ba541a60f7828b045109e613c85d2a0cf0e5c7cc506586a610c2831c1a704dd418624184f0a0bf0d4c215505d8afa2ff282bd0570429416e1718498a0b3121c2428022a0af154c2d750558ad210aa829c2770ba5414680c82b6a09f053c236504d84be174a825c281056d41260d384f2a08f069c134504583e2096a821c7050dc5410638285ae89d311d4274503f86fa14d281ec04f00f601e281dc5d106d53fbe7f78356a07300bc02c8697190a189a02cc13700b140de24484f0a06b40cc792832b1e3140ce18f83251e3940c60098124a05f051c04b8122a05b142c1b8502b813a07f4091415985660562814c2230181409e1d8842aa04b05040914c9589f6325204fc123024e027c215501f8c520172806c61b00952fc62488bf0897712e425d8578a007167c2f242db85ba0b6c2bc500186ee0c427fec3c101853fe629485e49fef010c0a580789fd716747e6c5f30bd10e36358838c9f9313f427b464d990a19327cec4f91f27148c27a4f87804e011a7c2c5b7082d3e0e15682031f1d0a5e14b80789ed3140c2e94cb3891213da655c2c905fd14962928078994b052c0218ffa8c9f056c02d86290c9d328616a82f4992b120c27b462f8c5e18aa640c4f909ed31f67fb815a8dd3009c09786e9008d31e60f8825698eb0ddc1874c71842619a434282b498d715342a585d298cf16dc2094c658186408c08b4c61815a3176095860a98af094c1534c539fea012a627c37f05a20c4237dc32d0df531260a28fe0963715fc2bd82508393052c04780d6838b07242e881c48e2f0b4419b82f48e2713f42e947119fea011a387c12d00520562383cfd5008d0b5e34582b685ab0b5c16a85788dff06d403246fd808e3f5480f46fb8a7e0e2237bc5f30de716742f246e98c3a18a402d46e58b12400236fc0451f090f761ee83de8dbb0b647c346db8b7e3e4a36bc5b916351b4638386fa8d931c1c36d469f8e0e1a7a339c7070ce518fe383863e8d4b1c1c368465f8e26197a325c7130c950ebe37f83ae8c131bfc30446598dfe1962317c6ff0c5d181638786048d1b1c3c352468b8d1a1a2a33fc68d0cfd19be346866e8d8f1b2436346a38d921a8a369c6f30dc91b1637986dc8d431bcc35046c38de61b4a35bc7170d6d1afe38b86de8d671c5c36b46818d021aca35ac6810d691af634086c48d631a0435846958d021a5232ec6c30cb9183e374860e8d771ba435d46538dd2194a303c7110c0d1a4638886908caf1c4432b455b8dfa156a35bc6f70ab510e635e84388d671afc21c43af8d660eba35ac6b7075d183e35a83ae800f183c003460d8c1a001a305c60b000d182630480068c0f181c00346058c0a001a622c0531f39087e2bf821e89e716ec27941b380a606ca0d5c053035506b602981ac8363014c0d845ed8b7217b22f5c5b90bd5179e2dc85e684d716fc13545e58b7217922f4c5b90bd110b62de842c89ef16ec27b442f8b7a10ba215c5bd08550c46022831081af010c06b40dd8086037206fc04301bd0196027806481b7010c06d40d980860362251c57d094513d62dd84f489e316ec27842718b7e09c2136c5bf04d909a62df8268987301447b4412580a20492091c051024504a60288128886316f42184313808a0c4a18ac04506290c3e022830e98670b647c14bd381fa2f4a5e5c0fd17952efe07e8bbe977303f45dc4c1586ce174a609c5f30ba52ff628385d297f303d40ad415982b2011a5f8c48f00452f0e30e862d8e2218b405646638de6198a5c8c27b038d2e3613e8b8b8a16071a1d0c60104f60e825c4c50b06d52e1e111901e862f011418b4b1b8a4617c42f546ab8d021aaa321c70f0c851a661bc836e8d2f021407180c08ccb0b4417a464581fa2f0a318c40b08dd187e457828b118d04ae374863081fb04ac7e480fd182915b67ec861a858f1bd4346868b057507ae3228698835f05a423540fd9fbe06bc07e900303a6315a0d7cfdf01fa400c63c40fd9fbe03f40d781eb03a62fe462741eb86fe074c62741af98e20dfc5fc40fd8706)) (q (ReplayFast.packedGroup 6 0x443c05a91611ac234a425386a389921ef2199c5b106661a8c3854dd5800202d46ea91611ab537be24084a2818b0c6405a80c522b2000418c8def064a3d648878df19be2074c0eb8f089be33ba40f08f2e9bdf02d48b08001063201147a7910f1ea601140f08efa9bc7074c7924dd5863202d48ac4d898bfe449a6bfc669042d03160008319008a0314716910f1c6601140f08dfc818b00040624cfb80e601a488140c5864a0c6418f84151c7238946ff80431b9202d400b8009002a105c2078f8105ea03841de8de3092a37c40158c2302ee186c30e8c850cae03142b781931c2a088c04581b5036e387c6ea908d1c15105688784148c5f042c8a44415882a42bc6fc441583c2074c70c4173816a4582001c1370c5d00068af8001063202d467d84150006103c0b9478d8f1a3a040998d888f1b04dc0968d7e82e703841968172882b10540829148882b457c1968cfb008a000c08484591d81000e000915f065a0c6405a84151ea100068af832d063202d400080e1000645248ac878c80070004070915f065a33ec18c80b5008a010c00180e5082e39ca001ccfb22be000419680e1063202d402284171c5d00061de915f06520cb467d8319008a010c00b800922c61c9400082f51e8e3364735810b005202140018eba80030cb41de8045008605cc08580011cb23aa46fe8029010a000e383856e800301140218e75092a0ef40228e1d036a45a4022861b0c3a321432b80c30002000c04281931bdd38760228e1d0c3645a66118fe71bdd38760228015190a030c06280850116088c6e98e1d03b242347044173808a010c7398efb1c5e043476c80851846186c64290291e760b040b951678b06176a8b2c35309e1458e8af8329065a33ec18c8725077a011400b8009021204147a38ec105ea010c0228e731df6005424a8ed90056308c0bb861b0c3a321432b856f018a064c0458223036a3a5c79d81d9211a3c428b0c3f50f8d457e67d80451aad45761de840e99f70e1467d87c2a2b7074c69951598212105a881c10b02e13f0e1438fc299f70c6c1918cfb1aa140c603990309997005c0048cca99f7005c00483191997134c17a4cbb88e6126265cd1030b6132d665c8ccd196a04bc6654cb9997232ec0998cfa997304dc0968cb88c5f016c31780ac816b16dc05a51578cd6404a8a8c6910c39388e1948e6a99b3011466c83230652388a66cc04519b60c6c66c47a388661e8a3bac4d90f99128600b800909420bd205ac77522a202d47a8c0451abe0c8c7a8478d808a010c1918e7301d23b0205ac4dd049e1dd403980690086004c00487230496091c0b8878d1c9a342c07280b51bc91dd612784dd0ee931c60f78c70a2ab0114190832d1a4545461279150a2a741cc84151518b6e01d403484dd09b20e943ba914f9e06074c79547758eea1c928a6ce551a3203a47524d47808634a472e80e91d5934360218d0d19d203cc6e04d0d81da039c66847a59a1a1e943e483f70f411e961f683f10f493436395872307d21ca23bac7b707ee1e72126c0450086357c67c83c31aad08ee0218cf9049a08ec394877501d6351c1608d0ca297004c00480b0a21b01d4034910ca29301cc034816aa28f31ac1d2514581ca03a46f34d47808633e41118d46a2870ad48a0c68b0e3d1e363d2872302ae1e3289fc2750ba544ae8958724a21f01d4034910e9fab3f54062513d8ae615dc0c24c5384061abe13b826a870f0e1c62986ae8d270d1c17386930d510dfe1bf83109ff317c47fc513b8b3e179a89cc4270231031e04580c6a26f01ec032513587660b7c2bc4c65811604b40718c6495eb055c531d0510b611e063c08a9514c616247f582a114812b6e57a82a68f03298c7f582810be616142c385890aa6154489980b9021e096433e86790da61a143c08adb1fef413c15b4adb94c6160487883b101721bdc813837d1fd605247fb83e5008a2b6a7fbca630dee0df47f5839d1fed44ce5a1843512092b6e1ce807894c7161c59a47978aa61544216842b021e0d1412c90e509c51e063c08a4d21c22b6a3c0cfeb0dee1e5c870829d14c61e043bf853115eb01e43ccc167073a11b23cbcfeb0dee14343cb8aef0f322894298852b054a0a8403c8af514fa138c2728345033e25a41ce80610a160dba898c9d911fe02a441f512f8bfa0e6c237512d80860594086512b8e7a02a43b251298e061b3c24c51278b7e09cc2e951258a4e448e2cd85e4a24316942bc511f8c023e2a88ec475093143862cf829b21c1446e1d8842b20f20f92852c145214944661a98370a22f143c23d84e2a22b0a2c15b4cb380aa014c659511388ea126c839d0730da9444614085e6a21f15241d2510d8a960e923dac73f086a43c43da510b9ed61772880c05500a63254027801b001613f488051098a1a17aa7c9c4f91f25441e28085d2a20b14342ee51038e0619a480950f38a0643ca880c37106de0e5c17a50ff893643f6361866ca1f71c0c2d650f984f6439e027805321cd43de0f780a9042943d61478674a1e70154027839b06dd43c602a8051085d43be39f872701521d9a7d3c5951f4d12be2578578a1db09f40e650eb84f643a602780530395439e28281caa1cb1b4c33e4f9380aa014c7c950d988ea126a06fd0d901bd437e2c490dea1c7059423540df80de006406f90d30f6936b671081331b59) (ReplayFast.packedGroup 6 0x3c84866417f99b20314077802902fe1c44328417f8892336406280ef00e60114009815b026e05fc6cc878d02460d8c13081d91b450d8e02280c519b205fc09b80431aea02146cc80ef0052028c6dd83631b620d6c6da80471b260b2c866861a9b77010c0228d7517c22f2c2e98dbb08be04346dc90b11be905fe096807300260d941ae817f1baa37a40924df587821ca26f4c35d008a2f2c6f48df18ac210aa6f4c35d0146010c60a842b021a15dc10f912a9bab01145e58c191d2230541958e9682ff01a40048065025a03bc0148073008a010c00981c304ee048c7498e851d123a447438e410596308c042817f0c39000622980009a6b04dc02d417f82fe181a691c3e30e51343e1f38cf1808a010c1f187b299b3011469a8d2298cf0b0c0b4464f8632319a322c1370c9d0d9e127840e82e70f041f483ef016a1f4a062c17306ce191406283191a1e3752062c0c506ce33c466c4d05808a3414684831b1a0d34f618d8d269a7334cc18d8d389a6b074c69a4d0383a6340a697c1d31a7119161b38173008a19147148cda982b117c60a4cdd83a634ba66cccd919b9334685b85408c8b03141b38cd122b605cc1b38cd1063634f400a81d31782191469c845f0ba6142c27e81ad1a5f07646974de383a633b269ec1d31a7a3352668c36702e638a46684bbf977a2efc00a85d30a1613f468e81ad1a35377675d8ee49a1f04247c243679a1e0d9a6e2c0e918fb31f40234dc19ca63fb46ba4d0f9b820384191831f018a343c6ee8dc1063e03140b9804308c2378c6e280e91bbd378e6fa8dc09bbb370407081731b870c647c24dc182e6031418f8725021237ec0e98e0e9a1f452c712456d8886105635e863a818b05cc7148e1d02e603141b38d0f082a15b46b283651bc535966b181d31ac915b66e083c51bc60d642308dc31bf237746f6856d01d2308c0cc8fd49b87009c6e180e903a6011c6f4861d037a407a6e1c1d31bb515b66ee8e131bda03a4182856d184537060218dc30086074c6e044159a1e0c6420a8de39c2a074c6ff4d0f86ce0c8c70e4cf19c5205ca5ecc19f1ebd1f4628984a88eab011402185730ace0f922dac5130516431a1b3c1731c5201146fe81d31c2105ce062836702e61d542da87cd9a761e960e98d288b6b1f34858831906420efc2da87a50f92041477e45b5a16216d23e6c0452162010c6a98d5519e2113c1e087c90b6b119c23485b5020a1f3c1fd87288eab42c402280430eaa1f341968e7101da0f04394824f020a1f3c23483f50f911f360228de31b991d561928323229d0d9e062831900860d9c07e875517b20c7c19287d10f9a2c4e0e98e668f9b03145ec831906ce03f43aa831f064a1f443e681d31c2d1f361e28319064a0c7c11d80fd216238dc63587cd1626074c81947d1847642c40218e011cba3bcc71b83c50fa12f6606283670eaa03f48588319008a010c5ec8efb1bfa3964626832b078238dc77887d198d61f425ecc04500862f640e98e6297b303141b3875501fa42c418c804503a6384481a8f2518de38dc1b183c10ba615343e8cb130f991dd60e98efa8eab0c6488790b11be20c643d2877507d20fbc12787d286cf387406290b106320d9c3aa87a5020a1f441df87748fa301140218ec68eab0c64694910f03c235821b3ce1d018a42c40228043002a38dc5ec8d3b1aaa33dc1e287d10a1613f41b38755035a343c66247d1a1622f445e98d290ba63cbc7bc85b50be61e4c68587cf0fa20acc0f0861897b303145ec8e1c9ceb3f5c60e4bd99c6e42c40228043002a2f645e58bc91a6a33c41e08e750ba6142c27e83670eaa06b46878cc29ceb01cc02285b50c0217cc23287cf0f26341c1fd82b31cea1ca25ecd0b1077e1eca589c38300ea01cc126836306ca073c3aa8f510ba62c4c5ec86449ea316d430085f30f9e1e4c3e88f61216e401a71bc5cb1c6e11aa3bac31900ea01a41d287c90a7a0fd43ba87ce9e5f18042e982c308d505ce02281731e5e38bc1968e2c9e5f0c94793c3231c7105ce022817319b53bf62288d089d8f33c468383c108a21f22718cc9d0656323211dc24d19250316718823b01891f0e3c781e90f853aee0228ec71b3200ac740c1bd213d1ba60cd8f5e8477011411d8f27064a3cb211dc23b064a074c783423b808a074c77e40c59c62031411d86e89ceb350411e82ac9c6f041400980091c6d357e13b81229abb0c7469a4d1b83a6074468d4d578b1235467f48fa89a7b087469e4d0f837206f46874d3d8026002405b424d802e00242be82f4847701146af8d5721620934190831d1aba354411d85c90b9618042fe87930f9a34f41b281e9039e1d5211dcd5f049a42c4695807300d211ac082872907f61f3c11d81689c6f08740574e318dd238a60098009021202c26fac0130012038405840c5818a1eda6f3c7031bb319a47d44dcd808a3bec8aa8ef89ad73b641968ed68dd301147188ce106460c6437484151c751ba6670831f064a0c8c0218e3d1c76373471484611bce45141ac86e91c6e3764167903108320d1c3548ff5184637d2374c3650dd235aa70eccd103a63352705c5ab0d6e1c020b9ccdf06423372062c449000203140b98cdd08920c646ead10f215e33520b9c173089202d40628319008a37548ac8d5482e711240b94dd5863202d48ac807500d20c640628dd5074a))) (q (q (ReplayFast.packedGroup 6 0x34f4690405d81fa042c0708173018a0c7c1dd80b500ba0d940428fe70c3632142a68ebc80bb02d4062802901fa042c070805d1b0a3a6c7408ea680bb02d407e8173018a042c070808502fa3f9c30d8c850a9a36347f3861d0c5200a40bd805c82fb00a404283c31d3d05ee0428fe70c363214814861d0c5200a400983c300b606e40998ea11d3a432473d40b5877605cc18f80c501c203f40bd81d302fa00a43838319010a15342b780b522b905f601480e1010a11240be86450e0e15346d5417d86ca1c1c2a68f1e82f70eec0b9831f018a00a407080fd010a0c642238405081a05ec383854d06ca3bd20bdc449018a02140b9817b1b2e3bd409b864d0a9905ee07e844907ce0314042817306b219146cd8d9f1b220b3c1e2854d0f9e18d431d85b10d4e181c34e8703068e05f40bd8305084a161437c4447805202142db862c877705cc06280fd021603841dd84470b6e0c6401480850c5b011c30d8c8522ba15ba223c323005202147558ea3078705dc1e18c2305f242821e1cc230c36321406143bb88920c6418f8323021603841dd802900d2005c0048eb31e363b9c17a84951d9a308c0bb8dc50c3a04dc32b86ff1b4d0eee07080850052011c30d8c850a9a0c8c0e98f0484770eec2bc40fd818a02140b983c3064a0c8c07280fd1fce186c642854d1eb103f606283c301ca05cc04280a3008603f4086823b088d117609b812d1b01111e0b98325063e3d341ac845c84770f143b440fd82e60f0c06280e5010a42c411d835901fa1ca41e2845c84770f0c0b9831f064a1b1a07ec0c5014603f489690b1029e11240b983c3064a0394042835908ba0f142a6823b0f2618ec35e85b1088e1c34345828d056d11760b980c500520c947838f55059e3f9c30d90cd1dbd08ee1e2877a81fb03141e180e502e618b407e83c521621dec39440fd82e618b43c383c3064a03140728323010a028c02180b50e6204340a7845d0d961a2c3ca80fd1e0609243cd8fe70c36321481482b681fb0c64192831f047603f4388479580e601a4161816e8f0f1f4c05a83c521621f22316c3c302e60c7c192862d0d8f40cc0e98ef28c5b0c6403a80690c5a332c1d2462d808a010c1f1817307860c8c192862d078a3d62316c0c5078603940b9832300520c9404280a300861f2439485b1021a1c2c0a786c708ba153421b862d0c690f0e3e68173078633c23bdc24f0f9d1da602280431a451cae0e98d3a8e4317c42e940c1805e021469a862b0c6e18240ca80c08e1f19740c9454d878a030a208d0190b6105ce66c80c5008a010c20881730a9a42cc792832d1e4601141b28da500521c3c30e80468e1f011477280290c52016c099870f1d1515360b983190822031466c8029008a01a400b80090a9a039439083651b9a3f9c30e86571ad605dc17a84950dff1bfc0c947218a9a03940e98eba8a9b00a402280431ce60cb40798e71008e187431483651b8105ce0628cd9008a010c0b980e51cc6010c02280e503a639620b9ccd9018a05cc022810b0052010c023861b190a15340e98e63010a40a42a58f128a9b011477280450e56042c2a5c07300d23f821b1c5d305860d8a208c17319b20114062854b0822042c2a680e50e491bf60f482ba8a9b01140218e231ce1152e0228775206a153437e854b0a161c843e187508e430594121912a8dfb15340228bcb0ed21dd479786fc8a9b01143b4831900ea01a488683a50dfa153416187208eeb042c23091488ed30c646078e308e4301145e585d28dfb011437e90350eea011402180f3065639ac0428fe70c36321402280431cd63ff47a446fd88c233ea208c411065a0cac7a244119e8e0ca47a7436380e601a40bfc10b02d105ce02281731d6201140b981d31d5105ce0bf836319b2031407780290632011402184111ce202147f3861b1b8a3214224856f077a05cc1b38f4e8823336406280ef005231f4000c44900010d9e1b3841086c705fc0628045025a0d8c74a80450e1e3be21b1c01300e6031466c83290dfa048c09b8363008a01a400487211b323bc403283691dca071c133872b83aa3baa390c0c50dfa1c3e022801303a6077c0ec8f1321923c2a37ec12d008a3a1c0e98e8a86c705fc2e5846d02fe336406280ef005201cc02283630e1e015c09b8d751b8a1c840008ef91d2a092411e80470dfa186c11186431e72315c856470f82fe0d8c66c80c501de00a403980450086011c30d8621190a190c3298db50e563be47388e950d2e04b4856870f170e088412982b1054e3ce2395ccd9018a03bc01480470c36190c0228043065a00043958249048a08f412787950ed21dec3e981ef0f0e390486f8087025a0a0c08a478781de00a4023861b190a01a40228009010a371409680651d0e09dc81486e50f0d36d60bf836319b2031407780450f1a36dc000815a86c701146af8db506c636626dac0c5026e357c6ba8cd9005201cc02280131b8a000477c812304c207647874d75818a01140218e711aea368e0008da29abf01cc03480130012357c0324da3826e1d026c9c3190e2301d403491468a93074c637417f99b20314077804502fe37740778029008a011c30e86291a6a0d8e0e98da482ff01d4034831902fe0e9466c80c501de00a41b2835d008e186c01480450a920d8c0e981d71dfd0d8e02280431dca398c78c8ecb010a) (ReplayFast.packedGroup 6 0x17a43e9c55d0ba51f462b186ae8f9f0a1c2ee44258bea10923e6c57b21011f262f885ea8f87143c5b247158e2a16ba3cdc2fb09510d9e1b38b228f2b144430c477b87d61dea3c9cde71ec91e1e369871d0bb91dee8058f6d1ec91dd617984a28ed31c14803473b84ee1cea3b1c6d10dc51a5e1cd846708da1a5c0b284128eab144c8634741828201e239dc6930e5301840e7471180021d8a383c5831eed1bfe000873a8db700043ce44258bd617a42cd84248d9701ac0d9801d02451b1e2cb85e88d4f0fac41c46978a9e131c29d4693823e01e2229c28f200a406c2ee444f88a6113c22d8c2e8d1b144c87a46578b0616244d54453985a114c657465587f22bd216ec3d305b919462c587d08c9f0b2c349411589fe0452326c0311fd9191601590ca80b317cc235402f805e0162320c02f1a6918d61458fb28c6709cc36d429b8bea0a6a2a6c1fd0a9918be27d90608c5b17c489244ed89da3112313c5ef0c81181e2b582688adf1c142d6429b853644ea2a6c27504d1152e006801f05e9128616d900088c7410c2d7445d8a8a42dc2d8415981de00a40ac444783fa09d4135442586fa13bc29a44078b3a0ec41ed43ed9b5a3a3a1e3c45d21aa3a0a1e1c5910b0e16345d3437f907610d43f2436986ce2c842878b2486cf144c2888b1c86c71234011435f85a231d21a4c5ff0a9d0d1e165834685f312d41bf424d8556400c1534173812e2f720b5c4fd091e0d442784115834e071a07ec5130bba1c6c33986c9044e155c2554065807a0192062c3ed07e62d4202ec16b223e05a2001c58508e644a42d640018002000c0b9804300ba0c94060cb131cb901760218cf719f20efc0218d0f19ed0006021800302e601cc03480c101fa0004062805d19cd031618c831f049a010c319807500d2451c191804300e601a4725805d821605aa000c0fd0182000c0b9800106320c7c12680430c6601d4034914700b90006001804301fa0304062811519ea000409c8740822b010c5d986331b2503f600181730086045418f80fc822b03043178043000605cc062801505f233a46738cef06be33d41b28359196e33cc0178137059e34d431386430d1a0d1c1a4841909c240c46728087022a076412981b319d50d7e0018043018a00041af8cb71abe3394096874086bf368c06242f980860c8c17c8e650086074c72d42f980860c643ba82f906c60c641b2910f01de00a402180470c3a18a469a8d6f03c235e217cc0431cae443c0f08e6e8183000c0b980c501820d7c17c424d80860934600435f88c2010c1af83639c8a074c723435f863e010c1af83631cae074c730436380860d946b781d31ae50d7e0778029089204dc63e42f980060be207ecde319d103060218003018203f2199c62b0cb2064a17cc04301fb33b402181d319d103060b9800300bb0c8c0218e5b03a63992001c0c5000603940604003800603f406280c101c6370c02e84610a99017607e80030c9e0114021805d016b15842ae83e480bb031407e800300ba03040718dc30c9e34143aa85b7016a0c6403a804505f2140c28384fd09be168425e85370a963faa17cc46306c50306001872480bb000c07e83e7018a0b8c02e85b70182038c39883330182031401480fd0b6e000c0718319010a104c1de90a881830c6405a80fd049a0be42db800300e601a420b84630942030217cc003018a1c94072854c832b10b41ab40b59cea2ee202ec0c500ba038c00080b502b700bc32240b581fa16dc00180c500ba038c000817306460214051831900e6104c1de80c30c7618dc35886510716056c0ae812d03ce44ac67f8cbf2056357c10f405d8632000c07e8f8500ba05cc1918319000603f405a8463049a06541b483c2832b39d403980690183319c2e940b58646153202ec173000603f402b83230632093402e8dc30a9a005c03a8c2100e601a42318c6706bd01761c1831909420dba001c173018a03f402e80b50006042c0608d01000234740858d0101c202140098195018618dc0ea8d1b0ca2347c0ad812d219233f20cac3c51a55030607e805d0216340c0b980c5010a03f41f380e100ba02d400180c1080a10341b383c705f211240e981e1080e18ec32a869702b6065400380ab048a1d92203c449018a1ac41c5840702721d2a203d0b90b550d9e22487cf06ce030a060c173018a03f402e80b50006042c07083e7010a03041de84071a06000406187d306cf18dc0ef865103a605740bdc6110b61030607e831906cd000e0bd810b01c200bc04280c100063402060cd03005e02140608d3482f705ec1b283c2818318ac31b80c305f203020bdcd2f1a4d02d602e80fd021603840628173016a05ec2a6842506ba00dc1648447078a331c0608d2a888f021406186350c5234d41e1ccbd03a632fa157c3e5081d05ee0b9805d01c203140bd82af059e0f0c212d15b1a410f0e01b8085078634c468e90290c6a181c0bb8d108787074c0ea8d1e855f34940e98d3682f701cc15782bd078605ec034800904ee01921e1c5d106e10abe15780fd00ba02d418c83c3084a44341b84425855e117c21285d3002a40b427e81ad088d15366818d00888f33745df44258b9a0dc21e1c3c3077630521e1c31900ea01a41d28c6b07772ef40e98bc0855f01cc1578c1c82fb117c2e940b582e6017405a81d31a7105ee11e82a6816b)) (q (ReplayFast.packedGroup 6 0x23826f1c57504d137761f385b09bab3dd42d54dcd8b4215e24fcc9f9086e22aa6e2c28b02fe115c22582b722823eca0bfc28b1eca33fc380844d1ed63eca00bc01702fe370e5a084351205005e26c80169b7710d44ea4db78a321a5c7e590c69b5b140c1a44bb992ee10cc4bc40758a0a0d2200bcbb902fe005c2f8850300ea1f4a308c6110b592ee62698bb89b572b246d3c43511b52ee60bf8bb91b032d1421a89069773360423a8bb9073617f41a2850308ce0f9c6d385830b5e1c0c3708daa9b4f05fc6d2cb47086a24226c0c17f1a6b2cf421a88fe977305fc3e94271840609c23e9c7d3086a10cc47e4b13851631c23e9cb3b086e23ea1abd0bf223901d61cd8356802f140c2f8817f002e16fc02a82771a5e1f4c5dc855d00ea34d21abcb131b020d5c7f78011226d31f663e86968bb714642c585da9abf07bc7054b87835a09a236ac1251abe09b20bfc50302fd1b1e14c860682ff134c0bf44cf85f60fbc6d244c58dc61b24254417f898a17c46d38d790c5a05fc267897f16ae2d7c6c88a3e899f17c4267850d1af218b42df83451b5a1b1c5c3825f085a0e9c6db81ef1b8636ec5aa847b0da9370e4bd897d08ea1b562c986d49b6f0d144a58dbb147536b61a28dad1b6d370608f82a3085a15a42f44dad9b762d546d68b5a9b7711d40c684e320ee43626d6c47b1b5936de4bd898312fa11d46d6caf52086138a6d3c4c5099e1434316834513ba276c23d84e30dc61c1431689db15ea13644f04da59b4a16ba359c6b30e0136963848da38d8a12a26cbc0b904be17a26c8c18d08e61efe87f87cc8ec7053c825470788e616147bb46d58ec6138a273c1ef0b261ada267c5f10b7e1f242f285690aba413421644c582fe0d1436a84c50afa13446c488ed1212220c481889d11b6133c483870711fa0e6c2fe846716260f9c0a784e68e0f0d142c183f50b5e1c0c3708697097e2402262c6d502fe0d1444e87071212220c48188ff031a11d4262849b1b2e2402383c6d5120605fc36a889d1106242447f8707120d1b5626986d48ea310dc5a846d5869605fc6d184d90bfa0e6c23383e7162601541a286d51b4a1d446d3818d1b5a1efc6c88ad09b5b17f41cd83451b59369e1cd8b130bfa1eec6c88acc8ea30e6c58985fd0ea236444b24da587362c4c2fe87651b22270236ac6d51b4a369c4bf8b5716d206342c185af1b6b1c0c33482130aae3dda6d3c14f1b4e139c5ad818d1b5b11d486c86cd0d7e36ae2718cb78a1a153a273c5830b5e1c0c38686e10d160aec2a7850d09c6139c2ab81b7196d369e4c185830b5e1c0c3708697099225f26d2c6d513ba27847db87030dc21a5c26489da8dab278c5b5898516ba2dc40c690d90daa1b0c33787091ec5368e0bf83451b36368c6cf8437169a2d244bc818d08ea131424d8d971695368e0bf8d9b1b3e10dc5a68b4916a225e4383c18d08ea1c1a6cfc43713ad366e21b8b529b33450c67a4d978d9a1afc34b4d93a10a085a6c8c79902c201e26c6c39b08d935be1cd84669ad7168418583da98cf165c2f24af58b0a16b23e8c18d0f9b07bc109477b84e61f3239dc18d042d1a5e23d851909c51a4e1398203052a09aa0bfc5bf068a09dc5c3817f0be235e457a8bb91a5e15842ae857d085a1794133850d1ad61eec3df87c70ee211d42c48c6709c505fe69b834b0b7e09dc5c380550e5205fc21b8909120e1cf403c86931ade02e4140829f11f21dec45a417f80aa09dc1a78729069616fc5c3873b0fa205fc1cd85fd223e1a5c7b9834908ce157420080b905f21a4c02183e48e7716fc13b8b870f8e1cec5a8417f84ee1ca43e8839b0bfa3dcc2338b13085a047c0bf47d18346066c1a5834f1afe01541a28b530f6e275c5a6858300f2008c3498d6f085a0a7c1d3857314721dd40f78b4908ea1d8c274473b87361cec3e8466b851619aa6c0c37506fa153a6bfc3b9024210b2319c56b0c6535e6150859f0bd135d62df8203213535be21685770d5d35ae02a837d1a690b5e16b871e9abf04947c146078c0e17a269eca3705162d1a69cc203053e09a269bc277038d34d684a80789a5f16fc8294d2b8b7216742bc4d278b4212f2692c27b039d305660a85ae9a470d5c1ba83729a4301dc1564d1f82aa1fc268ec15119fd346e33d85832081344613d87cc9a1f1b8c352911c9a0b0a0c85a4d038bde1b1a680c0010f5d33fe14590b4977f00043d542638226411203ac277002e3fe42f4835704c60a8c16990bd00c22efa00bc01700e933f62bd85f90ba533ee1d9802299f340842d54cf58b1e0a2c2ee407580ea0d5a2f6c2a10bd933ce2f9912299e30e6c2fe854e99df0e0c2a04ceb8c0232ba2f6c59f0bd933a67d58c7899cb0a1c8038fa518f133768098fbb200d332e1be8cca99b3166c25e4ccb836600841ab44638b0a118c88b47698ed21c6a663c5730ace0f6a65fc147197b025c0924cb7a02216c2335c66b1f51109614c8424995f0e5c2334c7d8b06319e2b786e298af44d41ab4c458dc21bb42a04c2f8b16144c2ed4c2d96ce144c5af4b1f8a22146458f4c218a2214645b04c1d87d60fd4580441188220aea60acd7f0e05303e011820b17970ed42bc47d39ff217c43e94bbf873e0dca5dcc5bf05462bd23e8c2770b7e17f458985d3214a1f425c3c57b20e92c8e1cd8fee962717f42364af58be2) (ReplayFast.packedGroup 6 0x45821a3c3471e5d2e462828b908c0b32148ba83ab0c0903ee07d9179811e036a705c14b01b936d66da85511c1536d66da85aca2ef09d410f5175818608aa8b9c5770ad60f7a8b8cf6d130545be362871ca2db0edc8b5c355085545a628891249fcb1d547f29082a24b1b4c8924fb384f617fc1624c45988a138a7d1c58f1f463eca7edc14100a201fc7ed5167859600e430543c18782021217fc2cf05fd458e043811683073f3c0d5818309e12fe62288bf8978700a45e1453785920c7417344ef89de14da8b0c48309e5453e8a78684a2bf148c2794285850a0ad23bec4cd0ef91cbe26d872ea2bb1224824515b83e238c28acc283228d45560cc84aaa29f19e48a3514b8f6e452621b873c884b140c212514783e209628a2c10f2009450e33c9044a26b1674022804307620f9285bd0b70b5944b607182b6a19b07c435b500d8056433480650a1a142012a894c1f70506089a892cebb2243066c0e3504784ee411a824c4ff20912c8e2818b228a0316e428051198a161dd2665c4ef1995045613b8114a22713f488c510f8be611b2886c151117d442e2868540a20709f42e94ffb80fe3fea87fd0510b590ae60f482b8a1fb07c47dfc0a91f7d43762948078a1b70a7403c4ea19d4241d281ccb0b07ea2d32752cea51be6365481c8e54a1ab01dc29b50cb809e01541b850c980a201542185041a0f240041b54647a062410231bc6470c6e031a85fc48720ef08140c24b778b062dda407c287101d3dbe1038f6e9feb41dc57f4e978b4a3a5a1e1c3c31fe942ee1188578a16706dc15a4bcb8b422f2a857c05100a63e3a843c055210d427e2de909e928f0a2c1438946a1530a1c12c509fa06242661d89120a12b051c06c508d8066016a845c147012e035a844c1491edd421e1698022a10b42146f28cdf01d2372a042c085018542168408cf701de3932840c0e301ca342a524ca4914a12dde1e18b76a0d3163c8345077956e0a0c5385075850e0ada839c34f06d541862c190dd1f6d407e2d190310af129fe80f8a7ea0a70a0c558504f85a240ca826c3f51501412e04d8578a08316945e5503383fe08040115031840a40c21ebc07706210f461eb83d10af140c61038022955f20d41fc8b0494ff29fc1478a2687ef211c1fb8b5095572abc28c8aaa9f773eec56a4fb9875211047dc4a1399ea284c2ee502d850e095a814c2831051408653a828f142d407e1458a13850e284a80dca4515323d7c56b5011850e1e12049c093012a15e2805c1f103de2822801c09907c13ff614387549feb16145bc4e5b8b5a401c72d4fed8ed2459a7f3c5e30af13f8614586189faf2ce442483f116213f565638ab907e220aa790cf2120fd3f1e1f988449f772b1c1f9882a9f5720ec1f98b2a9f0b0a2c33a4f8392de0fec3fd4f8196160fec4214f7587f620e27b6c97507e61fea7b4cb3307e6210a7b1c97507de25ba7accb0b07de2cca7aacab907de2b1a7a8cb37108e0fc45874f4d8b0616245374b778b162dda7a4c2d106253cbe23a84e29e470e5c1a143cb88820f2a790d0891d753c7e14582b49e37144485c8fb687970ea41e54f1985c6000a3cdc50f0f353c3e14c8fea9dab17cc2334db39b663b52785c39708253c1e0f48e229e0b45042ee4efd85160b5c67a4ef9872e18c277ad04f1de30e741c8807886170f9418584169dd70fac5974e0b9c16126a245c5a10af20d8e24583628e2b160c38a46d183de163c3684ee78a060dca687cd0f1d753b7e76f85b09abf16246af4ee58b563b7e7ba90d89d9b17c47b44ecba2161baa6ccc28b0a223662763c5110f0d3af623986f88f0f1e1c75dc47509c93ace3e68eb1a1fa4362755c1ef1d53063488942c7858e1512753c1e91ec23a8e74f82b49d43421410a463d8cd218f260ec58718390fde1fb8b0e9d3f184c3444e9d8b36179a313c50d0502189a2a6c2810336153274dc3451f8d3a5e1d985789c27144470e4c7d9c2631f274ac34505c60daa749c51119e93a46156826a9d1707a42a14e898a2207a470e4e878e121b142554e858a1a1792741c15705753a062ce87208c9319243054e7b8afa120484c4e7583d21842738d0bb0b5939be2c48585147939ae2c785dc9ccb10cc5814e6396a60fe442440fd8b1e03f2730c1ef0b12089a72dc58513fd395e027805500ce01c486d4c1d88f6143c267472380021c8a1f4ce57183a0fa272cc20904d1005600a80789caf2cb45a883ef16090fa659b83e9161d27962c185890b0a299a21fc37d0d8d10f623d850f09c910ee21e89f3087627a221ec43f087a2792729c26b04da014c1044e4b80a2014c13642098412082c0114e47890e061250cc5890b0e2862319c6330e41348e69183709c8307a415a4a498752292271bc5870b122922390c5f5053217a2280c57d0a021c82718c5831f7d38a62be85bf0412121c2bc4e2588f6146484590c69c47450c2ee4239852a080c119823901b1387685c90069c2b080c8434e13a00e1c047b5841b0bb5384610182a104d1383e5a684371205319e0c685831c1d1b1e2f78c66884b09cc21285f50d8d31c60f4818d18e1383e6da90069c17154c8394dff92a243dc4014dfb8a0a34ba6fcc437115937d605481510cd524866fa8b83086a24826fac433086e246a6f4c1ad1f1d379e6f388a3086a27aa6f3c433086e2282470c8df0866)))) (q (q (q (ReplayFast.packedGroup 6 0x275c2bd857f04a2268c2b185cf17662edc84582c11fd609ac5e289e3051e26c2066d1990fca039c1fc80f101e623f445a85630b9e15ec2bf825117662edc845816718923fac1358bc512120a3c4654037800a4664017857f0afa44c405488130b1200dc41a80cd099221142d687090c26056c1ab8f8120e20dfa0adc32b064e2ef40f08540819b20d41fa883d0afa15ec8d384de809306348a94037800a15fc2be9131233202a40f785890b9e173426684db108221142d68ed70e061fec33c81c7033639c47d88115104604d412d402f8afe20e447c80a913a500161248004802b05946f2400581c20eec8cf8005002a00dc01780cd0092188435d861b1fb208f42be85cf0af617342bf84df094a0c0c0ad8b0f139a2ae45838a2907fa16240f784490b5a36d476b87030e02062424b896f0cf21b8433881c72242066c826811520723aec37c81e1011218120adc15b19190336195832d192100be00283bb006e467c2be857b019a00bc19584df02b712d462581e1192d00be07083bb233e001400a80490c421aec06683770afa173c2bd85cd09be12d409b8c43161a2ae41fe81e9089200ba09bc1e103a6320a066c005077600dc8cf801501c215f42bd91a30092186c7ec84df094a0c0c02dc549189900de00a80e107ce15742b0803700b603fc1ef835f008e0b8430d8325190a300c1e08c9e80b70d940708137064a016c0238c2717c21874314864080b70d9405183e7021a0d64070856106be03342158cbd1b0e011c30e86210c52194c02d8bd717f22f9a09bc36501460f9c086835901c21584024861b0c3a3f64314813706be03342158cbd1b0e23b209bc1370c820c2209bcbe105fe2f8a01bc037026e0cb40ad82e187ce15742b080ff07c22c020adc3e70aba171c2bd856108de0f6c1f4413781c2467c00a8037008e186c64d8325026d00de1f3801501c2171c2e6919b007a0dbc83c82e108de00dc582832d1856056c5f242e181c203fc170832d0092186c30e8625190a18a4358833d010a2fd219ec4b5067a0e3e62181e119050cf632686fb17d10b8625a8c5503c232b209bcfd90afa15ec26f84a5060500be4b7872907490056014803517750016070844b005e005400283e70b8e11bc47e803787ce113c09b8c2a800b0c6419c833d05c200dc00242e19896074c636400585c22f24024861d17861a4400282e685c30b241ae82e718161a3c0248fd905fe2f3200ac0a307ce112c01784cd047a043418c80e117622f5419e8015184e30946048bb6802b01f406f80430632157c2b0812d071e0d741708bb5028e025c00a8023004a302c0248bc7179a2f2429b82ff1fb21a3a605c61b0c3a3f643488537191a0bfc64745378a6e0b9c1658c98976b305c5da8c19181300dc29b915100912f5622583e7047a00bc2668bb1063203841a18bd506c230245e78bcd1792116c7bd82fe981300a4024861b1fb2302c17f8c091935302e6518c0988b60e1a5eacc27176e00a4024861b1fb20bfc1b08c2897630f9c051810d01be010c18c85cd066e0ce41b5831706f603345ea8bb100c201e25eacc25176e30ac01b844f070d2ec62bd83e70b8e11bc2be857f026e275c5a88b4908a33b5c4bc413788a2116c654402f889600bc09b4309984e0bfc61443079dae220a09bc5cf0b9a2edc5d881371776073c5e081bd110500be05183e7089608f4086831901c200a4024861d0c520c1c6c3802f00520c64024861d1fa6021c05643078146037c02183e70aba15840a39091012e0f6c1848307066e010419c8081002a008a017cc0917aa00bc60581bd18212dee23984e68897112c1f3855d0ac242aa225ccaf233e15ec5bd8b2d029e15742e38ac7166e13345988af50e021c347b5868b056e0a042f48b39089630ba657c3e70b8e32ba8cfd19f234f0f9c2e38d6ea15f158c2e790af054d46960af846aa347468c6468325178d468e18e832b1791467e26d919ea343162487f519f8992467c83c856108561f4a8cfc3e70af60fa42ae856107b5467614085e8a33715f433251998af615fc8cbc9e1108e02a44834f678afe43ba066c55d0ac203341ef4b7b8af63d9c5bd51958b4608ca8c9c4ff091213ca738c47b0a1e39c2319c1410c65464614c8d02a24344847af518f886240bc1f2518b83d2462a8c6c1e90b5a1c2438686130d16462e2a182b5222314348884ed7831a36d268bcd17064a3b5a8c4c52b05353c761948f1c8c8f191c01151878b3a17a28c2c5bd0ba5460e14781f704ad460628884e4a2ff024404a842c9ff70e6c1b54d7b8a4240da579c0531ff529ee09b812d1af528865798a7b051e28828bec5e90a6545ee1bb83149f6b3d7c1418fb4a16f17d486d85e89cff15641e64dd3a28244526e7c46700fe11aa6c3cd87181204dc5ea4d87826604b45eb4d7d9afa04cc0968d869afb35f409b8e7e9acf374c6b34d639b9e358a6f2c60108d535a66b48dd7025e37926e9cde1025e374a6e7cdcf025e376a2a2d0b70a890cce01881bd06661932676cced01ea03a47334ced99da03ac69d40c38116030a8bad0cf035542560a48267013d248e1a2842a84b307dc12c420d8042007c10682d491bb025c84a431786f60b6418b482d905a055c0aa87e6905b20b40a988dc90c7218c574883302a623aa431d17512460544431517582ae05543fa516189f6) (ReplayFast.packedGroup 6 0xf41b7504f9726044c49c504da09a2e9428c8ba8a09b14442898ba0a0972e9c5d7850f175940e61a9842b077202c4814c03f204700ec8894ff5a2de19427bac53909e109e630082789d973b2c2a04d719ae20fbc7ba4d71906a0fcc58041b9807e0bd2019c033037235c27f4c23d046a02ca31ec0bf0c793f4e0d481849fa310d44b84fbf8a2638727d6c43711053e8e0fb86f89f3b132c548402f831a1b3c334802f093515462388551220a13ca7bdc8331edf15cc832444d850e3edc38a870d089a3dba2efc2870b0632042ef87150e3e115c7b7c68b20e931967d187190e3e19a433c868b18ca404a640c44d0172043c19e4c65a0ea31948544bf197e232027b3c0011a0219d43d84f4b81d203ac6624e5f8152236a19bc507066d393e30085f904a114c62cd85310bc9015e022904e8067015c0dc8e4f037a397a018c027006200cc689430f85b60c3a787c00f003a02c2782c03f19413bd648088410152276a751c601224d3a862888eba99ab166c2f44cd3854e17a2667ccd319aa06dc6674cfb833e10f204ac09519f5399627290e504ad18f605480f70c7a3ea272dc5fd1b6d073627b83610399159627e9164874315742b283a09caf00840d54e5186a63e7271dc491106537b627f81a704ee07326f2c50320d5377629185e69bab0a0c6e9c151234136de2dd907a9b0f1f347d68cf49ae709f4819821e9677149c59d4ad982a2298a293c58715b2149c37b8b2a970316c407b86150e152b6e2e591a48a4f149c56cc583168d1bd613e821e8a4f35cc2938b810dea2cea523cea30a851de62858caa8eef142c0e281cf04ee332c1b747639dea298a37ac5f30a62162437a87631fd6291c3bc877714360a747878ada948f438456447638dea161c2c48a4721c22b6215cc1e905723a7c2a146f58a1a16046c383830a821bbc37a87050d163f343b18ddd00b1361e2f985811f9a119c236828107ce36160a78a629ae7161459f4b818f022e026b6c9050152277a6b3c8fb01522752062c0c51ace0fe45964d69872e0dca6b3c0c5166d1a9e35388469ab7080c7b746a78d4e20f26a7c9610652355265ec4890906137a12ac10f04aa10c41a28db6995f07bc7df4cad8b7a32ae2bf91029953143c2a04ca38a12128a64fc50d22c1327614781f7017e0fcc8304c99833e460a64bc4ff038d323e27f81a709ed20ce1a98fc88ea31d44483482181220492407c80f10660a2c147882099070f1471d4c2f83fa45da615c2d1061d00b60168329009530a625a90c2984f05dc015804b0c47064c32e8622866f120c25142b385a20cda0aec2b302b92abe0d986af03592ab627e9036840f081c04d90ba954f0c6c6554a79a19e06ca530c0992095288619c8c74941b031c81190ac895f12cc2574337866e0be2505cff900f125864b08d4f06463d2a4b0c31b063e356a1fbc3f707eb2abc1fd83f5107909be57a86b304dd25665108aad0506299a4abca6115da0a0c55349499292287c1478a7892930a2c1438a0a87a72884145828714190f3e1e983cf0af1251e4a3894912b20a3c4b64947928e255c14189609067203c8148832901f203c40f4a7f94fe3fd2256cf6514c109be23984ac81eb03b407980f51b7d06ee13b826e837306e40dd81b71ae506e66b681b91ca130960a0842c8cb71fec44180a9127d0e263588388825704ac32d42c18582329a60cc03f016d204601e919a84df09bc0a48268901f203c4084c17850e2382609c28705162822605c09d0245302647c83f111d92fe65228a9905062b5a5face6516292fa61408e6080ab01540298c8097cf07a47da4be59eca3e947af4be3809e014c87643c7878e35a23dcc73f086e43cc3dc4bd79ba618d25eac04f00a617242e581cc979b06ec0dc8dec9787142c6974bb78752139a5dac1f11d412ec62838e5705de432a579c05300a2080c1374adf826636123c6c78d1acd09b6029805104ee09b2182c05300a209d483741eb860a07ac89c48e380aa013c1cb836e91c3232c21b8a8c919f0edc21546fb91ce23ac3aa88e28d6b2b2c21b88da8d1f375488e46418a22160c2d591250e11181621b88fe8a932a2c21a88ca8a6f16e4609444f889e2a7421b88cc889f10d421988ce8897238421b843515bd0ff613b83fd034639621fec0230242394a1f0c34b08550f06029805519290e5613e81c683eb0a1c7829074814f07d40538214867b0a1c8a7907486130df429c4303868a3cba17fc4bd09bd0b061918c9c806f16247f487cc805f155c1094005800a3d9c1f3857d0aba15fc2b09131225600bc01b82c101e246641fd83f9060602a447688fd099a0bfc26d8901121224142398af50e121b1432882f707b50c0e8cc857f225615f48988f67139a275c26682ff13b608dc4f18e5b0b0a11cc4e087090e1a1b1434582b709b6277c28981df09550b06002857f0582203217fcfeb1daa0a941ca42c1800a1f9416082e1886e20f2160c005005e00dc1f382c105c2132442242e1846e20ac8cc857f225615f489885cf0b9a3b5c3fd81c703360b84424900719ca1c244119169022a3ec2170cfeb0dee3b5402c82a515e50b0600287e52332029c055857f0afa44c4420858508e616b438186cf2106000c10881890df210d4166815b8d6a001a066cfd1093100de002802f0afe46640668037101a039c1fc80f101e6)) (q (ReplayFast.packedGroup 6 0x31e30c82df089205fc1de827d04ee09ec2e5869f0bbe11ac0d78143028a461c42480a901662b5c6eb8e211b9638f42a482830226031c20a84448d3f186416f817f04fa09ec2e5846b035e05148c38635886a27ca30cc27d0c3222720d7cdcf035d18662e585c50b9e09ec13b827d05be18643f285d10bbe119c6e7846b029e01740a1814507c60ef4059863511b60bdc1c19075050e2ed43438e690d3e039419c833111d918d6463914f1b9638846eb828b141918666e7846b02d205148c389088b5f17a476a8f4700b10dee0a7846a85bf05fc13e827708060dec30c8635113a241c3f285490b0616bc381866920260b7c38a841d1acd18d630c837b080609f40bf82770dbe20340a8863513c11b7e36f815101522ed42a446df8dbe465c8a782df022620ea36fc84722b6208a30cc37b080605fc13e82770b96186436f873f05023fac21a8b468e7f1cfc41d88471046044c8a3867b0e0a16c239fc15101521cfc21a8b448e7f0adc34286870cd21c1482b46df93c62784406859d0bd2054487246dd82a2414230cc27d113a100c20086ff06f609dc2e589091196241c3f2873f0b3a17942f481f1050232e430c85af0e061c3433c868b04ae0adc0cd814f01c611b486f81c506f222d403e82a500f11866140873f0b1222d4152876286f7100c0bf827d04ee09ec1bd88db0b962704564882b15ae29d4054859d0bd207c4089901305023fca1bdc27b04fa09dc16cc61911b505fe13e827704f642b416e817f01720b641bd85df07ce1b7447588e9118e22643f181f11cbe38c236ec3e705ba2b5c30cc82b138229d442f8ad48bbf173c2e285cb0ba2373c235814100b90dee13b817f0b9610148af42d982fe0dec20283e704ee02e4087827b05ba09f416c85df0c321b74406884905be453a36ec0a90db9186630c914f05be24222efc2d902fe0dec20283e704fa09dc05c902f04f60b742ef86df0c3322b444b8fb7050e1c3430c868b03ae407236fc27704fa09ec16e817f0172043c1bd83e7080a0b6481785df0dbe32e446b46df85be232a2efc0b9021e177c406884905be208a2efc5df0dbb278c0a88635a0de26c22efc1510bbe3edc837866b1c621c3450281ed0d16169415b82810465177e65c8a9885b342b413b817f06f6101413e84011a0202e4817902704f60ec42e785c504a241b436e817f080a09f41d88277017240bc813906d05b2172c05990c9013a40c4840835d06b201021bdc5cb04ee457c0bfd0ad04f609dc13e837b02fd11364d69005133d0dee16e8d9b06f610dc3a888cb0bbe236a1bdc437113905fe13e89d704ee2a340bf85a504f642b413b82dd1b362b2c5a88a39182602e408786e482ff0ec421683b104ee40bc1f283df067605fa137c58504dd05fe0bf83b1085609dc81783e505b20dec02283df07ce043c13d82dd219209f42e785c50dbe07b481889f90b621c0c226863511c20b7c35a463587ce09ec13b82dd0c6a16c43818679208a066c03181c4889b19e48a8844d136e42a44e249f9a15a1d4231acaa5086e235a0bfc27b04ee0b741d8902f07be0f9c08790ad04fa05fc4fc863513f6269c8a289b68c6b09ec13b82dd04fa37e413e827704f611320bfc27b04ee42b416e83e702fe2d4431a8aa515d229748ac8fa51ec918d647082df228a28720bfc2dd08320ef421b817f11aa230c4748939190218d20bfc43722ca16242d787030cf205fc46b915911d505fe21b900502fe231a8b2c8af118a0b7c458516385060962226c437112e113444c51519bf227ea573c2870506231216ec5cb017216742f482dd15cd367e6cf889c982f305c35a4d9b9b362422856c27709ba255c2cc84cb223531961d88c649a3705445da44b9959e146456842df9a3629e216ec5a50762173c2e586f3017217a485682a522a210ac1be902f05be13ac091906d003a0b7425c849309a214d2837d06f1f6d45162c785af0e0602e433c9144a29f232c054882298cb453c2154635850607dc6328634a2bf233c8138467072e453a8a8c3b10172167481783de95cf0524669491f82aa468242fc58321f9054e0a98ae7123e054442f514f876202e481783dca15f04b483a4715850e1c52856c3b1017216742f48d2b0292302a84cc9572235420605c902508d9255e81780b8929325244ab4a79850e451a2b8c56b0ac615c42bb8a789ff714ac8514f51a04a11a21e4c3a908820f22527c5890b06293a7a3c07f2159233e1a788ce8a4f11242934cad8a1632b26eec5f11bb901be03790ae9e8b140c7fd44ef86fa13ba6bdc12d22c535c627c915e96ef17545bb43c38b520f0a6b7c5051a4914c62f985309aa713e46bd4d4f8b0e133a1e5c58d0795353607390809a9716f484c43c38b060f0a68fcd711ea11e66300879892c315b4042435f98660d7c1b74327864e25841928321063a3532193cd1f1a960cac1938d529a973d141968d4a9a3f353c7a348e58bf2119a417c507072e0bbc1b541578bfa35ba0a9c82f02a6055c472482f9a3e20ba89cc28322092e0605f8b80a20f15f4883510583ee3e9a85cd0b90b59440e2898674a0d70c6c83550ed8a26162c76550e58502298a85dc28304b204b485a50ad86f24312855cd8d0736140c2fe908382be058c86e854ea0f700f489b506fa03241d26c6c5fd1b1941ae23984a89a9f353c7a7506185ea) (ReplayFast.packedGroup 6 0x161c2d6870d0d1605c405b80450a1a0fb41a182e3099a1cb41f984210a1a16b438186790d9e05c40008043099a1f543ad810d0fae126427f811508e2155c23c847709e61e240f0819b04b634a472e808b005642821f6c5870b5a1c3434585a90d4602dc00080450e46137c5df842113ce12243a787b1097a04542d18785193a1dba180c58702e202dc00080450e5e1c8c3d383f306ae0fb452782c90602078434e8d291e06189401643ed8b5a1c3434580b70e4610841f6472f808a0d0c1718357099a1f521f6c5ad0e061b8400087a70e9e3aec0cd8b8d07d91a8e351817182e21cbc3e3477f99ce039c666472f89ba05c4680824707db1c4405b87230f1e01cc0348043002600241f641718db6135c0b887ba88431e3c02181e919da1bf20b8c5850f1e11cc57a87030e121c0433c86c50ce2332c3978cab02e212a4255823519b21dfc0cb80031eee0b2401c8d330f160a0c0fb91631f463e9c0adc08d0842056a6a3c28321663d7a699c0b7002600240588c2e99df0fcc0a88b8099b3136c36d4cab9e321e3c05b807300d2010c009800919561c441f6c1690dfe02bc05483ed210905c6665872f016e01cc03480451e321b6c1a183970f6e05c41fc81e11a8d1cbe05b872f0e45332e29e84950b52129426f8af50e061b3c239849905c632ae8a580451e4502de11e80b68f3b161428790b8816f000405b879c821b43043ea40b7848a004c00480b7049e332c3b8878f00860434205873d195605543db4ccb829e1dc41278cab8f8e1e3c14491a0994b142c0e74c819d5a088c7264c198be63a72609c283056d302e2fe8bb4979b34cc6ae8d3a976b14146554b5188e63a1a4f3c045091214ac66c42398aca051e2b9905e812f40bc04b9091028e08e227bd17509ed189e31382b48e8301443a040a18ac2158c050443b8876279c4f54ae98b8e119a573c27704d1293e7a7853f1e491a9e2c38a4e8c8f3a5c32340c5818a1a9a56dc5bd0af22a961dc83b7004529de2858d6894bb03fc1ef45af8be616ba50ecc190945286e2d687030dc242e40db84e4942716142878a0d03a242e2506c5851ce127ee647837d209127e60b1808093e70fcc65c49f1821202ca4f7c12107720282132c14904ca302a0edc06b00ee0e9206fc0df03b6235a4f3c9fb0882279a4d2cfc5208610f24b0c3ef12e923a61d883de9163204c51a83f3148522ae5e68d6490bf0aa41048e908fd30bac83947e3a09a412a3b1c1a722c10b5e16b875480cb0dbc032836a8e7f3bc403c816308d91c562868cee830b069424881848dbf167c7e646bd86a62ab2335c30f0979176628685648b8b10d44f74427886e27d21bdc9c31132044c4d6431186220f9216fc2830cee458a16dc1c321260d847e442ab8b3a0b44116831082ff14ac81b40d5828a461a063c4330fd1030e061817f0fa5030e0bf83bd04fa09dc13d844901860f9c16f80d505b60aac06382830cd6109c2e286bd0cf209642ec88fb05060f9c35e867904b20dec20e8bd686f70f9c2e5837a8b8b172c1f3863b084e24242e583e70c76162414185c521f51766089812d1ace2f5c4b08fae884f172c1f3863b084e2dc41bd833d17ae176420e891a8cd70aac16f80c7050607dc2e5827b04ee030c1f380d50c760b6c0bf827d0cd6109c10a86671ed63fc47af8259209e163c0ee8a128cd70aac16f80c70b96030c1f3866a8d7b172c34fc68506f60ada335c28306f6468216cc37b0cd50aae16f827d01aa09dc13d817f01860b642e583e70c760aac2e583e708d6053c31b88b5146e044c19e463b8b3a17a402c8639828a334a2e2c67904b2044c5a342db81860f9c13d85cf0b8a172c16d4637934a10d444a46358506468230fc5cb08cd18660758cc88bbf013c0e245d982262d122ebc2870adb0adc80c900681ab08f406a44459092242405489e281ab169406183e704f6172c23581af01aa05148b98232884f27c421a88aa882b18d445642db85b6119a1f6c15101ea333216dc59901fe0f8c8b982da81ff11ac07f8143035d0b6e16d83390996400216fc27b02fe2b2413d8da6818f05fc13b85488187031c20285cb0186119a16cca07086a22ba155ca59086a231206fc1db0c3d030e063823d018e101413b817f01be049c0618e8d04f60a9c0ea8e8e81bf101456d40c3818e10142e5846b01fe037c06385cb080a46948588dcf01c211241de8fdd1e5a3ca40618e6681bf031c2e58405234a373c13b827b0b9e171416c80df22e60f8c7be82a71d2e0aac37b833905f1037e06780df194a1bdc15440c3884e15b406142d9818e172c20291a5216211ac6e780e108920ef40ea8f4301fe39a40618fdd0c763cf435e84270885076e57388eb051e22c208ccd671075031e13e80b3018e186416f817f077a09dc13d85cb0bbe119c23581af0286051408c82d903b639a41f6808b01860d740e183650c723cf47868ecf1e6a05e48b341db84f609dc16f80c70bbe172c23581af0286051413e817f0c3204648b985d503b50b668b985d51d1e076e40785a5046504662e5846b035e05140a780b302323a647478dd70bae1764054841503ea270208cc5cb08d606bc0a1814501660ef408c81131ace3884143828f143608fc16c4119882a38846e581db011629dc08c828b0c6d105605489b083b738f42ec84271c7e38d466581db1c19))) (q (q (ReplayFast.packedGroup 6 0x464415c84791d0211e41248b011a3e20d4587858708f22c3c12190e1139a23b46578a288e7b3c3c10f447988f2136439f463d82a218f223cc63505721cfc3cf88ed0e7a17c46e0862d1af21ef423c47418be236da000c0010e811f5e0008ada8fab000455245af800216ba323c0010c8d1f2e000885e8f8f00047a347bd800242aa3ddc00117e11ede0008d72812b000404a436380020d8a245c0010915149600085248f67000486247b18002282a1fec00107f91ebe000901e8f5b000482c47ab8002303a3d4c001216d1e9e0008e588f4b000486d47a380023f6a3d0c00121b91e6e00090868f2f000484f429780020a5a3c7c00120651e2e0008ef08f1300048184209800208223c2c0011ca51e0e00090a48efb000485e4771800240f203cc00100f1008e00080228ed709d42bf8de48e7f18d45868b0715720ae439f876b049e20d23b5c57b11da17cc5868151048e27340548bc312de06346c986fc8e7f000447685f315721e7c587876b139a3b5c4b782770ede10d45818dc11ee60f8439f476f8be635e4128476b961e17cc2bf82750a6e13f45e18b0b1af225bc51481e90b121e7485c8b090ecb1434679475b8a1614da3a7c1550df91c96000859708061c9236bced711350ae615c84d90e5a0ae447686d70e9710dc58247499dae273236bc0010a0617c4878839b0c5a055c6c686d72106104a3a3c5030a460d4c0c18e50897b30cc25e46d78b3a426221fd055213910e6291909d09d61b5c2b4859f1ae2423c21642b98e5a10e415c843f0c690ae631a8b0d157210e42f78a810e5a165c36384251f9a14342068281106a23b40a88743139a32b415c896e8e8705440549156887f43c421f443988722c3a321c50b1f1910e658684390c6b2c1421b88ec88730004583872d0be643c421c87990e8a190c1c88635216e436c37686ef0ad216042ce85eb0dc21c1482f842b0a1a16ac1a28f2f1eb1190e87085f3221e1d0c233463580021e642f983830722150486d9108887317cc3968a811572190c21c83e7084a11ac2cf814f0c6a28a2321c5810b0a161c84e8fcd16122c0428682810a560ec43cb8b0a887300048788449083216ac381870d0cf21a2c08b8a290b3e3f3414082a51de23614887411783ee458c14190df056e022c09881170c8610e2181c50d06051d16000859b0a6242da21fc0010b2e340c3cc829d216e10fc04fc09f085d1d0e0b2810c8e7b10d458147398a4617c42ae85e48e6717c42dc8bb48e630d147a2472f8a163442396cb03086a23b2392c5af0ded1c8e23980cc8e23017c1b7420b834e378c64740cb8416032c4f746ffa0c23e6236dd05f0ae61a72351c6ed1d151a761a98833212a10ba279c001154a45ac01144eb8ae6159c21584eb213911e62f9810d035d109600090f10b5e4272204c163221d0fb637e8e9f1d150bf60cd8c9e82e31c842ae856904e610ac2128536821b104c2ce80ed8172422c88d40b78a56448a057c50706e501a60a08168808b4344611404394c20362000c6db09ba0002009c47b0f3500261f98b8080031024086800906820f9c17e80690002340439187110dfe16c411b87030ede19a487b400985fa04341c18069008a010c009800902e21d2c3b58409015e1cc405482370002340405b878307da136c87b87db0fba19b43098541094e336c71780ed1b8d05c617e8069081244ac36d823702e21d9403482370b5a1c0c3348fa90ee11026124806884f313f413c410d821a0bf6121806882e316242c2877c821b1d940868069046e1dc2086c6db0f8e16242d687030cd2043426b817107ce16242d687030cd201a43a184db0fa21d24399827b0a1613343a281c70492066c89589a51f821d1c08a873882e301141a182e309ae13343a180030e89043687b806904921c9205ec0a91f7902de6868e00814b143c74540738a6a1792034c6db021a01a4200914a80d31cf405b87250db604340398069016e05a40098009016245243db84090f1e05c40008045008605443de87c70f6602f47228ce71c9236fc17e80a5201a390a05ec1710f7a161405b8013001202c4039806902d204341f38001008a02fc05e8771046a1d948958c15199a376c6f082fd201910861ad842a82e300040b883ec860307bc2c7828b19ea1c6438d8efd0cd219cc80a822882e3129408683e700021e3c34e84c9060213cc21085b10e12184c0b889e708f2143474584cd00022efc3d3874f0186142c892447980021a742108171226a1bdc3db84cd0f4505c6000869d0842129426484f3008a11e40b8850d0a22349c24484cd0f5505c626681708d3b133408683bd0b5202dc20941718b5204341f380010f1e010c23c8f671fc20a0414387850ede080c8ca410d80021e3c0b886a309e61cb43d483ed021a0e0c858869d0f411cb63c7800102e21a8c27984dd099a1f6c086838321621f2c34ec58703ce1512279c7ad099a1f621f6c4cb099a1eba086c00102e20c0408683ed2162108223cc4cd0f61108626687a087db42c43e543018986135c3d4410d8f1e161c2d687090c2616a4351800106020fb4745810d09be2efc3a789e7022a3d9c80887b0821b0fb4022834305c613342c385ad0e12184c38186cf02e202dc000872d0faa04341f984990a86150423c84770f4a0114021802b0096428430d80bd1fb22ffc73943ed8602) (ReplayFast.packedGroup 6 0x1c3439e868b13323d9c57c49618b621c0c59580b9021e25847638b81947e2e044a54ec78cf24014549873d8cf21cf24b0c96114892cae2d887031f82152465589618cf23b3a38ac3fb1f0638f47c08813104621240cf8589051e3b1a187c235061d0f7647c843516550c3e1218245099a0f7438a89610a6207f42cd85f3060a3c642dc857f061e0ae42d4878b08263e7c1934f0d88262b7a4b0c24512c2161c2c48faf1c6d25864b082b90b561c2430986b51e1a10dc1c28f6111053c362d5870d0d1620f44bc8a4f11f925862d483e88e2b0f742cd84cd1e1a17cc4b08715147e3f0484e86391f9a334c28683830292150421786ed068a19e43708f2f1d393f0651b843511691c562c485ab0e12184c84e87150c7125862f982b907de28d42c48f55231a25827d7c437116d263e4c784371119257e43e843512bd3346386868b0e12184c8c5484b8fce10d442543dd848a090c2cd84cd0b7233441ee8f9f1f4f14c40fe85f31e320c142cd86f70b7215fc3c5846d0ee20db462b83b1095d3e7e0fe857f1e0a30ba1eec5a907ba1f4a668c4cd1e1a17cc7f582a701aa052405c86f70a1a17cc15c8f9f08da16c41c18cd09f3f0fec1bf494d90f610dc4a640c587ce11bc0624f8d9dd62b327b8ca2303d240727b3c1e9056a3c7c8294f5996d632ac549473d9d9e3bac39e4e89850e1e525c0ca171d12291212dc1f717b2067c12d8b8115913d3e2f984010c753d3646787d29e8f16242d587030dc211d478d8f4383a2460279ecacd1e5b2b442a68ad69e53242452789849e473c7c29f8fe09cff02fc73f8fa68efb0a8c3be4f198546335231cc5f3221e18e47e64f0d9ca21ad44708f038b1216b438187010cf219c477ccf5f03b244a240bc7e1086e205a098ce4322c60a0c6828131110a44143ef4ef1833644f2115c671017e3e9c0ef822a9d3f100474f4e87a16a33fc1408e8716b93bae2888fe09d9f2dac54c8ad717b2261275ac5c90b96071a756c5191fc13a8620085ae90c310dc43048e7918224bc44788e717b2234a39ec73d15ad3a7e1d88d6a9cfb18040b28ef89ac73f1c59a4adf8b36109251cca3907f2204a526c5350ded25662c38589149907ae04581ea8f0b047c217411b84ee007c0068785023601e21e9c3d312b129ee6b18a7b15be39f274eca8f1d3328ec5ab897b17b22b32525c58514950dee1bd844c9d1f0df40324e8d8aee0f6a6dfc14b07c51cf64b28a7519322b420ffc1ff0e79292e2c3858914952d2e6df8b4a9a8f19e43458d469d0f17cc66a47818f023d32132c2651f993a062be85070a6d39c61458f1f228241fa734c28b20fd39660598d649ca73fac3cc87a49ca328e421b88b49c9b14747f04e4985161e1a722c3ef165d390e0cf8be48ed716fc3b586349c7b0fec41f4d5b91ba356c1194e3590be11a2710c093016138362cf8aa493ef10dc4fb4df98faa10aa6f1c31706d5376e1018e249baf248c34b4231872211b2068c509039d010e11880d10085373e42f846c873f0e7c1c980789b9b3e7c0494dcb8b3e37026b8cd71165d371e59883f31081370615285e89b7f10dc4804183830613d25a4ceeb16910a7e14f807880bf0dbc215805f0fa9369e40683f313a5364e59c83f3109136161bb830e9ae72d3c21b89048f67058c3d942eb85d60daa6b8c3f3107d16be2f985ae9ad3237411946058c0a2d2265bccb719e9359e2df876a963b02546e6448b8766122a560cac1197e2c74583896f18ce27322a6c7011ed61c0c3708ea10a9a41fa64ec09101612c7658682b9197e32743848b07160a273c13981150a1645a45854ac18486273e5828a29163a32fc80387010e1a3dac34589cf15820a2c67a81d70569273e55c90070e1a1a2c38086711ed616241458cf50b6a41fc15a850d139e074c7304b1d95722c145148cbf161a401c386868b051619d428685130a2215b478f81e9163935767e88880963b25bc58e8151048a20d258ec8f122ba23ca4e7c9cf17fe24f24e7c9cf22ba2772582c74b161d187e1cd861e8e972c1458e88ed0e9634ce1f38156963b32fc5148b0515023edc38186792306066c802810f0e0216241478f6b160e1cb405c842f085a30cc1d385690ae63e8c7b8847308ea2c7427c85509a2319e4098825887bb02e41d883dd204d34361a290269a03053c6c643dd882e422c1f183dd061a41e266ec1312341336e0cf8ea0960b2c145874cd983361542582cb0505722a045888a2911da273414786e5026a337264fc5111e5d2c16587872d05722c442c18a8114522c34476828f193e2c1433f871f0bba1d5483f850d16121af45854b0591da40148c1810f033610dc5828f7b0c022c2c656819f12dd327e514828f157246840988c9f2009332e2448832997f0ae45884cab851e07dc2c18f650e061c0433c8671230607641134c9f8cf61c1464ec5ad200e16245194c0f96222c3455c896f17ff07a478f452d8a5a01e225ec4bd206d06c686781b097e332fc1194bbf833e3aea5c0c42309d12b6e3d0854e954b45f42f346bf8d9a1afc75d4a618be637040d745af8b5e1792527c1510df9282e286909c93df22cc21a8a2a93cf17ac0a2824c8287172c2f340dd8286037242fc06d00ee05a23eec7b50f491f6e29a85ea8fb333b475a473f8b2e16bc363466b83d242e223cc5730aee19aa15cc2b908f2)) (q (ReplayFast.packedGroup 6 0x1c3434587030dc219a436783bd223a436420f880d113a054456c9115086e0a044f18feb13ad107e01c84751f5206246af82cd0112182c307841f0f933cbc0ee84e88ed727648988fa88e1716242d587030cd2270441590f711b5026604c8a3f0e16002452580990b561c04338884315a22ccc89c8a93185e240c0518cee8e970e5c234470b813228fc04c85b1099f1c0c33489dd01f33ec47d44099899e1854004809901f2134c0fd451b83360e52267c6150012026407c8a29146a28ec51e84750a36353a0fdca29146a28f460e8a408263268c51d80c19dae252a04cc70b1eca1c3434587010ce21c2430985890b5203e42098615001204c450c8559017e44e40fd84df013203042678b6112fa2a4437e81e9185e45e467644cf88f608ac6a78d7318423a045b740c18f922c2204cc509072a030406d90911c16026400e8aae8263134c38584cf0c2a00247b287010ce21c0c33c858901f204c43a5876b1d3a359c302476b8b52104c34782e302ae140c2bf88e10fa616fc13a8c6b064e41cc189474b8ed61d2a267c6150e163d9438186790b5203e4209827d0a0a44840e78bd300c611de2bf827d1bca23843e983cb185d08ae23d80a50a1e25bc267897481f31c2c30a8009149616ac384861301f228f426d8a41014a2834115894a81f303e441c80f90e163d94384861308ee002426d8a188d37143c892465d8322197434d4a19966a2cc40528a0d045625d223bc0f91eca1c0c33489d321ee23e207cc70b1eca1c243098477001203e426d8559908221140528a0d0ff608ae0cd8b8c81f31c2c23b80090632136c26b8f650e12184c3808671227207ec11580f883f709f413a895d152a029454840f99eca1c0433891390e0616243e48a9116aa07f477284750d1e1be401c821f03f607e405180f884573d9438085890ab208aa23bc4cd1eca1c24362858908ee0f3442044779eca16243e4847713b51f267b287090d8a16241e6470b942e16a4385800904a11c2e563882b143216ac38587090d8a1f2450fcacf15a6004c55c47c989a616ac38086b90ce22b345678ab908ea0bec2678e7f0a1a146414087c915ad1c2e26684db159e284c56946158b5209421e6c47b0a36455207cc5ab0e16185438086b9017e0f3407c82c9214111de23b8700941f04e437e43038606153a4d4c28915b126461548c3492c3143c8358ca892b317cc3bc411b8b3a3a8200cc019023525462d48ac08e9716a43a5494f8b3a16ba49dc5bd0e250aae1558f48879316341e442658ad6099213cc5bb04f1245e1cd8ee6841709dc105422d8b3a08b2487c5f31b951eae2df87aa91cf162465743fd9b8e2d8a136c26d07f91e9e72587a680271644009447783de08aa172c2e508ee1262405c99f135224ec4058a4f112922fe6ff888c904b17f46fd47f190560fec55c447990460fcc54442dd8ad211e2004c24509920b7447386a700111ca628587288d4f09f4285857f0a6e30bc3e987f10795002616e827d03fe239c6178243046a130c2d486a700110c2e1858f7c8d4f168428581fd060a16fc13e857f0ef2180c353882500222166031803f1a4520962d085bf01622c7400f8091011e3a4403b8c571efa10040be81b906d51a9e28585bf076202e41e585792116018c01f8f7d061f05f41b940098d4e16b43808f6b104a1ae461780a304fa0c3c79e87f101620f2c0488fc10012111c775828110922b6448447f18a1621521e5d17f0161002600483cb1265002621a885916e62954004815115c50f2e3f888bf121e0f2c48b494982a24452473c2dd04fa2e340ff81b290ab018c0e7485184ae1522427c871126629ac57c8dd5156109962bb82650859209635385a91ac6364c4588f691cd23eea40cd00722d21c2216ec4c30992091411a82dc8e7b1334209430f9ac6205456942dd84860b7418785a915a61334560873d102b241452087818ffa0a2c5b742dd84860c3c16e8d730f020c1429885f31e3201e41ce8d6312b216ac386868b0b5233541408ad3056e13340a7841308dd1ff656c88448f03358c3c0463995be3c2c31c478195a629045b389811c862a5216ec30f0b521334560873d1ae60c3c3c085ab0e1a1a2c38186791fd617cc224859b05ba20640fe881485bb19e413a82dd0ff9206618786791fd617cc224859b0b7215fc10f8f051f4e2056669814901721ff64738fc10a9210d408b8ad28e7b0fec422430f846a0c3a2a6c54d16211c561fd8848861f0914187454d87de2ce2187c715099a16a4560830f0e7a1ff440a82430d4e16ac4c8870d0d161534511881912a2443437e454d8e12184c288854d143e3a2c4a7480385163c8c7b0888d15b2200a40ac5a915821ff41218b2a8ffb1a9c1f783fb10aa213c428854d200d1cf62d48ac10e7a090c35387fd0b561c343458949141e1ff44a48f588e7b1cf43fec3ef07f6215441288150ffa213c42881f7051e067c28884751cc91cf6121873c8e2b091438a49499f6e1c0c37087950a223c6c4a481d11d751c5626685a915820c3c38a824312c22cac5c089919f6e160c4c8854d1f6e1c3434587090c262b444bf8f231ec126467db870d0d163e344c88bff15d52cae52285890b561c3434588491e522b5a4b0c3fb1f063e04424882b102607a42c18e708e2b1c541218960941f283c7b889508e7b29142c485ab0e06) (ReplayFast.packedGroup 6 0x136c5a741a18b1216b4386868b01d60fe41f98b2d11f2054488a84350c1d056e03883f901ce16241f385a90fe23eec56587910b5a056c3818acd0dc2253c41784c115ae0d1434b8ace82b7259475589c10f2216242d687030342253c6b3880a81cf056c073827d0afe01c41f382e1079616242d687011ed6055c3ad43cb9056056e073815b0c1601c41fd83f30b1216b438487010c263dac1e5800909a6286426b8b09161a16d44278b10879701c426b87f082b701c41fd85890b5a1c3434584b902b623b44a48cbe82b701c425c80eb0b1216b4386868b0c160fcc073815b02a2468488a8281079635c47f58b5c879716241ab82e3086a183c7f58a99168e29dc61780630795183e1f384791f5629846c9415b8b5a1c2430986c5041e06d447f847506ae3ddc00484db1202056c48244b98c1601c407383e70b521fc47dd8791159a046c25c460b80e20fe40738acb07f223f40a891a105162d4c6ea86a71519039e03880e70ece20ac40685890b5a1c047b587030cf219a41f385a91f5243bc17391310afa142426b8d1f0186253c890886d104a208a173c5890b5a1c0c3348fa9006e00d40f7847506ae062440186f9014e10d4166860b000e183c34a83ef05cd1d9e07382e185c21f92073c07110e2234405ec3f3017a16242d6870d0d160f9c073889d0ece05444a7911513c5039e1f980bd0b1216b438086710e0619a41f381ef1f7a43dc07390ef20d2253c48440bd8b12274c05e88f891a316244e080bd11b521c603883f90b1223f44eb80bd83de02f23adc75b10db2124734884490d3253c1828f4e897316242d6870315ae11d44348a751f4643d41d38d6b097121a62bf882510173cb45694803806a16b4381847506ae062437c8089059a317485340eb8b1216b4380867103ee0a0c11480eb23411e062de8c0a8cbb141c17690728c2b066c8c1451b850e2812267c6fd02723ea2223c4bb07c9100672f882a813315a47e6407180e228fc20084c300e20264267440180e2026422384010012146c2d887090c2628f44a580a51481146e0388a16880316c4381870d0d16202c51d802f129502662698071088e10042fe80990a3616c438186cf14763f046b3839b223a42041718d8d001a44dc48b451b80e204c4223c071088e185400484cf813228f45208a231f81111e30a840100e217f46568fc0880301c472840f99e3607543ca40718132162403885ab0e0619a428d8401088e03e44ee80090cba29ac267465d8b1216ac386868b0e12184c32e8803133224cc52788708cbb21b44978d1d1755133e2c485ab0e1a1a2c0a987810dfa263a223c40100e2146c04c80c3099e002432e8446909f030c740465d8afe030c2c485ab0e023dac381867916ce213c28591210a6e1972427c5890b561c047b58b670e1a1a2c3538b6b0b6a213a223c1531a0a142c47085890b561c343458c2f056e0a040e7844700763272427c92910d225245d14781972a10dc497465d955216d4558451b80e2026426784010a3616242d587011ed6359c2fe8503073632dc4278feb221e0354153451b80e2100426785890b561c3434585a902a605b468282b70502146c223908b09b6105c640451b91a210dc55144cf8b1201c426785aa880f3734058440195a201c62c4809900e2185400484010b561c2430984070cba284c3c08eeb1029101e2008615001201c404c85a90a12197420387811dd62d9428d89a48f031e04495465d8b1216ac38486c50c2a002432e4a1394262954535c6f7149a0de442f910e94ab2d2c3e98a239a1a118a509cd730dee2934283806d06f23a3a203c0c3098614242be853709ae101a4d4cd6d108920564c280a516c91c2e5b78ead16c119762c483cd159d15662b58e8c88ef130c567440189a601c212dc5a909bd056e01c850f141a32a425481790cba2a9a038c0990e1615fc004815b04b63d9438187090cf2184c038897b1d322d545478ead014a16fc13a8b5d1d9a2d62038c0990e1600240ad825b1eca1c3434587090c261c0c37085890b523b94347803900e211dc2ac84011eca1c0c33c87331d5a24044d488408e67359c767455996963ab46cd4477880e3fac37b82810a1a0ad415b8ebb036e220c0a887fa880f105c3e9840720f2409a038cf650e1a1a2c38486130012026403884db0803156440a8eeb1e5101c618c84db00e22d2c23b8d7280e310040384477814a118c4bc84330c9d096e5668acf0b1216ac381857f034216fc13a8a1315a6379435a41a18dc219e44b28a75033e13a4686825a82b71c2c004858901320ef45118f650e061c2436786c50c262b0423a8ee50d1e29ac01c81a105ca056c3998477102a3bac4b08b6488ef09f428281cf1c9a2a6403185bf08ed1cce13e857f0e661d6c52a4ac1907e23fc6ea8151151e33fc3538b5c94d73d94384827d0012026426d8a55080201c440a850b1dd61f0c8924a559ae62d2c285869a94471c2c0048589159a2b3c46d85ab0e061c2436786c50c2644745118ab914aa25845694a558a1609f42bf91250a1a12e456b85b90be231ac2a74a238e061b3c86c911d00722b3c18c84db15a6118c21a864e83432c247568cbe80e3253c0388a4c82b73d9438186790b12458c5f281a102b63e8a495c9371d5a24aa3b5cacd12ca1f444e0470b8b1216ac381866901321c2c3b585890b56))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b40378071080a09142c485ad0e1a1a2c3808f6b0e0619a40658e93070a022c4c284cf13c5032e3e2894f045501c6004824500120104038806f015a162411485ad0e1a1a2c065841f02a9032e2c485ad0e023dac38186e10cd235cc7498d9f0fa62ec47d480a301960b9c1fe8b5285cf1f4c1d885070b3a409c7148345069e445c0118b4b05e637ba038c009008208a4056806f048a0c0c2c485ad0e023dac0388e93080a0e1404582e713c50e162ce894f0be633443a9407196b2277c76b898080df00241228009008201bc06180ad045201c474085890b5a1c047b587030dc2022c1158e93086a2d1c8138345222e130c5b2422b8b1216b43808f6b070a2dba038c50b018601c42be85890b5a1c0c37086690b5235cc6cf87d317622f0c7d483b10c06028c2ce9027019638a41a2834f222e008c1158b4a80df0024122850b0082030c0568589045216b438480090606101403783eb05ce27644ef916913c50b9e2c485ad0e1a1a2c381866901c23ea420d813905ce44545ae406f8a16030c29b8feb00de253a0aac88312f225740aa8c12883f16242d687030cf22f6447043fd9b8a10dc48443f982724452056c4d301590fae2c485ad0e023dac48483858a3a33d2056c009008202b40048245001208a4181c0e11b3e181417383f88453010400482290d6a10143c8894f0b1216b43808f6b15a62b5c149907e8457120488c42298082002435a80ad880a055a045c9051d262422020c009048a0102038c5890b5a1c0c33c912111c10106020808b00e2134c0568193939a0fbc4e940ad898202b2038c08b0082162403885ad0e1a1a2c3808f6b0e0619e433480091f52064c11484d7017a3a4c2a68e81045604d409c916305de1bf413b8f6285df2a041f78a88845723e41f788ec84530f9c28385fd225e43cc1cd84d102be058c65b8adb0a99064e2d484d707d102f659a83ef1619022e020808b09a6130c056c5890b5a1c2436289d313be276c00984d71399022e020819300e20024056808b017a130c2c485ad0e0619a47d4870d0d161c24309822904562404507897c845316242d687090d8a0f345b040bd88161304177882f072e02f2045c0e109ae130c24a85890b5a1c24362808b04ee3a043858eeb16ca2c440098b38811716242d687030cd23ea438486c50cf2022c85d8a9515222a040098a888117022c4654193815a01042c485ad0e12184c3628d730986135c5a586351952004c1c28b2c825710dc596411791f2240417d88ec815b134c020408b806e16242d687030cd23ea401a81ef0e0219c433c8e430506458c5f28229011605e40c9812b015901060388009022e01042c485ad06060f9c3808f6b13a60fbc4e6839707d6277c7498ed513c50fae699830393a60fac4eb404187ce03841738b49060616242d687030cd23ea4051870d0d1619e447f839707fa2d6425c8435027204d42858b3d2342458c3f48281151e09b403182f100810ff61cb85fd08cd0c0e7228b06822f01c400483fd083627642c485ad0e061a3c1718303089216242d6870d0d161c2430987030cf222744ef84351dd6045c4f189b10be6107c49f80a519a2166c4ed441f8a1609dc69791250aba3a12181c6e10bfa0e6c28183031e89106e07083f90b1216b438186691f521c34345841f08362d6425cc8ff141e25ea20dc5890b5a1c047b587b90bfa0e6c281841a883f162407083f90b5a1c0c3348fa9083e2d6477584490b1216b4386868b0e0619e447f8b5d086a04e459e811714c609947438a8f05022b9c5aa819b1349107e28585890b5a1c047b587b90bfa0e6c20dccb70f7a2d721fecd9f00e20024070860507f316242d687030cd23ea41fc81390512298a1fcc5891dca1a3c01c85ad0e061b8423a86691f5206246af841f07560eb463043cb8b8a22a2170c897086a26d20adc28322c604b48d0407182b601c426b84c30b1216b438486c5143e2b1a0adc4d300e301c4073c245001102f618b834280e31ad42c485ad0e062b34038815b01ce2b1c4e08f550b120d5c2d687030d9e436401c82e30dc211d438486c5031202f46af82e501120ea430486a903422b4c50f8f47068e1d9456b41a18a1617f47a2839b0605056e2c485ad0e0619a43b540e7863216242d6870300e2270405ec58906ae16b438186cf21b200e423a81ef03121be4563808907563e6a038cdd9138100260048a3f0012210c05e807107f20fec00483e715a22c2c3e08b4d02362dac14591a1029e1d2a05ec07107e62ccc004c0091026002403883e70b520fec4588a17147228a43b98fc1129e0ec45228d6b147a401c3808f6b0e061b8428c86970bb619d41a2841b204e34f2004c07107ce162407380bd02b616b438187011ed600240d0867917b21f94411837f086e20f4530815710d9068626b8f82801316242d687011ed61c0c33c866907ce0b8400487fb17b220fc3e8880d0e4e208c4a78d6710d9002617085890b5a1c047b587030dc219e433485a922e21f946b88bd90fa211e46d3843504ea07f4004860f1c4a0ff20adc82b017b039c2c4807107ce0fec0ad80eb0b5a1c3434581a1079602f425c879f1502253c6b38c0e897316242d6870d0d161c047b5870310d212e4145911520fe05440ab8904897319e439983f59e522dba1e5c5890b5a1c3434583f912f20fd447e81510dfa) (ReplayFast.packedGroup 6 0x1d9c1218247048a015a018c86f00621e1c4324069884205f202bc21d043615fc1c2841300ae0aa458287e9186a0f3c304845f02fa21c4004835b204e360202bc4131e1e087410d857f0b7e0c143a583cf00ae01a4006809480d31684034857307c901a62df85a10af2349c1d890d50249015e10e821b060a16fc2098f0f070a15fc353803b09fa0c3a012c7670486091c1228025185e064410c805700121fa415481f880af15d42b58577160a1fa4154857f09fa440403481cf00c61e3c02b816b096a1cca02bc56b06ca015c746885280d313f415487e9186a01a427b4191985e0aa43f4857f043e09f40c8800903f336044678c651a3e21a20c8c2a9160a1fa461a84890d6601a455681ab09660be40078ca10e6501a63f482a906a621a41b18d80804b1d9c122824704860092018c86f10e6144443b4025843a086c2bf820f03fe0e1401882a9160a1fa461a8733096212dc71085790016009401d806905522c143f48c35070a1ccc25884b71c4200ec0498579002206440fc8c7505ef0ec46c041f9960a1fa415483850d523d443ad80b91a3d064681c8d8080d300241548b05070a1fa439982f7186a004481c84fd1efe073c2458f7907b20d8c1c18190806308740ff821b0afe083c1828031161e1d2c2df8385002207e41ce8331108e01a45e1850b08ca073c01d80951a3e28843ec81d307f901a63a58de9193a01a401d860b1a3e16844748d808c17453430587d9037a260a198c3851b0235fc81184f283f316fc19384b10f7a122a018c009022a12244e785bf070a13f4389848b07061194018803b1fc500c60048115139e1d2c1c2911306c607e40188d95005633120fcc19105ee0ff439581d3206906462d887010ce21c24350833106fe453430587d90c9a06f4315894b0cb21624322819103f20754113448b86e60c9c1b5803b091630ca438c57f043a1c4a3b3c24704860914301857f10da09d43b3486d87ee105c15487e910d33bb40e98f148d530aa43f486a888831104662483d8012266c0048bad156e2bfc5ec8a708e6721a441e873290d33cc469f83251e69219e1f589071c0e04f46d0485b80123602429cd1f0ea521461f289571b01213e6d58fc117ca152241ec32b063a3502418c67910a1202e26d84128067289c418896b00662b72401caab156d0fae5b483eb152d1f0e3e18c2118591fe670f8cd70652386a359ce570d651fc603685388f872dbc3e18b6a8fd7352479b83291e811fa65fc87cba0420a1c1458a04835706ac7e444698f420cfc23447c58ff2202465587f68f831f5482f47bd8b92119a3d0c39709fa0dca3b9c6030e251d9e3b387508ed700243a847678e2600223b2c5f908d51d6e1b68f910c111c4e2dd87128ea73cfc6a283231e751aa63548d4486233a4403b831087af1f2c1eb8dbe824b0494748474ba116072413547339a8a0c7c79d47279d5e3ae429f8eb68e17167429785e4891f123c359c3511f910f7e81c87d286770f7c19d83e48d570d4464a4441888236f2354cf3f06523cd21e7c4b1079d02562d080b1012a388404784b107c918263548609063e0ca479c46a99e6634fc1918f308d4f16ec244848a825f1e3465a831f1afa3594353812f1ba1122e5e5848b0045031e06387ea8d4f377c18f8de08d2b3e0c4c1468f9cee39b467b460f9a763cac1918f248c1735dc7a58d8a806702fc01946099a820c6c6a14441865a0c8c6dc436990a6216c220887686cf0da41b345db89fe34922e2c03f1c41147668c8edd06463b6228dc1670f41134670080e51cb90ff61fe8d288023007c00880b087fb3bcc18f8efa804f00a40138d6486d30da41fe44cf8bd6169a25cc5111d95107e86186c68837382c7e6440989aa0ae21fecb1f164d0fae0cf8982870b00fc0dc801f01610d9e1b38b24819f169420280cf11d10d8e1bf83fb0e590d3e2cf8424868f1acc2d6430388f614642ed83bf095101c61cb807085cf36ec44e422b8b3e4272114c6cf0dc2447474a8f2e83f7264c5ce8a4f10cd06862c185111435055648785310f16102403c4131919e1e22056d09b06c61eba037c2b913a1010653c90af202500260208a3f0082002403780ad026210147e0902721a60d144a78a450986160c87d86e10d2e28f2098c041015a04c426b84c303f504c602080ad00de002406584d1097e28d45228a3d145211ec28c8d4e819743cc3de40ad801209140568041147502b6004804100de02b42028fc102ae434c4a780cb0261039e76b887a8197142c0618a4510322902056c041026201040568587146902b6020806f142e16b41ab87030e121c0417186e11ed602b42858a45034229048b4907f04ee146a056c009008201bc7e080ad0a160d5c17190cb0be61ef456f8467072e07ea056c5ad0e061b8433486cf08ea3ddc1ab803905c610642058a2905ca268c45a8189014e06840038a4103f61aac1a3850d0a2233cc52240718686142c2668de280df3944020c009048a01bc020858913ba16b40f78fbd0e1a1a2c03880ad12fe240c5078b66815b134c073806f008227745ab8ed712fd022e147875480df039c037407180822b42037c04113ba07bc2c48ad10b5a3ef438186791c1e240c0378a93026a458a037c9dd03de16247de850b04ee16242d6870d0d1604e488a91a116d60a0429b855d1f99010600480410452)) (q (ReplayFast.packedGroup 6 0x9ac1888077028a104c68f81951eba10c47628d611cf203a41b440af80121f8c6f48c9d007602542c58ecb070602ba04ac00916c5024612180310012023e1238ad480d3130c0124031804a090c1238245098600c4034808f174a21cc57d8a6d175e2acc2c5833120ea07d4342850d0cf21ba48b0408f80d2090c0188025098627942d687030e1a19e4345808f156a2bf4537828303f63d7a047c243004a130c4f285ad0e0619e403480310552135c19b848309f60254122808f036219d42869161033606c42b681f91ebe28bc40d88c107f62b62047c5ad0e0219c45778a2514fa43d414781f7044e129c0eb8f1280d3090c01882a9048e09140478a7f01222adc43b8aff14e207dc0c1899b00d2066c12b86790d0a0c3c15b40918486091c018808f004a135c2618337048a02420c1c1e9056a3b8c344861303c23a2a048cad514fe0aa424184fb012a024413e80d106c23dd403b809f1b01024604881e91d4e3b8c6988f13064623d40f082ac8123265c448851304d1023e04780910486009426189e50b5a1c3434587030cf200c4122818300d2066c80d41838fd2060a047c0910486091c01284c30062135c19b824513ca16b4386868b090613ec04a808f03220f9c68f821f0ab21bd210fcf8303d21fa415a419193ca16b4386868b0e023dac38486130782120c17982ed0f6e087c74585d90321087e4a387c50eaa2b64445419183d240742a4408f890613ec04a85bb0afe00fc05885c50fd2023c2d390390cea14348b083e303360f9c42740918122090c56b4091848600c410f8daa8063091c0188b6d00620094617824304ea07f426b8337048a2b4c0488b2710ea0fec43a803f126e064456c409184860914012833709ae120c0fe8fd30062091c2618c2f007e07f413a8091032219d2048cc2f15a600fc0fe82750782120c2dd857f0a1a18bc3cd82d30122024c13585a705020f5c1f387fd120900c60128337185e090c24181fd1fa604542618247048a00c45b88243048e091401284c3066e0454617848303fa3f4c01882f706c60e1474586eb1ed633d4532826911850e161218247004a130c19b8115185e120c0fe8fd3048a00c44c143638a262d8a17bc243048e091401284c3066e0454617848303fa3f4c0188ad483230a0464e826a806300fc1e089e50b5a1c34345803115ae06440fe8275012209ac1408182806300fc0fe827507820bdc4f280310b5a1c34345803f03fa09d428685130c5e1e6c048826b05020ad40f4897c806300fc0fe8275078200c417bc675050209ac048819185da008a018c513159d00960c88243004a002412387e3048a0bdc5c6819b00622ea45d28b9b15f629b45d7858b1c9100c61218247048a064401282f7171a066c00487e300622eb45d38b9f14e23aec2c986e30d920f32018c243048e09140c8802505ee2e340cd80090fc60d8c1c28395006205ae1458a428063162c3c3803102d60b5a1caca651742163c724438597322e5c52f847b1d263f2c8c0436380122bdc5788a2705261c6438e86e10c2610f40e8854285270a4c3aa42f780121f8c17b887315f629b45d7835b9dfa0cc60a8893485ef00243f182f710ee266c57f83ed061f054449c42f780121f8c17b820084d30c3c40e826912a90c3e14585b505ae1c740a886131d16201a17bc00916c60ab449888c311223a4c7cb80a4855b260c423826982a20fb2100c00915a907e6413815111a5060e15a82b703d220240a88892804b07e40c88243048e0914012818316c62dc453f84ff04fa2db43aa87190cf22b5454b82d7224220740a888c28307009427f827d03f2064412189e5030616b4381867915ae2a648908a44830706440fc82430306080428987e90ce90806121819103f2060c1e985170ce9060e1218b6115a6060c0d8c287051628420c1c51f0ce9009612381f9032200941218245036236043a884fd06a60e5c03287f1030506c64f28201043e16b4386868b03621fa45228ad716ca4684001886305c6419a10fc7e9043719d410cc50d047108066d28dab1f8215241bf80eb195507ee0e882b483f304540fc414ba1163a440a5826a83f300941228247048630bc0fe82750afe1dcc1cb81f9193a3a441358f8f00d601dc378878308d107e601f803b0f4106c649381fb15d90646266802482d70544498414d84d20ab4094c26902923e3a012c247004a137a04ad079189e13c2034c4ff0729015e6908b86804b090c1238057185e0aa40128767048a15fc3f48c35012a04a42bb8219029a05f427e857f00d2216a0a6c243048e09143b3802500ae02540948575082605346938d8120e202e486a902a829b090c12382450ece009402b8095025208641008577185e0aa43f48c35082616842bf84b5029a05ac38b803d194a0aa40d8886682d72c143f482a90fd61fe45b682a910b602e4812872702d604e449c416b8e4e144409c8930829b104c8388d80825330bc15487e9186a104c2bf83cf02520bdc25741298b42349c2b98850812b104c2d08c2f0fd2002404a857703da04a41f3907107ca02ec86f8fc0825330bc20987e9012a12d461781ed001212243f4841320e2428c0cd83e70b6220c4381409587ce00242448c2f055230d42d0857f043e15e41e88bcb0ba2172c1d88cb302520254236814f024b298c6d5409588c205343c54057804a) (ReplayFast.packedGroup 6 0x7fc0fe83b11a5600cc2cd85bf21160c2c2cd84470ded0046018802500221d4401984cd1e190046018892103fe07f413a821d1e1e00cc2bf85bf004a166c0088f7f0af212244ac8068843b30bc0ffc033099608d4018802503fe087412187511fd602e40a482a6843b08ec01281ff0be6090c01986f70a5618b401885b90ef20cc20ffc033099607fa0aad0f102a907fe0188751006608d4012859b048a090c31c82f6835b2d2c2878e0e8067091c019409185ea432a019c235006500ee3c5836e8067087413a85bf0afe009476680250066167416a821d03fa09d42df857f007609142858c2f012207fc0088407092634ac1d88858812341c40d380908077091401882d50066009410e82750afe0d540fe82750afe30bc0ff8011055a088a019c025043a09d4018857f0066142c29b8750806700c43a88245004a17cc121803106b608740fe827506c61d2c78782231bd2298464e8413007e00ec1cb836d221e0d141a5814f0a6a06b42f5803305022d8c15b86850dc22da488b8b6c86c730bc10e435b806215fc10e8275004a0d5602b875085ab087413a80251d020b52198ca9714862b544c18b6d07d62f9a10ec21d046a0092188c5030be2148c7c9839f0a9d0c3e1b7907b08d90c1620584de85ef00c46c042d580621d42156c3b1092634aa10ec243006208d410e82ad0ea23fac15381451b1908760188751055a08d40188243043a02646c042ad8486091411a80310ea20ab44058156855b17cc6c082ad013204341cb910f10be14d44f342ad8be6109402c8569184a06ba134cb3716c60bec5874259881616ba11dc0311241088e7878068843f105c1fb9084843b29347f58077054d08065ee85e883f7049c0a485e8806309142bf8031048608d400484ff004a09f429b8be3039e018c0fd8f4d0f6d07ee1ef800883f322ac6f541f585aa08ea0f2c47120b502c61be809e80ab02c402a41b180460d543dd41958b3e17c40c8c5230bc9060e1cb84de82d7161c2c28b30829732a474d846282230b8c1c18f9881ef144c74540eb8a8203a61c1822881c7220c21a897681a3243c115903f013d02c62b990c8811f458c0498f5e806302c412182350012009404780310e8e1f4a058c243046a0024012808f015f13e42f88523201d023e11a8243001200c40128245011e15fc2f980090b52015c10e8099015e0f9c31d8fbb116211e4075837e815f002404c85491f8236ac1bf8be51a0a0a0c0fb819b02a2437c07180e9199e220a04cc4eb20be1a7404c408f848608d40048025048a00c43e9800909fa41c41a9817f1496238435a8e511ae60a0c057808e806315fc01282750062015e27e8536806309d4012857f0e8207f413a8031050209ac6178245193a40a43e94031848a00c402b8d73015f195405788bb129a10d473a8a5120e238da057c6550b12468473a81511111023e73a87ff0fee247c3ef4057902e162402b8e7510c21fca02bc7ff086e1f7a018c2430d69009601284d30486015c01887e880af015c01282470162023c3c08d80811f02c40478247015e2e7c123824510ee00c4121893902a2034433b883c81a309141238877127229c40188ab7004a13245d3859308e6054415b82df0d0a043c0898fa317260e9c83240af848e02c452180d1011e091c01880b1004a015c07b8111029624c405788908297054415b86850cf20fac8c1411191aa054477e84c9100503de12384f901ee0444680858f05be2f5c0fa841d0a1a08e448d41118b1e11240a882b705be2f5c34286870d06043c08881130d9e19e43398f6b230644140cd84430aa21b040a584991f460b341d7414b970a02e45ba40f791aa054477e850d086a08e454f40d1848a091c42380b1804a015c2fe8243001216ec5da8025011e00c412284c90162034440f8a67118a1b7457a40d181ee03445ae8dd5112624b457a87070e06351c38640d18fea034443540f79052374c46b40b1804a015c058808e81a32bd43818d11234102c6680856c811f02c4121808e8163090c56b8243142e090c018800914ea02c412c810f2306066c7bd8daa8163160c7ff40af833e07947da409583c233d2049c19b021e3dea02bc02509b600c41228247048621b2018c02509a600946b38057185e09d40128505039e00ec0688115006207f418285bf048a091c121857f00223274058849304d6024c2d384db082e0f5a02bc031048a090c04a80af03fa09d429d81ff00ad02be04a8275004a15fc2a38db6812b00946b382470486009404a876a80d337a40348820812b09d42bf8e5b04721f4a048cf8f02522082034c1ad025100c6264802580d2091c12180310012009457d8baf14da091443987e306b5009612180250552091c018800914fe01a429987e30402079c78b4025804a02441228247048600c4004809510ee24e40a88bad14e230bc051806916521f8c5d3847b0b260fb44cd8b8d0336139437186e70dc218fc364868b0dda12ac25482b71952088c19080f6812b0254012c4d7004902560488c2f03fa09d41218031048a091c03480af007e0252068c1a3171902560048c9d04d63e3c140819b012a1d5438c871f0dc21a2c21e8a6910de252449840af8062090c0048247012205ac0128c2f048a004413a81ff0062090c004824700d21f8c29981fd029602bc65180d10ae6159c01d8c9d1d22))) (q (q (ReplayFast.packedGroup 6 0x11146ab41938a16017c52290eb140a092440980a9096e32e41838a3481cf00941d0827b0a16028402f88b50b1224242d687091416449203ac02504f618047b983a10a16114487582e707c21e643d440258142009403a808981123b5c273408981ce07bc754888280eb367c012c7b5014211d424a860103f6009403a8ed7084a16c476f80e30e061c240c781890d9e1b143cc874512961e4c6af911d130207f4166808912ea3e6c009897c804b07ec30087b5014211d4270849500ea064c2d882e70e061b843cc8745004a027c1a2834b09c61e9488440758f6a07ec1cd8075089d07ee02f816582ca278a050c36906c602840fd8a3e860f0f9c4a741fb8b120c1c6a840a184f60c2c2fa829901420c2c3e985f503ef09ec27c40a1861644040fb85f501320e840fd85bb0a16447c13d85491f8216246a885ad0146176c1248703038e018c1bf841b0cf2066c0d280a90142411447d88f90046108c05f835118090c2e13d850b00be369487885db038e018c185436386c6277214cc29907f90d8e1b18d9e88a3017c4f1436380be0d8a0fbc6010e16394a019c897112a2284453889f03ee00ca1b4c45106d23b5c03444519b3e0da602f83691dae2614071809912fd10961f3894f084a39f47b1436980be27741b1c9e301320b9a0c9c3e7129e109473e819282cb3b5c4c2407586d2443a02fc01100be059413d90070e12142c8b483630e0601d42968a410cd2277c87b83e58492211203ac36300be059413d90070e12142c8b487030cf219a403a8a9513be29048028135202501d6803870300be059413d850b0dc21c245c883e5224a066c28684e900ea0d143e9827b0b7a37c46354363a00e017c0b2827b0e12142c8b484510a5a0d8c6b9452d8b7e09ec28590f91ade4494030850d00ea0e4c63582970ac63ecc000826a88a3059413d90070e12142c02f91690e0619e445a89051722066c8c188ca86c7017c0b2827b200e1c2428591690e0619a41f2824906c50f9613d850b07360f9202fc01100be277480387030cd228fc7d4830784923ec20b2c01102ca114429690070e0611d43708307130114b6228805f12fd114602f8165200e1c0c3678c6713ba11d486c81a113bd0c1e7a18e1282cb00440b28307069310dc2288d9e860f05941838d9e82cb140c1cd81650a1a0d220b2c39b0a06017c80387030cd208a44ee8d8d1dae059445f444f873636b213cc50d1559082e1a986db041503060d3904713f6425c14b405f8022030427e90070e0619e402f82791bce3b5c5dc827b022a071c30a844e84f3017c06090070e0619e4334827904f6379c64b819b034e113c8099045026a23f421988b884f325346338de680bf017c13d80c109fa401c38186791ca204540e3861511c1017e06090f106a609e427e90070e12184c2978489155a20cc2868e5121ea35cc47085410f0a06a41c1805f0a5914be13c84fd0baa051c1564279802213242ff80c104f209ec3e984f99276158482f42798182367c76b827909cf10dc4bc42798182401c3808889111621ec43c847309ce10cc1d3905f110d0306060860104f63dcc82f8279200e1c0c27c866904923f0417390f706fd13e62dd84fd0182447c2af860104f63dcc82f8fc10a3604544654363915223044d48fa881830d8c13c84f9091214bc060851b13623b5c4ae452f84f213f4751856120be145a28dd0070e0619e487a91830a1a066c85144f9a00e1c0c13c86790cd2146c27c80c10a5e3ea476b8135200a2572297c9df13b61a344d840c18182268a28dc27909fa1754751855f055a145e22182e689f309e428b84950a3600dc76b892509f21a3443e451b914e225c34688a88a2f21ec633889486c713f4879836289f313f4447873506c70e6c1a483631b1913de0d3814c86c705841b144bd8be212f2279c7030e1a19a433c868b008112c60cd84b089d717cc27544f1818609fa275c90f0b3e07fc2f244bd89f2435a116c59f0a56133411641918bfa167c0c844b7815227ca258c50d2325124e24487ae891b33941438cd88917229c4fe89430e9e27d223cc9c11dae2592234c19b2059119653a811512c9118e0cd8ce488bf07bc78f844783a63e5216ac473176d035e16a80d688873b5c07144259eda35c476b8da6884327647d48a3a8193123483b406789123fea021c0c90085017e033805e85b7120c16d4407a1e213ca1fec1a70c0d0fae2958c1887cb01d4286912487bf193c79743d98c02101487143d788763f0a1e9c79b1bf10f461018d6904d50f3e563870d0d161c0c33c86691672274c47c804115110f362d29098876b040423643af8646309a04bc0972329034e069911a872b0b0c2e94385833628321b6c9bd137216d44d6436982c2146a1b1c1670a490d6e2fa8299058a3e24319877086ab0d4c6478f7500ee027a0e6c277034e0732198c833061706943e042f78d5a3e1a16ac3b50b3a400c69542af82be058c29242ad86a615947ba87f106f20192152c33f081d0a760bb833284eb040c157424797e21aba122c5fd230908ee38a8b10846b167c1528aa4845b122425e422383fe13d210ec6bf21b107fe297807883fb41c42ce83b10de614d4116837d231d01a67d6897880670ea475e40318be6443c0858466804b17d403b829d0fb5004611a803309960bdc12280110172009412280110afe) (ReplayFast.packedGroup 6 0x6760ce843c845b08b429585c922450bc628682eb89061592170c2ed05e61e2216ac2b9158902060308080840b359445581bd1c090616102818485470d2c04f406589fa01b41a6839100c909e61c183451711088e285911306a6088c7cc425786a63e640ed809e844701840e181db044508e6619835f06e107fe2c6878683ef080c150904680330a7c00c41e586a63e6488981ab001e3f8a0c9c41d1f85056e1018fd2825316ec249411d921e1e2a075c39d00c227e2048c06305e229da00dc51101d5002e005801b0121044e86483e100f103a602985de81bf0d44175408f86a613f437f40898a2241fc25c80e90e31017e4678ceb18c900ce2ff81f6804b004401280090066017c0448113011e04a42c485ad1dae037c0ad85170e12184c38186cf09fa02641a9811d02fe0b8c65d84371319056e012800900be023c08980df1dae00cc4c041298b1216b476b87030e121b3c30980df111e145c27e8353023a05fc1718cbb1115023e02f80250012022404781291e061522094c0251b55023e2c485ad0e0619e404c86b5011e2382089c0890b12009401985ad00be002408982e70e12184c38186cf09fa02641a9817f13ee04741718cbb084d04767cc838304321502089c1130112162401280330b5a1c3434587090c26017c004889905ce22a427e809906a6082c0bf887909163d84088800282270094044805f0012044c2c485ad0e0619e408e8435136a270c1418cdd22c504762c485ad0e0619e404c8437136e023c4e241138112162401280091132225c2d687030cf2023c17340df89fa09dc0d38ded00c60184247804f04121e9c094877d03fe02be1a684f48113017c7e0802500120264728405f80660094004805f01be022476b80af022a2612057c025001200cc02f80df0112162401285ad1dae1c3434580091aae04540578139222a2592057ced70b1216b4386868b0e0219c4057887e811316242d6870d0d161c047b58113023a28044e58089128a082c20a40898b5a1c2430987030d9e13f474580891ec214341a983830aca07941b5411d822a16242d6870d0d161c047b5811d086a270478f8cf503d2143411c8940823b272467a850d04720f2a089c899115a22a478f8cf50b6a07a428688a722ba21e206fc02500be268c76b8009022a252a02fc033004a044c08e85891aae16b4381870d0cf21a2c02f80df02b60fe454c40df8b1216b438187010ce229d456b8679051e460c0ec8e6080bf00942c485ad0e1a1a2c38086710e0619e400480df1cc2017c0c981d91ebd064e22f88d680bf16242d687011ed623ac463805f0df504760898033023a401c522411d823a1c343458193140a13cc5224193823a009406f88c103ce0ad208ec025142d044e01280330012195c2d687030e0219e47b58671022604740c98ef905c1064e1a9808f137626f47c2827906d9047600489cb135a113412b851b021e3dba089c0250012267c4d5899d050e19d428682390c6d02be22f889280bf122428d4033804a002402f811d0be200cc13b83fd05460c42019c025001204740c9805f0e7202bc185862d149600cc16a830f022610dc2d687010ce21c0c33c84331df22332089c0250012064c3168a4b05aa16b43808437115e22dc45c88bd0752044a187c0250012064c057844a85ab292c012900b089616b47de87030e0219e4187834902b62a7454d82d515410d26488891d05aa242a187ca0914b62924089c473219900ce0128009023a064c02f80af0e720c2c3168a4b022616b4381843700650c2e0618740822727ac4d388a3138a26dc2c481130b5a3e948b1422982261b9208ec11d0fa6009408e800906a6354c4f285ad0e023dac381867900be082c114800915ae39440478a988453009400482291ca20c1e10c8cf48453009435a41fb85f60fbc1e4411d804a002411489e5004a002402f82290bfa07ec08e425786f6272a114c39b0bfa13f4290854e83f709dc0d38dfb0ac6053208ec229004a002427e85fd0736017c05085ad023a1c34345870103f61fa41e783a91fee2b3c5bd8a1683f716b4386868b0e023dac38186790cd2009400484fd159207ec65b8da484530094004805f0b76030c6f2856309ee17f4012800909fa0e6c02f85bb018637942a7850d0b5a1c0c33c82a90fd219d463481d1203507ee52c8a07008222e208ec7011ed6278c4e08cb713450286879839b0bfa13f41a984f91f320dbc01e80610386153c7bd87bb023a149202fc05f004a002405087d30327148c2b285670db63772050c16500be028401286b51ca20d246e288888143319c6cf40899dae105203ac4fd06a63e648b6906080bf00940048517073617f427e8353061e3e62012c011004a01d402f80890a1609cc124835b1a49022603a80a10112064a02fc07500be366a0c9cd9f00eb009403a8193004a08a403ac07500be07ec522422982e2110c03ac02500be01d44f1419387421c82073c50d045101d60b882e6804b028402f80250a1609ec03a80e70326095c21b8a8d038e066c2c48d570b5a04d48a1870284af07bc2c4827b0a16242446585f50b5a071c38187090336190c33c912504ae1574888419380ea3942073cd9f00eb009428580a1074201d40738193060e1624300827b0b5a1c243808671224a14340f08be90bcd0c1e03a80e7004a064c02f81fb8492)) (q (ReplayFast.packedGroup 6 0x17470784751d1244746cd82e304f21434891405d8fa60d4c81b817f0a1a366c60b8674808700442658d9f0ea23b5c2618604803b106c284857d1f16020c00e8483090e06cc2698043093e120c2618072808700742b385e50106017402184d509862d8c00e848308e2135c269841b0a1215f43f185d301862dc45bb80c50bba1c6c36482690951031611e8a7e810714242be8d2e80bb13542618043003a127c24284d7083614242be8bfd2082030c00880b3232e2c3c2098d1f1c4e38bc18f8cde8087142402180c3083615f42e9404389ae007424184d50086104c124823d0011010e26184d7003a120c26a84d3083614242be804300ba3e2c1e18533001216b43808f6b0106177411e8d1f03be3c22041c01106d208f47f484451c7d0176261801d093e121c24184d300ba00247068235054206cc1268073971614d41be8379207501762be8642808700742b3850d0bca130c00e848309a61f0a00ec4d509ae134c261841b0a1215f488c8ca305da03a42e980c304f609dc7a4805d003a0b6c0e1836100c20d9402180090f12391c011808300e6031c3e180c4818f08d403c40c58a660f0c2d687011ed603142a68f550f9e0bba062cf5b1dc23d4c7ab82cf1ac23c24191900c80e7174c13d800901860dea021cca3003a0d942be85090836174c0e184d70986030c7a484d5008601cc085841280e7030c039846707d101ce5b180c3161e2cdc17d8f2503a23c42021cca309aa00741b2846d0ea1007602e8ca3098615f4284841b0ba609dc13d80e909aa134c0088495018a010c12880c702160074187846d06b210ac2b48072803b328c26184d70afa142420d85d301863d24008804309aa09ec128805d018a031c08589f107ce0384269849508da0e0c1ac801d0c5e14346c085b10e12184c2a09132803b071413b827b018606d40048073036614d45b189070b4e00742f59089196a1e3453d82f7094e35946c1812d1b1d031e008857d0a12106c2e9827b04a203ac074846b02be01e2039c0c700e60aa2063c0090bd214cc53f87e31da23c5c6d7829d1ddd010e26b857d0a12106c2e980c309aa0dec2be85090836174c06184d509ae134c0218045847a347a021c221038a066c65184c301d20bb488c84d5002206d42be8495047a3fa4063812302a606140118083008601146d481d31b3901160228d1901e23952022c3331cce34ec0728044824735941a68df2818f05d40118043018e36540bb8d9c818f031c0bb8d191caa37cc078c0e505ed031e69484d105ed03162be85090836174c26980c50442135465180c3054a135c1f4827b038a066c2618f4901d200440da8495047a3fa40b6812303b6031c00e8175030a0d8a063c27b047a05b47f484d51946030c15284d707d209dc17691190afa008c0d98043061e03c409383c7018d048e26b83e9038a066c07484c3002206d424a83af0246054a062c4d50afa142420d85d301d20314091c30f0fa5031613d876a80bb15f4284841b1946174c13b827b018603a4176911909aa135c26984c3002206d424a806d00ee01740e2819b018a06cc00e8175024628741a4841d0012241c0fa816f07d20a941e341f58ba609dc03b827b054e07140d9801d018603a43c582a30eee133c0fa434986920dee11e84128693088403b806d00220d240b783e9047a0d8e06c81531d4a35941a6c3331c2d0d2603b878b08cd054e4d491971dea283480b40c5869a1a64317405d80ee01b465184c309ae15f4284841b0ba6030c7a4827b01d20bb488c84d509a600440da849505b6070c1b28381084608f47f487891c8e017406284670046010c1a483cf075e26a477a883506f6054c60e8362875f37cc71c8e2f19be0ebc70043cf906e465c1e78cde884709dc13d800900ee0a8c6c0438199460d941b0857d0a12106c2e984d705b601dc26180c31e9209dc26a84d307ce0a94151838108da053c13d8423050204946c044238a6609ec8be859f10b510761048570883716ec2dc84c309a614cc7ef41b1824206c220ad131004a465a1a8c5930b1629c2184c75306120d4207dc0990a1617cc2b085cf0aba10b42f481490226018436581ca81bb00444ee40db8442038405f85b701b6105406e80fb1aaa3b040778e2e81b70c647a4831322f6007c06d868e882b16dc73942058b0a2d4457a41f9840a07e21bdc37b082a34241908d0a882b0c8c1928ec286f73afc683832d1d810c2619683251e7106ee67490128183120c88c857d04ee082c0d39049191e1aac104830920c603040dd84f7187204a20e6c5090906073419b41f783ee0dea1fec02f0d45050e70882a102850fe628e8d17065a0c8468a43cf9e4e38ba1e5c531121e01e2020c68b0cde19fc02043c98b5a401c2c28b2086ab009c02342ad89fa0d5415643a18aae11a42a8437b84ee16fc2be820b09061d8c0d39119091e1e9c1049063037613dc61c8fe681cf0e6c2fe850301ce153a1b6c60120b909e62a0827909c501ae03582a686d315345b840f5828a340a078d08501ea0da46a680f119cd0da607a861919990d8e416884c86bf4094216435b9b0a11b21a8cd410642350a18ac31522f638d21a4d0851faa03d460481510efd0cc6209846a862f26a422285131de90c4629a86c6861f120c88c833086170c5c8bd8f4906d5047608e910e829716ac38486130295) (ReplayFast.packedGroup 6 0x2e3a0b6c4830559057e2fc800282b308dc012409b84ee376a00fc09b003e0be41ed413187c645cc25a84a0825b0a5c14f8008825733841e28cc881b70bec06d41278406091a091c58b1c45045e2c5859116f9044624284a280ab03b4010c4d302220084281835300aa3dec71d84f50362047c292839f0e210086281811701e20dbc1b5803d1882136c17a854b00420f4a08bc5bd0a06049c00b411182220d4c2818123022d049e2bf913e824716f413085d30afe005a08bc5bd085a005c2b0913e8223140c6f885bd0ba6098421740f18736000a076c5fd000503ae13b81cf1d6a018c0d180228193465c72c40c78b0a0d1c25540c585420f42052c2870ce9024e2c2835080e70e5c00140698432024a02ec4cb147900ce019845908aa1042019c45d08ae0b1a009c1f1050e162c28c847b218e399438c86790df229e41d382548007000c0198d728007000c28680131b361f4c289851116961af470740038006029430280250ea2017412586b480bb029430280c51c1e11d40098d9b0006394467a87190e3601cc33c8069018e09f413b80c31b3e238407581ef0da242a4087805c818f004c6cd80031ca233d403980690b1e029430280c51c1e0a2c3c3819b1715031600180a50c0a00943a880131b361f4c72885bd09fa024c470820b00d21dec35a8cf500e71c6433480a50c0a000c72887d100e5024e2c7828f0bba1c6433c918301264012052c0031ca2004c6cd858f0fa616f42be8507018a031c3a8872f0bf601a489388e1051e02942ee87190cf2460c8028c990336043c7bd8e0e814b1f4c0098d9b0a1a0bac70785110149031e28380131b36000c72880c7051e23843e980c91c1e03b4803870309461b842b984811bae2d2a076c7d30026366c0018e51018e0a3c470857d0a0e03146c48d730192383c139828105da0bcc3d3819b141a130c5a540c99afe0cdc241883303520bcc20340c7814a000c72880131b36163c3e980c720fe177410c8e0e818f004c3b48d9a818b004c6cd80031ca21f4c35a828b09aa1d4400482eb0a1a19d2021c1e91625004e0198d73000639443e985bd0026010c302857d0a0e2ec42e985f50bde1ad43a8858900120c3c17580690a1a19aa021c0111b3e000c01287510af61f4c2de80130bde174c2858069031a24ec7078eb31ca1004e021801280bb1f4c1d3855507560eb483284311c1e0d1427186e30dce3e84345867f00b9020e2e58d9709e1004e0018605004a1d442cb85d10022367c3e984dd0996002c00980eb049e03b2009cb4b08e6000c728859303de004c336867d0d12156c1d583ad00ba1f44034405d800639443e9841904f609dc35a88e105061f348b18fa9056e063c0c486491af5004e2398635006635cc3e986c30d8a126c24c8013031a0b8c707822300d1010e2e580111b3e00cc6b980031ca21f4c00e80690986135c26a8b4b0c6a1d442c98d570b5a1c2430980830d6a09cc46781fd062603ac20783e905f60af41618f251e763b046aa813902b100ce02e8003004a13643a840038fa616f4021800320fa1d440198069018a366c28086051dae01ca062c7d30b7a010c001907d0ea200cc03480111b3e319c02ec4d30c0900ce3e985bd0086000c83e8751018a366c02e820b0066305c10d40c58086000c3dc85f10b3e1ca46e087b080bb383c02180030a06017442a80c480bb017430287d30b7a010c001907d0ea2160c1ab82e3200e1c0c3708475018e2d2c28c8dd71de21392063c4750a0616f4064819b09d213941a2850d06d610ac1cc83930ac20ec416e40c58fa6000c3dc85bd008641f43a890070e061b843ea8dd716961324001405d8fa6000c3dc830f1c1e017425f8b4a80bb1f4c2de8043000641f43a885011b36401c38186e1220e17fc23d85190cea13941408e15182d000e11b823f0ea235cc02187d30d6a000c0f480c500d21814285823d21d22e2c0e7819b00c601745a58a0d1c1e06143e0405d8a1608fc3a88d7300861f4c26683f70b621c0c38486cf0dc201747078641223a44942748d9b05c614341a28b8903b617b404f405d8a161f4c105805c80071ad411f87511ae6010c3e985bd002208f46cf80c70c0a000c76b8b4b00d2168c266850b039e03a431a83f7082e018c22e8d3b18f604c46508f1c818f08fc3a884d707ee105c0bd81df1dd103165d8823f0ea235cc02187d303d201a418784c31716383c1c28b4a8087010c039c0111b3d010e06280690b96010c00e8604808701cc0218b4b018a01a406180eb08e6136c31a82fb09b21d446a781e104dd01ce063807303ce35ca063c0c500d2030c0218b4b018e1644075c12b11f1031e2e5804316960314034801d0c0a031c6b980030ea21374239827711c207c43e980eb04ae0b8c06683a720bd03ae0218b4b018a01a42e5801d0c0a031c6b9847304ee23840f887d31c1e06b42a186ed0dc21be427183a71245000e3e985850f3a151400181111c1d031e062806904ee23840f887d3119e030c03980431696136426d87510626103c1f485851f7a3c9467c8139022d0316062823f0ea103160398043169616142d68ed70e1218143098083014b134c6b940838fa6029474582f11c1d010e0218073846e1ad2021c04300d209dc47085cb0ba2030c15884c3099618143a884c9099a35cc1f485b10e061c2436786e10c26)))) (q (q (q (ReplayFast.packedGroup 6 0x541f7872d09ae34d200ac10d00060f9c2d48d1f008a005400440458b520112086c1710b0e000c00083e7021a364c5b58e7d15ae16b438187090c2605d45ae835705c613340008b6b08ea1b840ab8b6b16de1f0c13c881482eb1b84269882f09822dbc1a2911716c904360b8810d02ea05ec0bf8b550286131c5ac417f89a613040a18b6082f7146423d8587200e3fb438483bf1b4505d65ab84d309822d9c05b8b5e821b05c400183e7021a13345af80b702ae2d9a086d0070e023dac38486c50e061b8436780030b0e0c6420c83e706ae4364086803902ae05d428883de82eb13345b041718006000426b8b2f1672160c80387030dc22ccc1ab814305c62cd47a284c7068a1a5c59840d796460dba06acfeb0dee178406a8cc707c62ba406b4167a06a2f320add0d90022063440641558002000a060c7fb0182092c2fc857b1786056c11f82a8819b020c3aa40c18ff613642bd85f9178608fc12580cd02b6203c41a8155092a083c2db84cb0b660c54184873307060b8c106835906ca071406082f5001e10ac2b982ad036503064078167109610d41d487ef0fea1f8423980c082cf215c876885c82b700041bf41558b72203c61a40cd8af617e45e1850b018614dc67e823f0496203c4c840c183de163c0664099818202640fb414999fa000a0a2c4d91619050e2888e1303aa19d20a0c28f1cd502662fa8098827b12440ad41178b0a045a09dc5bf0ef504be2cf8142824709d420b411d81c2087a086c58b060501c6205807081a30c6434a40cb850e0e8204fc0cb160e043426a811d02461e7c58782f305da080c2be84d3161a1cb409787ad0986008c3cb8e471602066c04f80d0825f1cb410185bf02420ee405c8e7b1602027c58840d181a22c92091cb0709a62c1c065811d025e120426a8b0d06ce14cc0918b07090204ec0e98d2c8277074c77b8ec90072012c30e869105d20b241658eff20f23c02091cb07090208dc2a186ef0e0a0f245948ac3051a2ca4561812316c504be8498b06823b13540868b0f0782120c10185bf0afa047458085a51d2e3f4c19b82f30f55047611b83c109a6030458683bd0b0e130c2d687090c26027c562897306d207a474581e302f5027e2c385ad0e023dac584809f0ea9043626a8b11161e043400e8bd50986134c586872d061e0d9c33a81d51c39043611b84c309a62c341e487090c26043408e8ac512e62c8428a8e8a823b0474095c2910ce90476586850d0a260d9c8b08463157904365438a7312b607a47df84c3150503ee0f4803281a3283459040cb960e28cc26984d509862c345188a2d016f144c058c675013f07547df409984f60a62041c4730a261c6438d871d0d9e1b243098cbb0ca20c6c2a040778b26144c1458f0680db06fc17e8e8a80d7336c4ee405980b206340f481c100d604f410b406b8cd21a1409d86fc80b3063433086631f421a2450782168063063423a819f201219b433386d31fe213940f18c78804f32ec3668f6b0525000600885f3000233541408adf07ce02dc02c90f1004e00240aa811d029e298c0188401138100c600080590be602dc013800902aa01ac56f803101721cf2018c02700b217cc00080b700122b7c1f38cd5050243c408e814f14c6243c2988cf30ee20f2c6bc809f04ca01b42de84290d9600c407d84ae806307e44b2402780da01ac00880010be602dc66a853121e200c421681490f16443c3d98771232e009c03b8fcf03f2260a03bc05900d643c400085f319aa14c421681490f16443c3d980110edd009e035801121e200042f98cd50a6200c421681490f16443c3d980590ede00c42f98001016e33cc8788cd5085a05243c58531221e1dc4285837300d600443d9919700b201e4132806d0b3611242de835f205e334c36580fb001a39ec0e584bb1942020c18c8b3700ee009c70481d91bf9009e0958027070d01de7168c831b9100c61d8806b00022b7c39e83b10ac20994036806b000217cc66a8adf0b3643c42de810b081600c41ad878b029210bc1ae8359161e04bc483406d802202cc000810915bd01ae265800180da0004887806b02e101b600085f30bd642742b4842d0292443c878878a80d70dd41bc843e804314d484e4017820a02ca000c5f300020d3c6bc801700d600841e68412804317cc0008d7909b60082035c6df045617cc6bc890f21e202c43d940218132034200bc099000217cc6bc84d901a1000602c85f300da00042cb80f50042334a000c05900da10e40088001028a01dc84e85690856005c03580cb02d101de000806d0022016487885290f660942000c01100b201b42f98fcd0bd615a4294842d02ce0002036c077021a01b40a08d030305050668184df0be6119c7e6856900b210b40a0840b02d1059e0b18250821b0434036c06d02c6059c04c831082cf01640b0c01104a104360a2807700b243c42f9810d0f8e178c233816904b2103426f410d828a01640b486c700ee060c2f9830508cd01de02c85f30b7a01dc217842b028215a42f48cd304be417203bc077213a15a4216810d0f4600c2086c0590be601dc2f58145021a11840d7410d80ee1b1c2f9846709ae043203bc4d306fa026429a4059a1e201dc02c816102ce01e202cc799221e016403b90e121e21d143ee8d03072e092408641718132363429a407780ee05c4151416f977e) (ReplayFast.packedGroup 6 0x3f0401b8cd11f5207bc01a888312fa1be4053803b88fe11f4387860c804300042f980d902aa008401d910109d601b40b5870d0d1646742d4803d029e058c09282b71f7500f61ce80808077008427f80d9121e030c8808e81023613ac3c5806106e600ec169803c804317cc00e812b02fe0364285800b01ae01b40aa80790be6008412c8dce82ff01e406c850b0016035c12d412b81b2142c00580d700f216a40c1400b91c6002a06bc5310a16243c00083cb0f1601847f7803a80f343cc06c806d1ff20644487800101ae01e206cc0250002036469a40bd82aa0022036c59700da05fc001406d800604ac26981550b02166c2d687090d421c0c3348701002206d42cf81fd00120004224859d006e135c19b82e300da02f47e04187886a240205ec5ad0e1a1a2c07182891c8101b659a89df16c229044c080bd168624145868bb7030e062c19780a708fa0e2c3588006806f16b438187090cbe184c03680371f8101b649f806d13bd06d600180d9025505fe0008d808257000c00085971b02000c000859f025505560bf81550f6a000c2fa85b920ba394c7f582bf046105fe0aa84d70492000c3da817f0b52104c2d7417f82aa17d42dc905d0586000c0da824902fd054e0cd8152836b17d42364155a1c20554095c0251a6903fe09a82de819b0a2c0f7868b0c2e111c15a40b1802202c40668acc816327040ab850b01fe06d456a816b0e12184c381812b01622b3c5698791000607e453a82770e520f2c56b801b1b56082c56841f981fe06d456a816b0e0619a4809823d0801055e0588acf09960334566896515aa3b5c0ab40cd88ee02c60958ad3016214340668acd0a1e2b441758daa816302c41038ad4816307e456b812b01622b4a103c0cd09aa2b32066c0cd03f22b5a066c12b15a6031c56a80cd09ba2ae20e8c58b0a2611cc36281d30955031e2898473018e074c7df40cd82562b4c2898473019a06d456a81df018d06d611f80ff942e06d456781fd15aa15ec1038acd000617e407f8bc312ca00446c889c081ff07f456a8003040e2b340da8acf03a22ae40958ad3041a2b5c12780fe841b1f2c066420783fa135456a41fd801200945668483025606d40fc82ad1b5507e600180011b5506d62658ad5098606d20e8c4d709ba2b540dac025159904ae00184d3159a07e426c8ad50a0a06d40e8870301ce0e6c6788ad1097a1434232812b15ad07e626981f909b22b520fcc01108f22b3206dc3bd01b503fe41587910e4a2b1c11f8a1709ba2ae47ea84cb01b62b3a07cc0e305ce00bc2618d34812f133404b86db06a607dc2174097812e16a402a85a301f208f48ca841307a2172c07f800281f3130c00a85a902d61c0c386868b05020a8411e8fe9082607e432d80f91c0107e600a81f91c8207f401789c083fb2bb43ca8aea83f3277c76b8b5881f305ac386868b01f2074c15a40f992d225b407c896683ef08f446e9194812f168c3498295012d06be5a08511168505ae2d881af03ee005411685ad035e05aa0fbc5b1200e06bc2a685ad0b0e16142668b78835f000c11e81f70be6243c11b85b107ce06ba0fbc5ad0b0a401c5b2900703ee16c4803823d1cc507de6d285b1200e033c74f823a83b716b42c2900716c907460018d330b6106fe4ad8011150a0ae45838a8718ce26ba0b7c55f0afa0bfa097c5d509b2031207dc18d0f7d03168998da50022275407d80c50bde15ec127883b178623ec5458743050608fc51b40c59b4a00444ea80c512ed03ee1258daa818b07a401783fd0d0a189a019cda50066031415c84db1685031626984d7161900ce6d28033018a135c5fa80d98be60072062cda5006603140ed82b900062cf406c85f31af2009206ccda50022149c59e85ad0e0619a42858397004a31042cf8a8b2026096408c40c59b4a07445a240339b4a07440b780331632135c0e8898b15ca07dc0ed8b85018a295c1448c70818b262c0c681e905420314097913b033617cc0df8b830cc61a24741823d108d03164c5850d07f900ce6d2816f03ee076c0628ed7006603ec28684d701b22b8207dc1f9054244ec26b85f31dae2b8407d8b7e83f33b5c26b8ae114a616240f4861103c642e2019cabb03d20ae40ed80d90a1a07e42d686110e1a0a0434580330dfa28ac6ab813911dd07e62c281f881b307a40fe90b88067167c2f385f300662c52062c971018a135c4c440c59b4a07dc01289710eb216e42cf82030542000c2f9811b121e44ec119823d018a356c06c85cf04e213b410341f783a2076c581820d09ae262c5c28a9f031a07c40fb420d83b62c0c26b89771dae2cf20fec033167507e62618b1682df36940ed81d11606135c6d28b3d02de009452b81ef131606340fbd153099a2d8a0b7c29b0a1a167c39081f713162a7c0c681f12012454c3368b630da646240b741f79dae25da0fac01113a9076e00882e683a3137420441cb8b8e173c1628b1a838712d426f41c19b7206f476c416189ba05820d9c58f08a506c613d841b06d9035e1d1850500c2035a0d6c1611c9e0e520bfc5f30b3a165c1cb833081330264299417b80020ab20bac241101905c6050800282af00444e0410d8a06403a01ec2f5007a3292038c01113a5011600889de802b000c00a804507ba0fcc2c383ef06fe1cb46e1835705c600441738ed700e2038a022c01507ba)) (q (ReplayFast.packedGroup 6 0x15ec2bf8847004226a42228fbf099a3bd201bc02d0c3a18a4070803717de03cc07780e518f6307c5fd8047009201ec624803e809330445f78bdf0266423419f8c6c808f05cc01fc1df18d100de070857f016500b62bf802d0096013401480e101662fba016c02d18da15f42e68319065a0c8c63d8c6f05a220440dc823917de0d541ea80e517f500160018397077615f42bd803709be011c25a837701ae016c6158049077a00fc002808c80b7009c01b857d0af6137c02384b501ae0cac09280fc808f009c07180d1028500de01b838f03a600e60eb8c5e806f016c02380370afa15ec2bf803900d601cc08181c9082a0232039c3790a7212942b185cf027609241548253029a099c2778073029e01f40e98bf680fb074c62881eb181901ce6378bfb182207ac639406b847a08bc09d405b8aba171c2f283790776009c01b857d0ac6173c2bd85cd0ac2137c01c852b0246016c6378c43063e31b40ec8c63073a0d943be81cf1f9d016e02d81d31861016e010802700d60d9402d81d3063e312a035c5cf0b9a073c03581bd03a62f6a035c57b1305011e63f81d318b500de1dd806b068201cc03580370146052402384490b9e171c162855d0ac608cc58d80e100fa308c310865303a6306c0ae8c4680fb31a40ef8c42808f05242bd8417081e04741de809f008e041c1d24047805601f4023861b0c3a3214314815f010a2fea0afc1d30c9a2f6a0a7c1d3189905262bd807f08c20e94207810786ee02d2051c57b0146118408340a3814615742b18233013e072a09dc57b016a104a01bc06b0af604ec20983d5004e00dc18f8c6f028b0754644403780d615ec09d841307aa105c230855d02de00dc64381d518d900de28685cf0b8e0b142be85cd0afe0d641b29027039e00da09dc10300d501ce61b81d5187501ae03984cd00d6009c071813b028731ec0e98c588277034408dcbc103aa2f12068c0270b9e15ec2e6832b064a32346378365039e2f840de82f701c20342071cbbb187a0c9461f406b80e60ce425a806b01c503f65e0832b18d901ae1c78073004e15f42e6811b04720ef4186800500d606e407e412b83a62ef2092c1d31895046e013881101fb074c625832b1779038e03984b501af32c40f08c5880e715f42bd807309bd027e084808d97de01ae0e98bec809315f419a8664807315f42bd83390385009e0a18b0901c6009c2048b10804f009c03580e3002208fc4d04027804e01ac0248011127a046c4d74027824a2c1c0958473051e162c586851301163f9407e81b30e32065c7d18027059a023401c8f9a80d7038c26c809f00d60a3c0f7858b161a022c38d86730332089a035c09f03de012403580e3028a256c09d80d712c62c3414585b505ae1c643348215027222020a2ca81023701ac07182770b7e052204fc11b009225bc04f806b01c615ec001814f140622cc4f7817f0b7a447c50a409f809201ac071857b0276035c586809f12c6057c69740d781c615ec2fb8dfb00aa357204fc5d5013e0a34037c513218e291c0e8871c80931754037812b161a144c06b814500d6038c024813b00de28540a7c23f01c5012606b806f0baa038c04f804903e208fc501414587fa027a06bc011139901be0378125160e00440718d91049626fa037c0e300ee0512035c0e300d62c342e185d120f901ae008806f00d6058c06b89bf01c613f428589dd127a226c28883ed02a205d2035c06b01ae060c4e8406f81ae05ec0a780d71342058c06b89bf092a01bc6cc81e90a1624f2035c50b00d505ee27e89dc80d7049458382b902c6035c00889bf135e24f44e8828702f62c340f482b50d0a13f4370806a81af035c0a741838b9235e20bdc5d10b8641f407140d781c6051428584950572035c4b9816305aa07a401783fd0d0a078c15a40d78a16058c2e8817b12c6063427e8503157e2c342888ea921b207b42a981f10d4a035c539417b8b86038c2e8817b20fa2c320bdc50b02f625ba0bfcffd00821c7a0bdc3fd00b2144427e88f282c7092c071414f8a0e2c1a0a1c4cb01c504ae26c80e2824b1354071411b828a038e00889cd161e038c001811b160e32fc0128ed702d61c24309870312de2c2c285801b01ce2c3208dcb0f01c6046c58584d302862c3208dcb0f00422c42086c51101ad038e58780e3021a254411b8125161e038c086895100220ae45868b07023604ac47b889b11b223240638ce5014a12c4478412b8022273415c8b11016205ac2798a808237049458780e3021a25440b5870d160e004415c81bf02361d2449e89730082258a092c0e3160e2c3c008872d04161d244b7411b8dae2202086c0e3160e2c3c01280e3161e0434001896f01421cb2086c16b0e060044583802f1399038e26980030906130c0bd872c81b3130c29c40d78dc61c6c79040818a1a043203cc3f101b50086010800280db0044033c0e3006b0b9c76b8d348043019c01a85f302aa008400885b920ba35e413f4067800234d4010803502d61c0c0088001007b0b9c01780e2806f038c1738dab1a6a0ff48994035804a000469a84d3000244cc05e85f30b7241740aa8021002209fc01a806704ba0faa01ac155004200442f985b920ba09fc05e84830afa13f4880806d1cde0cdc3ba82ed041215e41d385ad0e0619a42698025017a00440aa80210be6000403681fd05ce) (ReplayFast.packedGroup 6 0x17e43b2824b02c2004426582ab01ea05a403f80d5004e0fe442f877109aa0b8c000802d006e03344068435018903460608800818b1f9c1d480c4819b033421a892501a20fc406d860f088206f443d40d1921a22dc6c88884819b10d444f889500f2229a062c7e10fce1fb43f781ef0b2a1c8a05ec4d70011001600281308177001409440b7800a091202bc00500ad02b600280ac816b001441240a3800a191a04fc0051bc902760028ea2811b001472d408b800a3282041c0051a9501f60028d7480e70014697405f800a05f2019c005223d005608f8aae80130014035801100e600242418021066e0bb4283877507820054104805f0066000c8038ea30e1a07f47e080cd05cd017e00285bb055a332c2b281a90faa12ba00ac06b002201cc0048015004201f404185b10e061c047b5805f005a3f0421a8da50a9203e4045890080bf120c010805e810701ac0048483004201cc02f802700060fbc1fd80110066401c3868fc105ce0334058837f07b20f7203ec06b002201cc004848300420cdc17685070eea0f0403e802d000606c43f4808313c6242452282291531020e010900701061c32042c9e31212098c54c4083805a000c7e0843505ce36940d880cd11b501f600282ad199615940d284b300461f543eb809d20c90056039806b00120054482405f89860ab200ac4c309060084156804a8013001405e800900d6141c03984c30f86076c3808f6b00fa0f9c00180151d46017c7e080851b4901f6008800900fa277451f890311ce0924421407d800a0044039806b0986020c05e81db0e023dac38486130e061b843e180090a0e1504001838303623a8c03e8b65130a33ec54c407d80fa3f04042c1410a91020e00489df120a290447383e480fb00142de80030c0201ac28380110b5209240d6846c80f7277c4f1893f1362067c8c0407389a601ae012804d809a016e00b8a3a809b009c1218249004a38f40aa804d0e0619a48988420809b3edc256404b886a00b2024cce503ba0292023c4d7004d00ce0108da4805b00b40198d80807f0a2c334869e8067093c0194039800a187c6f2403380660dfa016c033005a0dfa01acce50a9100b611e802d1b5600d426980211b4a3f04899828b2206130c59f4033807e011c01c8033004e2cf426984c1168602dc59f403f80220b9c47d8047004a00e40198c6702d61c3401f8027008225dc545850b09b609dc08a8b4310322d02023cb4500721374013403980220b9c07088fb002204640018449005a011c171803916760fec0108da51c623edc47390fd182a155c0f987030e1a1b3c325868b016228dc545815105760adc1408499167a0ccc269813f1686043c37e8c5312ed00e601c8d80808f00e46c0800511f6000c2248b3b07f600846d28fb721fa1c0c3848047005e2a2c4bb81150a1609dc4128b41035e4492023c3fb0006112459d8b3d09a6130c283833716822d0c0a58b3e807300b402388df0996245426a8913025e369426c823f123200e445c404783ea00b4058823f09b2135451b8b3d1bea031201fc02d1b5500e604185b4806f00145e1402d846e00b41258d80805b001401a81551b4a160c016853d00063f04283856f1d4619ec38d8549230605040cd850d22c206ba016c24b1b0200b401ac025167900b62698b42805316940934017844200945668017044200940108b5c802f088400480250b1200442d687010e1a3dac06688a5086a0c1c4f64005800a03c401a8037005a2ecc0148bd107aa2f245e7800500722f1c18d8016807300a401a8bd1005a2ecc081857d067e152c5ee811a806b00dc0168029000a171c2e6854f0afa00e401f8047002e0c641918329006a152c1598c6f17ba0512023cca707aa326c00b857d06320c7c648854b17ba31540ef8c8a807f00142e385cd0a9e00b401b8039005200fc0818ca6807f001400b80050b8e17342a7802d006e00e4014855d0ac20ca401a82b302060f6a01acc9307aa00d201cc55d0ac2301c19d80b5004e0acc1948c00806f001426d802d005200142e385cd0a9e15ec614803717662f4420983b5081d00de01385c70af60b04209840f08da04046038323180500b601480050b8e17342a7857b09b6009c0168c2900720b0420985c70af600da01cc02d000a136c01485c70af62f442098037881e042c2364035991a32441918bc6805b173400284db099202ec05a90790b8e153c159836a80530f9c01f401789b6009a002c003002e00a4085800515d100a60028035004e005c00185c70c61005e0168005006e00d401384cd005a005c29f81d3008e15f42bd857f2262465c1028ef4802f005c0028039006a00b40e98c551836012c014804917da0384084804d18b2189422d838c8097012c31286b117e6316a024c029008f15fc0598bec802f001401c8035005a005c02581d30c4a0e2462a40178afe00a4015801717d500fe5748002807304ac0164035805a00d4095403783a6315201ac037000a00d462a4037805a0ca41918035189631341598038806b074c016c00518ee2f04621802d06520c8c6368c6f056604da016c02d000a15fc05985c7021204142378002805b001463b8bc11886009c01b802d0c421aec2bd803f006a241c21b802700060ffc2058c7a806b2f04621823d04920094004857d0afe158461b8c2720be00d201fcbef006e))) (q (q (ReplayFast.packedGroup 6 0x25ec008800f00ce01545ac81e91d1603dc709850d16aa1af45ab40198006001c11b806b1476001c00a80111cfa44c46ab40158022001c4ec80210022130c269801509060ab417340158022005426989df003a172c261850913ba071c0cd8a0d13b50056008801913ba02f40b587090c261c0c3708015127e134c4ef85111d16067400884c3046e271a00cc02100220b9c00182eb09a6019406c4015804201e2007c00716ba02c44ec88ff09e62a3a006c0330005001e0078007001a0094101827715e600d428580190346073c03180611b861f541f08113025a005200cc50b1a6d00360128007001e09dc01a816b0e061b84367850b223a0b8c01081c7000602d4285807304062bcc2df819b034613a475d83450f862e241b88391073a018c14f8019155e02b407583b303ed001e0038045004a05ac38186e1001e1b3c88e82e30e12184c285802100062a6400d87c90e622a52003c02502d61c0c007800d1b6a1b3c01180270312063c172803d0b7a106433c86690042000c00f80b1000e404c053808714f22422003c00308921c0c3349013000e1a0405484f3047a2122022c00d004a05ac3818035041e19a40229013047a405a022c035152500f6012816b0e06003c01680350e12184c2858435120600846d28c7d003624042648904806b009411e800f02b2008c24a8035022a01d4006820f004200940b587030cd202c42a490130092111201ac00f007a00840ac811500460034107802502d61c0c33c85a9008a066c0258353005a02c401a8084809716a40078025004600f4006820f022a0e0c0b587090c261c0c334849509be2ab428685411352404c54a4045838a0d7465e8fc8807b003c28580e9007a000c67882af1b1900f60ac800d041e003c08a85bb004616a4001839b0bfa027c278841308cd008e011823d0049008e01184db00060e5c0078091004a05ac3818669001a08542ab9013001e142c24a800300161b3c24c82e306e62e24030803d004236941a98045153100f600780030a1600940b587030d9e19a400682150aae1264171837300c22e24809849500161c24309803d022a01140169133086a006c48140458a1641cc136834b025900f6012816b0e12184c381800f0a1615241a98a9300362a52011c00f0a16125426d800300160244010800d041e00940b587011ed61c24309870313521114063801b0b063bd480b85bb004602ec00f83a7080236d41088185022a1adc3ea848d0a91008e1cb80de801b0084008802502d61c0c00689dd001e1c24309850b0046277c00d89e28047004400689dd004a05ac38180e700050036007800d02e20094006800f0022056401181950a1600f40d382771a7237b436a806100321494057403d801a00940ca800d001e16ec01e80c3013e000a01ec00d01da05640088025001a13240b587010d723dac26d8027007a27fc4f484731a9e0204001403d805a011401e89b903f626ca022c9c703f62b1a01ecfc30bae340421d402382d61c047b5800f00a2014c57990e71f2643cc3b6875f0ec23dec27883d6801b0044006805100a61cdc7bd804a801b00444ef8025001e0614011800d0f820b9a011c16b007a1c24309850b0046018c173835320be0dbc2b983832216159201ec8cf05cd003e0ac800e805f079c142400f800600bc008827f004a05ac3808f6b0e061b3c24a803d009e063401080570b7a027c0368353008a0b8c24c8471001d01b6017801104fe00940b587030e023dac027803d031a008402b85bd013e01b44ae898509e602c2036c87f112621f4446888f0a22029202bc679005a257c21a81f110fe224c0c990a8809f00bc008827f004a05ac38186cf092a01b488e849913ba11c42dd8057011a013c0338353001f20cc15681ab0b46003c0c084cd011501b601e802f002209fc012816b0e061b8424a82e3092e013c4ee82e70b7a000404f807a809f019c022c14703c900f6017801104fe00940b587011ed61c0c33c86690d9e436424d849d08e2155c171821313ba13f40f28057005a10d444b8899019622b2017c003004200bc24a806c805f00f4012816b0e061b843678203204e020c1a2847100aa41c424d804f005e224c4468c9f111d00be012816b0e0600bc02280dd034201e600889e2809f01e4012816b0e061b3c02787fb02b6210a027c02502d61c0c058870d0d161b840a882bb009e01fc4c0802f008901fe0f48c9f12fd013e012816b0e1a1a2c1fa403d807a0044027403d804a05ac3818d6700aa00f203cc4950022000c03c804f00aa019a027c02504061254027807f1dae277c03380c7012e276a03fc025009e080c24a8981018e019c04b897c80f3009424a80cf00cd013e0108164803f142c019400982d60022002c5b700fe093c062801f000a137401384d9099608fc066804f132a254c4c380791009007e12780d1000b137437b85970b7217e44728005003e0802068c0d5019a03141cb8027049e08fc26a84cb009e034439f874d0eba01e43ab40d1818a0044068880c809f035c027873e81ab0354066c4dd0199035e0b380d701b6344c0de8cc081b7036c0de8cc5063a330a06dcd15063a346206bc0d706560c7c0e040d79b660c9476981bd1b6103561938343004d0336265841e818b16dc062407f847e093c03f40c581d21cfa03fc24b0b2e17e43b280f519a6) (ReplayFast.packedGroup 6 0x7400884dd099600345b0847301f626042fc8139026a00dc19e8a94800f0064000800b003a004400484d509b2137420684cb001a02c42fc800f16aa01644be803f006e3ea4003813901fd003e00785b50a2601dc38c871b1b0e19a43648fa9014e194405584730075003600c80b11346277c4ed89d9001e16d42398ff48013000426e800109b20064008800b0162007400489a3101a0a2c05f8151222a1a1c34186731ed602541124009803a004400f80090032000405884d5001a20fa004c0010032007400880b300160ef40588df5002602a400484cb0b6e003c18a8e2e803f0064058801f13bd003602c80c08017006c00c8001000610d40068005167217e40588b2f004228d40058b350022274c02c8975006e132c544817f1661002e00c80010006001459c8435001602c401c840d107237d40384021803200040028b390bf202c4008824113a620e40548d1b151200dc4ba805909b22cd2006c0010032100c2cc85f9001a297200fc8451bea290200ec23f0001006e26a80008033092c00040178996000200ac4d90001004e1f88026801f0bec013400d876200b2005c5bd0059002602e801a800f3e7400b4001800600a400085bd003a007c009800f0012001c058800b001a082c00b8287002a01bc01940158052002c0068001003a000c105801700d2006c2de801f01620a1c00c80111996066c0dd823d0049002e00180290b7a007400f80090162142c00580070026003c00085110046005c03980150042006c2c7828b0111008613b8203005e00ac05c826b1f1e0084140819b03fd00be1db807c8057048402240158002000c01485bd003a007c00480b10a16001c009800f0066162c044828b0502008c00b82770d361c7433684750a22006400a801b014e080c04d8ae7021a1b840cd86c90dda08746878651031e06244b082c91f35008e0008013001e144400180290b7a007400f8019000e02c4143801500821b9c38f8f2f0bba0d142c690270041004e00180290b7a007400f80190002015405080b1001a132400b80130065007600c8011000600a40048007007a00744678023001e140c1cd80b704fe136c0478249001a009402340238046003400e803d0012001c00c80010052005400b8069003608dc02c80b08047007401e8009000e00640188016803b00640048007003a00f40148055001e08dc0588059002900760148055001e00640048007007a06340008003003a13f400d809d008602c200ec00d0012001c00c8eb300350066008801c8013134c00784c300110006001802900020062004c0030052000428384950a7a00cc00480e109ae008c0b6800d0a6611ec01780350616045c25486d90d921b84377843d0a863b6c6ac802b184606dc0bc8622806b11ec0009027019e0d1404984c5222d00be019847b004e00a4001802f204e10141a28c4506420c8c6b040238a1a0bac011400989ae14f400180290002125400880b3004a002424f82ad004614cc6fb8e031c3205dc199803506c2409c2098d1f1c7d00260138507066e008c2998e2b19c6002418f90411c65011e0c68eb10e75011628580ea800f001c5ad403d800e260a01ac007019100ce0038b62805f001c1344029800e3602012c007232d008e00387e28043001c59b401d800e278200dc007148500660038b70802f001c54b4015800e241a007c00716d900360038b688013141c1768110800f001c05e8237000e135c013800d07f6005401080b1002e32e40048a9911960a3456c4009802a006c00384d700121c0c33480b1002e08542a9800f004e00341fd87011ed600745ea8011004602cc26980bd098600842d481cd01321f0c6d285dd1c7e0a040148412802f003400d800709a602f42618023002a008400885a9088a0c5c0548675014a232c14081cd0406054c573400f8162006c003801d004216a42698603001a135c00487011ed61c0c3708bd5017a130c011801500220c3c3e1800f088a405c0548ef5014a026c465400f8036001c2698021098600745ea830f0f8614cc26b8027001a0fec2e585c10022008c05980bd0a1216a471f841300be0f342d280d30cba03aa006c01b000e135c00487011ed61c0c370801d17aa170405e84c30a12008c00a8021001a0dfc18788491082210c05880130136208a003c023000e20fc01285830032001c00880b10046006c00a80212262005c47f8a3b02a205ac87f8fbd0e061c34007828103e6192c334868b18a6085c15d810f066604fa012c021000e2d72011c023047a02f2011c023000e08f402640238492001c26b823d00b5006e001801b09a600840128b6f00662a64011816b0e1a1a2c11b802f02ad00ce0108025130a006c2698b6f0a0e02740ab80bd02d61c2438686130d163a2c0f18e40804b006c05e8025046e02c2012c01b09a6009400d84c300421f0c1468674804b16ec00d83c109a600cc011833705c213ec2418775004a028c2618035004e3edc38086b90e12184c01082ad005a00f40c385131f723a2c4ba403d96c23ee459a40338036134c0198046806b135c00d4033803613ec2418775078216ec1f7802302d61c2430984c3066e0b8401280a312ea2cc407b8b34804b006c261816b0e12184c00a90bf027a066c6728a9112ba03dc54a4023817a006e003801900b605ac3848613000e0064566802116ba)) (q (ReplayFast.packedGroup 3 0x175401b800f0032009467a40038036004a000c0030002001a012c1ef0e321c6c38f86690ce61a2c10a912d20d1001e003890880130094001400580122402000c0050001006600c87e8804b17e40004023803202c2010c0091209007e12780008027002447f400f801222d2006c0090fc9002e44e80098006001e000801d0016001c26e8001000a00444f18a45049e00641de80b110923f5c31e40078032000400580b10bf2007400884d509b21374265800d000e290451e8a3b02fe016450280371295001e00c800100160074008800909aa136426e840d099600342fc80b105b20064000800709b213545ac80b10016) (ReplayFast.packedGroup 1 0x110002005c00240018002005401040018002007c00640018002002400e800b0006147c01183fd000e0c044a540078046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29626 : (runProg 6 (evenMask 217) (s29626,get4 s29626 0) p29626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u87 := (R u23 Z1129 23)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1271 121),Z5416,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,Z6202,Z2273,Z2273⟩,⟨(R u126 Z3306 126),(R Z7103 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z4925 u78 78),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1553,(R (R Z5522 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R (R Z6524 u88 88) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7300,Z3613,Z3613⟩⟩,⟨⟨Z579,(R (R (R Z5016 u42 42) u78 78) u106 106),Z579,Z579⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5663 u42 42) u106 106),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u126 Z2809 126),(R (R Z6780 u68 68) u83 83),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3858,(R Z7622 u83 83),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5274 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u111 111),Z5820,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3018,Z6928,Z3018,Z3018⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R u46 Z2302 46),(R Z6308 u88 88),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3355,Z7141,Z3355,Z3355⟩⟩,⟨⟨Z436,(R Z4944 u78 78),Z436,Z436⟩,⟨Z1592,Z5567,Z1592,Z1592⟩,⟨(R u116 Z2598 116),(R Z6644 u111 111),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R Z7402 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z644,(R Z5040 u78 78),Z644,Z644⟩,⟨Z1823,Z5701,Z1823,Z1823⟩,⟨Z2852,(R (R Z6810 u68 68) u83 83),Z2852,Z2852⟩,⟨(R Z3974 u78 78),(R Z7712 u88 88),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩,⟨⟨Z1041,Z5315,Z1041,Z1041⟩,⟨Z2074,Z5864,Z2074,Z2074⟩,⟨(R u121 Z3058 121),Z6973,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4478⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4863 u42 42) u106 106),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1430 92),(R (R Z5470 u42 42) u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2413,(R Z6404 u83 83),Z2413,Z2413⟩,⟨Z3437,Z7181,Z3437,Z3437⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4963 u78 78),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u92 Z1638 92),Z5595,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u116 Z2695 116),(R Z6723 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3753,Z7470,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z733 71),Z5200,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1861 116),(R (R Z5764 u42 42) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6849 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4094 u78 78),Z7790,(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5342 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2196,(R (R Z5986 u68 68) u88 88),Z2196,Z2196⟩,⟨(R u126 Z3195 126),(R Z7040 u83 83),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4576 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4886,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1481,Z5498,Z1481,Z1481⟩,⟨Z2498,(R Z6448 u83 83),Z2498,Z2498⟩,⟨Z3530,(R Z7240 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z546,(R Z4984 u78 78),Z546,Z546⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨Z2719,(R (R Z6745 u68 68) u111 111),Z2719,Z2719⟩,⟨Z3803,(R Z7563 u82 82),Z3803,Z3803⟩⟩,⟨⟨Z794,Z5234,Z794,Z794⟩,⟨(R u102 Z1957 102),(R (R Z5780 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2952 121),(R Z6880 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4264⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R (R Z5380 u42 42) u106 106),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2239,Z6074,Z2239,Z2239⟩,⟨Z3246,Z7075,Z3246,Z3246⟩,(R Z4736 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4783,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1279 121),Z5424,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,Z6234,Z2285,Z2285⟩,⟨Z3321,Z7111,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),(R Z4930 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u23 Z1558 23),(R (R Z5542 u42 42) u106 106),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u121 Z2544 121),Z6574,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3617,Z7336,Z3617,Z3617⟩⟩,⟨⟨(R u92 Z588 92),(R (R (R Z5020 u42 42) u78 78) u106 106),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1796,(R (R Z5667 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u126 Z2816 126),(R Z6788 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,(R Z7629 u83 83),Z3862,Z3862⟩⟩,⟨⟨Z873,Z5286,Z873,Z873⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),Z5829,(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z3022 57),Z6939,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4402⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1364 u28 28),(R (R Z5444 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z6326,Z2339,Z2339⟩,⟨Z3373,(R Z7149 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z4949 u78 78),Z452,Z452⟩,⟨(R Z1601 u87 87),Z5577,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2634 u52 52),(R Z6678 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,(R Z7416 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R Z650 u78 78),(R Z5047 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1831,Z5707,Z1831,Z1831⟩,⟨Z2859,(R (R Z6814 u68 68) u83 83),Z2859,Z2859⟩,⟨Z4014,(R Z7719 u88 88),Z4014,Z4014⟩⟩,⟨⟨Z1067,Z5324,Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z5869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6988 u88 88),Z3071,Z3071⟩,Z4494⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4867 u42 42) u106 106),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5474,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2454,(R Z6416 u83 83),Z2454,Z2454⟩,⟨Z3446,Z7195,Z3446,Z3446⟩⟩,⟨⟨Z522,(R Z4967 u78 78),Z522,Z522⟩,⟨(R u1 Z1663 1),(R (R Z5609 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6731 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3763,(R (R Z7500 u82 82) u83 83),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z745 71),Z5209,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R Z5768 u42 42) u106 106),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u116 Z2910 116),(R Z6855 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4110 u78 78),(R Z7800 u111 111),(R Z4110 u78 78),(R Z4110 u78 78)⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z5349,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2210,(R Z6002 u68 68),Z2210,Z2210⟩,⟨(R u126 Z3201 126),Z7048,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4894,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1495,Z5504,Z1495,Z1495⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6498 u88 88),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3564,Z7261,Z3564,Z3564⟩⟩,⟨⟨Z551,(R Z4989 u78 78),Z551,Z551⟩,⟨(R Z1735 u38 38),Z5637,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6751 u68 68) u83 83),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R (R Z7584 u83 83) u88 88),Z3823,Z3823⟩⟩,⟨⟨(R Z805 u78 78),Z5244,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u102 Z1969 102),(R (R Z5784 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2956 121),Z6897,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4286⟩,⟨⟨Z1197,Z5389,Z1197,Z1197⟩,⟨Z2247,Z6098,Z2247,Z2247⟩,⟨(R Z3260 u111 111),(R (R Z7082 u82 82) u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4743 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1296,Z5428,Z1296,Z1296⟩,⟨(R Z2290 u106 106),(R Z6250 u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,(R Z7121 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R Z4935 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u23 Z1568 23),(R (R Z5546 u42 42) u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 Z2551 121),Z6610,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7370,Z3633,Z3633⟩⟩,⟨⟨Z605,(R Z5029 u78 78),Z605,Z605⟩,⟨Z1814,(R (R Z5671 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2827,(R (R (R Z6795 u68 68) u82 82) u88 88),Z2827,Z2827⟩,⟨Z3868,Z7669,Z3868,Z3868⟩⟩,⟨⟨(R Z885 u20 20),Z5299,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z2058 102),Z5836,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3032 57),(R (R Z6946 u82 82) u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4432 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4836,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1377 92),Z5452,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2347 u111 111),(R (R Z6350 u82 82) u83 83),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3417,(R Z7155 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4953 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1606,Z5583,Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z6698,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3696,(R Z7437 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u46 Z656 46),(R Z5052 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1843 u52 52),(R (R Z5756 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2868,(R (R Z6830 u68 68) u88 88),Z2868,Z2868⟩,⟨Z4042,Z7769,Z4042,Z4042⟩⟩,⟨⟨Z1074,(R (R Z5330 u42 42) u106 106),Z1074,Z1074⟩,⟨(R u121 Z2121 121),(R Z5954 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7009,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4872,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1443 92),Z5481,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2461,(R Z6426 u83 83),Z2461,Z2461⟩,⟨Z3471,(R (R Z7204 u82 82) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z531,(R Z4975 u78 78),Z531,Z531⟩,⟨(R u65 Z1689 65),(R (R Z5613 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2704 116),(R (R Z6735 u68 68) u83 83),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3778,(R Z7538 u82 82),Z3778,Z3778⟩⟩,⟨⟨Z770,Z5218,Z770,Z770⟩,⟨(R u102 Z1903 102),(R (R Z5772 u42 42) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2939 57),(R (R Z6860 u68 68) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4214 u42 42) u106 106),(R Z7827 u111 111),(R (R Z4214 u42 42) u106 106),(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),Z5362,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2219,(R Z6014 u68 68),Z2219,Z2219⟩,⟨(R u126 Z3208 126),Z7060,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4618⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4900,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨Z2507,(R Z6508 u88 88),Z2507,Z2507⟩,⟨Z3572,Z7273,Z3572,Z3572⟩⟩,⟨⟨Z559,(R Z4997 u78 78),Z559,Z559⟩,⟨(R u102 Z1751 102),Z5645,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2766,(R Z6757 u68 68),Z2766,Z2766⟩,⟨Z3829,(R Z7605 u83 83),Z3829,Z3829⟩⟩,⟨⟨Z809,Z5250,Z809,Z809⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5788 u42 42) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2960 121),Z6905,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u57 Z1242 57),Z5395,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,(R Z6128 u88 88),Z2251,Z2251⟩,⟨(R u126 Z3292 126),(R Z7090 u82 82),(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R Z4747 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1315 92),Z5434,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2295,Z6266,Z2295,Z2295⟩,⟨Z3341,(R Z7127 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z4939 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,(R (R Z5550 u42 42) u106 106),Z1583,Z1583⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6630,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7392 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5033 u78 78),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨Z2836,(R (R Z6802 u68 68) u82 82),Z2836,Z2836⟩,⟨Z3882,(R Z7705 u88 88),Z3882,Z3882⟩⟩,⟨⟨(R u23 Z935 23),Z5309,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u102 Z2068 102),Z5858,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3047 121),(R Z6964 u83 83),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4460⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4859 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1426 92),(R (R Z5466 u42 42) u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z6360 u82 82) u88 88),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3427,Z7163,Z3427,Z3427⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4958 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5588 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2651,(R Z6715 u68 68),Z2651,Z2651⟩,⟨Z3716,Z7460,Z3716,Z3716⟩⟩,⟨⟨(R u46 Z665 46),(R Z5056 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u116 Z1850 116),(R (R Z5760 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2876 u87 87),(R (R Z6834 u68 68) u88 88),(R Z2876 u87 87),(R Z2876 u87 87)⟩,⟨(R Z4066 u78 78),Z7777,(R Z4066 u78 78),(R Z4066 u78 78)⟩⟩,⟨⟨Z1079,Z5335,Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5972 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7018,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4879,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5487,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z6434 u83 83),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3491,(R Z7220 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z541,(R Z4979 u78 78),Z541,Z541⟩,⟨(R u65 Z1698 65),Z5617,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6740 u68 68),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3786,(R Z7548 u82 82),Z3786,Z3786⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z5222,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u102 Z1951 102),(R (R Z5776 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2947 57),(R Z6868 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4224,(R Z7843 u111 111),Z4224,Z4224⟩⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5376 u42 42) u106 106),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2230,(R Z6048 u82 82),Z2230,Z2230⟩,⟨Z3231,(R Z7065 u111 111),Z3231,Z3231⟩,Z4698⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u87 87),(R Z4921 u78 78),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 Z1539 126),Z5515,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2516 57),(R Z6516 u88 88),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,Z7289,Z3591,Z3591⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5012 u42 42) u78 78) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1767,Z5649,Z1767,Z1767⟩,⟨(R u126 Z2800 126),(R (R Z6761 u68 68) u111 111),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3835,(R Z7613 u83 83),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5270 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2013 71),Z5810,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6916,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4340⟩,⟨⟨(R u57 Z1250 57),Z5401,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,(R Z6184 u83 83),Z2261,Z2261⟩,⟨(R u126 Z3302 126),(R (R Z7096 u83 83) u88 88),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6206,Z2274,Z2274⟩,⟨Z3315,(R Z7106 u83 83),Z3315,Z3315⟩⟩,⟨⟨Z387,(R (R (R Z4927 u42 42) u78 78) u106 106),Z387,Z387⟩,⟨Z1554,Z5527,Z1554,Z1554⟩,⟨(R u121 Z2538 121),(R Z6530 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,Z7303,Z3614,Z3614⟩⟩,⟨⟨(R u92 Z582 92),(R (R (R Z5017 u42 42) u78 78) u106 106),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5664 u42 42) u106 106),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6782 u68 68) u88 88),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3859,(R Z7623 u83 83),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5275 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4816 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨(R u46 Z2304 46),Z6316,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3357,Z7145,Z3357,Z3357⟩⟩,⟨⟨Z440,(R Z4945 u78 78),Z440,Z440⟩,⟨Z1595,Z5568,Z1595,Z1595⟩,⟨(R Z2611 u82 82),Z6654,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3658,(R Z7406 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R Z646 u78 78),(R Z5041 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1825,Z5702,Z1825,Z1825⟩,⟨Z2853,(R (R Z6811 u68 68) u83 83),Z2853,Z2853⟩,⟨Z4002,(R Z7713 u88 88),Z4002,Z4002⟩⟩,⟨⟨Z1054,(R (R Z5317 u42 42) u106 106),Z1054,Z1054⟩,⟨Z2076,Z5865,Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5471 u42 42) u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z6406 u83 83) u88 88),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3441,(R Z7188 u82 82),Z3441,Z3441⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4964 u78 78),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u92 Z1644 92),Z5596,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6724 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3756,Z7479,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z736 71),Z5203,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1866 u68 68),(R (R Z5765 u42 42) u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6851 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4098 u78 78),(R Z7791 u111 111),(R Z4098 u78 78),(R Z4098 u78 78)⟩⟩,⟨⟨Z1110,Z5344,Z1110,Z1110⟩,⟨Z2198,(R (R Z5988 u68 68) u88 88),Z2198,Z2198⟩,⟨(R u126 Z3197 126),(R Z7042 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4578 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4888,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1484,Z5500,Z1484,Z1484⟩,⟨Z2499,(R Z6450 u88 88),Z2499,Z2499⟩,⟨Z3531,(R Z7241 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z547,(R Z4986 u78 78),Z547,Z547⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6747 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R (R Z7579 u83 83) u88 88),Z3805,Z3805⟩⟩,⟨⟨Z802,Z5235,Z802,Z802⟩,⟨(R u102 Z1962 102),(R (R Z5781 u42 42) u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2953 121),(R Z6888 u83 83),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4266⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5381 u42 42) u106 106),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R Z2240 u111 111),Z6078,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3255,Z7077,Z3255,Z3255⟩,(R Z4738 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1280 121),Z5425,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2286,(R Z6238 u82 82),Z2286,Z2286⟩,⟨Z3323,Z7113,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4932 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,(R (R Z5543 u42 42) u106 106),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z6582,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7346 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u92 Z591 92),(R Z5022 u78 78),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1799,(R (R Z5668 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6789 u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3863,(R Z7636 u88 88),Z3863,Z3863⟩⟩,⟨⟨Z881,Z5290,Z881,Z881⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),Z5831,(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z3029 57),Z6942,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4410⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4828 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1365 u28 28),Z5446,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6330,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3375,Z7151,Z3375,Z3375⟩⟩,⟨⟨Z457,(R Z4950 u78 78),Z457,Z457⟩,⟨(R Z1603 u87 87),Z5579,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2635 u52 52),(R Z6680 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7418 u83 83),Z3670,Z3670⟩⟩,⟨⟨Z651,(R Z5048 u78 78),Z651,Z651⟩,⟨Z1833,(R (R Z5753 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2862,(R (R (R Z6815 u68 68) u83 83) u111 111),Z2862,Z2862⟩,⟨Z4022,(R Z7723 u88 88),Z4022,Z4022⟩⟩,⟨⟨(R Z1070 u87 87),Z5326,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2097 57),Z5870,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6989 u88 88) u111 111),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4498⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4868,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5476,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2455 46),(R Z6418 u83 83),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3452,Z7197,Z3452,Z3452⟩⟩,⟨⟨Z523,(R (R (R Z4969 u42 42) u78 78) u106 106),Z523,Z523⟩,⟨(R u1 Z1666 1),(R (R Z5610 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6732 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3764,(R (R Z7515 u82 82) u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5212 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1899 102),(R (R Z5769 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2916 116),(R Z6856 u68 68),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4114 u78 78),Z7808,(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩,⟨⟨(R Z1126 u88 88),Z5351,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2212,(R Z6004 u68 68),Z2212,Z2212⟩,⟨(R u126 Z3203 126),Z7049,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4602⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4897,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6500 u88 88),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩,⟨⟨Z553,(R Z4990 u78 78),Z553,Z553⟩,⟨(R u102 Z1739 102),Z5639,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2757,(R Z6752 u68 68),Z2757,Z2757⟩,⟨Z3826,(R Z7598 u83 83),Z3826,Z3826⟩⟩,⟨⟨(R Z806 u78 78),Z5245,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5785 u42 42) u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2957 121),(R Z6898 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4306⟩,⟨⟨(R (R Z1208 u8 8) u20 20),Z5390,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2248,(R Z6114 u82 82),Z2248,Z2248⟩,⟨(R Z3261 u111 111),(R Z7083 u82 82),(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R Z4744 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4803 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5429,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2292 u106 106),(R Z6252 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3335,(R Z7122 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R Z4936 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u23 Z1571 23),(R (R Z5547 u42 42) u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2556,Z6614,Z2556,Z2556⟩,⟨Z3635,Z7377,Z3635,Z3635⟩⟩,⟨⟨Z609,(R Z5030 u78 78),Z609,Z609⟩,⟨Z1815,Z5673,Z1815,Z1815⟩,⟨Z2830,(R (R Z6798 u68 68) u82 82),Z2830,Z2830⟩,⟨Z3875,(R Z7698 u88 88),Z3875,Z3875⟩⟩,⟨⟨(R Z887 u20 20),Z5302,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z2059 102),Z5837,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3033 57),(R Z6952 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1393 u83 83),Z5453,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6352 u82 82) u83 83),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,Z7157,Z3422,Z3422⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4954 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1614,Z5584,Z1614,Z1614⟩,⟨(R u116 Z2644 116),(R Z6708 u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3701,(R Z7439 u88 88),Z3701,Z3701⟩⟩,⟨⟨Z657,(R Z5053 u78 78),Z657,Z657⟩,⟨(R Z1844 u52 52),(R (R Z5757 u42 42) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2873 u87 87),(R (R Z6831 u68 68) u88 88),(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨(R Z4054 u78 78),Z7771,(R Z4054 u78 78),(R Z4054 u78 78)⟩⟩,⟨⟨(R Z1075 u87 87),Z5331,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2123 121),(R Z5962 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7012,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨Z2463,(R Z6428 u83 83),Z2463,Z2463⟩,⟨Z3472,(R Z7208 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z535,(R Z4976 u78 78),Z535,Z535⟩,⟨(R u65 Z1692 65),(R (R Z5614 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6736 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3780,(R Z7539 u82 82),Z3780,Z3780⟩⟩,⟨⟨Z771,Z5219,Z771,Z771⟩,⟨(R u102 Z1905 102),(R (R Z5773 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2941 57),(R Z6864 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4216 u42 42) u106 106),Z7829,(R (R Z4216 u42 42) u106 106),(R (R Z4216 u42 42) u106 106)⟩⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5373 u42 42) u106 106),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2223,(R Z6016 u68 68),Z2223,Z2223⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7061,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4901,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1530 126),Z5509,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z6510 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z7274,Z3575,Z3575⟩⟩,⟨⟨Z561,(R Z4998 u78 78),Z561,Z561⟩,⟨(R u102 Z1757 102),Z5646,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2767,(R Z6758 u68 68),Z2767,Z2767⟩,⟨Z3830,(R Z7608 u83 83),Z3830,Z3830⟩⟩,⟨⟨(R Z810 u78 78),Z5257,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5792,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2961 121),(R Z6906 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u57 Z1244 57),Z5396,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2252,Z6136,Z2252,Z2252⟩,⟨(R u126 Z3293 126),(R Z7091 u82 82),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4748 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1317 92),Z5435,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u46 Z2297 46),(R Z6298 u83 83),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3351,Z7137,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R Z4940 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1586,Z5552,Z1586,Z1586⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R (R Z7398 u82 82) u83 83),Z3649,Z3649⟩⟩,⟨⟨Z637,(R Z5034 u78 78),Z637,Z637⟩,⟨Z1819,Z5686,Z1819,Z1819⟩,⟨(R u23 Z2838 23),(R (R Z6806 u68 68) u83 83),(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨Z3883,(R Z7707 u88 88),Z3883,Z3883⟩⟩,⟨⟨Z1023,Z5312,Z1023,Z1023⟩,⟨(R u102 Z2070 102),Z5860,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3055 121),(R Z6965 u83 83),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4860 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1427 92),(R (R Z5467 u42 42) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2402,(R Z6366 u82 82),Z2402,Z2402⟩,⟨Z3430,(R Z7164 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z493,(R Z4959 u78 78),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z6716 u68 68),Z2656,Z2656⟩,⟨Z3729,Z7461,Z3729,Z3729⟩⟩,⟨⟨(R u46 Z667 46),Z5193,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u116 Z1852 116),(R (R Z5761 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2877 u87 87),(R (R Z6835 u68 68) u88 88),(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨(R Z4074 u78 78),Z7778,(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩,⟨⟨Z1082,Z5337,Z1082,Z1082⟩,⟨(R Z2131 u106 106),(R (R Z5974 u68 68) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7019 u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4881,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5489,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2472,(R (R Z6438 u83 83) u111 111),Z2472,Z2472⟩,⟨Z3493,(R Z7222 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z543,(R (R (R Z4981 u42 42) u78 78) u106 106),Z543,Z543⟩,⟨(R u65 Z1700 65),Z5622,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6741 u68 68),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3787,(R Z7551 u82 82),Z3787,Z3787⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5223,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u102 Z1953 102),(R (R Z5777 u42 42) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6874 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4234,Z7845,Z4234,Z4234⟩⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5377 u42 42) u106 106),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2236 u111 111),(R Z6050 u83 83),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7069 u83 83),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4702⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4922 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),Z5516,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R Z6518 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7293 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z5013 u42 42) u78 78) u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1773,Z5650,Z1773,Z1773⟩,⟨(R u126 Z2803 126),(R Z6764 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3837,(R Z7614 u83 83),Z3837,Z3837⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5271 u42 42) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2016 71),Z5814,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6919 u83 83),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4342⟩,⟨⟨(R u57 Z1251 57),Z5402,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2262,(R Z6190 u88 88),Z2262,Z2262⟩,⟨(R u126 Z3303 126),(R Z7099 u83 83),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4774 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4781,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1276 121),(R (R Z5421 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2275,Z6210,Z2275,Z2275⟩,⟨Z3317,(R Z7107 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4928 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u23 Z1555 23),Z5530,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u121 Z2541 121),(R Z6532 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7313 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u92 Z584 92),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5665 u42 42) u106 106),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u126 Z2813 126),(R Z6785 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3860,(R (R Z7624 u83 83) u111 111),Z3860,Z3860⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5276 u42 42) u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z2047,Z5826,Z2047,Z2047⟩,⟨(R u57 Z3020 57),(R Z6933 u83 83),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4374⟩⟩,⟨⟨⟨Z35,Z4817,Z35,Z35⟩,⟨(R Z1362 u28 28),Z5440,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2306,Z6318,Z2306,Z2306⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨Z441,(R Z4946 u78 78),Z441,Z441⟩,⟨Z1598,Z5571,Z1598,Z1598⟩,⟨Z2613,(R Z6664 u111 111),Z2613,Z2613⟩,⟨Z3661,(R Z7407 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R Z647 u78 78),(R Z5042 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1827,Z5704,Z1827,Z1827⟩,⟨Z2854,(R (R Z6812 u68 68) u83 83),Z2854,Z2854⟩,⟨(R (R Z4010 u42 42) u106 106),(R Z7714 u88 88),(R (R Z4010 u42 42) u106 106),(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨Z1056,Z5319,Z1056,Z1056⟩,⟨Z2081,Z5866,Z2081,Z2081⟩,⟨(R u121 Z3060 121),(R Z6985 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4865 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5472 u42 42) u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2424 u15 15),(R (R Z6408 u83 83) u88 88),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3443,(R Z7189 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4965 u78 78),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1656 u88 88),Z5597,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2697 116),(R Z6727 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3757,Z7485,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z739 71),Z5207,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R (R Z5766 u42 42) u106 106),Z1871,Z1871⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6852 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4102 u78 78),Z7798,(R Z4102 u78 78),(R Z4102 u78 78)⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5345,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2207,(R Z5994 u68 68),Z2207,Z2207⟩,⟨(R u126 Z3199 126),Z7045,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4580 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4892,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1485,Z5501,Z1485,Z1485⟩,⟨Z2500,(R Z6452 u88 88),Z2500,Z2500⟩,⟨Z3547,(R Z7243 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z4987 u78 78),Z548,Z548⟩,⟨Z1715,Z5630,Z1715,Z1715⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6748 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R (R Z7581 u83 83) u88 88),Z3806,Z3806⟩⟩,⟨⟨Z803,(R (R Z5237 u42 42) u106 106),Z803,Z803⟩,⟨(R u102 Z1963 102),(R (R Z5782 u42 42) u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2954 121),(R Z6890 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u23 Z1184 23),Z5382,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R Z2241 u111 111),Z6082,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3258 u111 111),Z7078,(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R (R (R Z4741 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4789 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨Z2287,(R Z6242 u83 83),Z2287,Z2287⟩,⟨Z3325,Z7114,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z405 1),(R Z4933 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u23 Z1562 23),(R (R Z5544 u42 42) u106 106),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7349 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z594 u68 68),(R Z5023 u78 78),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1805,(R (R Z5669 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2825,(R (R Z6790 u68 68) u111 111),Z2825,Z2825⟩,⟨Z3864,Z7656,Z3864,Z3864⟩⟩,⟨⟨Z882,Z5293,Z882,Z882⟩,⟨(R (R Z2055 u8 8) u39 39),Z5832,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u57 Z3030 57),(R Z6943 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1366 u28 28),Z5449,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6334,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3413,Z7153,Z3413,Z3413⟩⟩,⟨⟨(R Z462 u42 42),(R Z4951 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1604 u87 87),Z5580,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2637 u52 52),Z6686,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3689,(R Z7419 u83 83),Z3689,Z3689⟩⟩,⟨⟨Z653,(R Z5050 u78 78),Z653,Z653⟩,⟨Z1836,(R (R Z5754 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2863,(R (R Z6817 u68 68) u83 83),Z2863,Z2863⟩,⟨Z4030,(R (R Z7727 u88 88) u111 111),Z4030,Z4030⟩⟩,⟨⟨(R Z1072 u87 87),Z5327,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2099 57),Z5871,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7005,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4502⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4869,(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u92 Z1439 92),Z5478,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u46 Z2458 46),(R Z6422 u83 83),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3469,Z7198,Z3469,Z3469⟩⟩,⟨⟨Z526,(R Z4971 u78 78),Z526,Z526⟩,⟨(R u1 Z1668 1),(R (R Z5611 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6733 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3775,(R (R Z7517 u82 82) u88 88),Z3775,Z3775⟩⟩,⟨⟨(R Z754 u111 111),Z5215,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u102 Z1900 102),(R (R Z5770 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2921 116),(R Z6858 u68 68),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4196,(R Z7812 u111 111),Z4196,Z4196⟩⟩,⟨⟨(R Z1127 u82 82),(R (R Z5353 u42 42) u106 106),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2213,(R Z6006 u68 68),Z2213,Z2213⟩,⟨(R u126 Z3204 126),(R Z7050 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4610⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4898,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1497,Z5506,Z1497,Z1497⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6502 u88 88),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3568,Z7268,Z3568,Z3568⟩⟩,⟨⟨Z555,(R (R (R Z4992 u42 42) u78 78) u106 106),Z555,Z555⟩,⟨(R u102 Z1744 102),Z5642,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2758,(R (R Z6753 u68 68) u88 88),Z2758,Z2758⟩,⟨Z3827,(R Z7601 u83 83),Z3827,Z3827⟩⟩,⟨⟨(R Z807 u78 78),Z5246,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5786 u42 42) u106 106),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2958 121),(R Z6903 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4312⟩,⟨⟨Z1235,Z5391,Z1235,Z1235⟩,⟨Z2249,(R Z6118 u83 83),Z2249,Z2249⟩,⟨(R Z3263 u111 111),(R (R Z7084 u82 82) u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩,(R Z4745 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2293,Z6260,Z2293,Z2293⟩,⟨Z3337,(R Z7123 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4937 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,(R (R Z5548 u42 42) u106 106),Z1580,Z1580⟩,⟨Z2560,(R Z6620 u111 111),Z2560,Z2560⟩,⟨Z3641,Z7378,Z3641,Z3641⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5031 u78 78),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1816,Z5680,Z1816,Z1816⟩,⟨(R u23 Z2832 23),(R (R Z6799 u68 68) u82 82),(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨Z3880,(R Z7701 u88 88),Z3880,Z3880⟩⟩,⟨⟨(R u23 Z928 23),Z5304,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2061,Z5847,Z2061,Z2061⟩,⟨(R u57 Z3034 57),(R Z6955 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4442⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4839 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5464 u42 42) u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6356 u82 82),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z7159,Z3424,Z3424⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4956 u42 42) u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5585,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z6713 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3703,(R Z7440 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u46 Z659 46),(R Z5054 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1845,(R (R Z5758 u42 42) u106 106),Z1845,Z1845⟩,⟨(R Z2874 u87 87),(R (R Z6832 u68 68) u88 88),(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨(R Z4056 u78 78),Z7772,(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩,⟨⟨Z1076,Z5332,Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z5966 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u92 Z3115 92) 116),Z7016,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,Z5484,Z1461,Z1461⟩,⟨(R u46 Z2465 46),(R Z6430 u83 83),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3475,(R Z7211 u82 82),Z3475,Z3475⟩⟩,⟨⟨Z538,(R Z4977 u78 78),Z538,Z538⟩,⟨(R u65 Z1694 65),(R (R Z5615 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6737 u68 68) u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3783,(R Z7542 u82 82),Z3783,Z3783⟩⟩,⟨⟨Z774,Z5220,Z774,Z774⟩,⟨Z1914,(R (R Z5774 u42 42) u106 106),Z1914,Z1914⟩,⟨(R u57 Z2945 57),(R Z6865 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4218,(R Z7837 u111 111),Z4218,Z4218⟩⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5374 u42 42) u106 106),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨Z3211,Z7063,Z3211,Z3211⟩,Z4674⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4902,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 Z1533 126),(R (R Z5511 u42 42) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2512 57),(R Z6512 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,(R Z7275 u111 111),Z3579,Z3579⟩⟩,⟨⟨Z564,(R Z5000 u78 78),Z564,Z564⟩,⟨(R Z1762 u106 106),Z5647,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,(R Z6759 u68 68),Z2769,Z2769⟩,⟨Z3832,(R (R Z7609 u83 83) u111 111),Z3832,Z3832⟩⟩,⟨⟨Z811,(R (R Z5268 u42 42) u106 106),Z811,Z811⟩,⟨(R u71 Z2007 71),Z5805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6910,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4334⟩,⟨⟨(R u57 Z1245 57),Z5398,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z6178 u82 82),Z2259,Z2259⟩,⟨(R u126 Z3294 126),(R (R Z7092 u82 82) u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1326 92),Z5436,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u46 Z2299 46),(R Z6300 u83 83),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3352,Z7138,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1589,Z5559,Z1589,Z1589⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7399 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z638,(R Z5037 u78 78),Z638,Z638⟩,⟨Z1820,Z5698,Z1820,Z1820⟩,⟨(R u23 Z2840 23),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨Z3884,(R Z7708 u88 88),Z3884,Z3884⟩⟩,⟨⟨(R u23 Z1027 23),Z5313,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u102 Z2071 102),Z5861,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3056 121),(R Z6967 u83 83),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5468 u42 42) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2404,(R Z6374 u82 82),Z2404,Z2404⟩,⟨Z3433,(R Z7167 u111 111),Z3433,Z3433⟩⟩,⟨⟨Z497,(R Z4961 u78 78),Z497,Z497⟩,⟨(R u92 Z1633 92),Z5593,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2665 u83 83),(R (R Z6718 u68 68) u83 83),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3742,(R Z7465 u111 111),Z3742,Z3742⟩⟩,⟨⟨(R u46 Z670 46),Z5196,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u116 Z1856 116),(R (R Z5762 u42 42) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2878,(R (R (R Z6836 u68 68) u88 88) u111 111),Z2878,Z2878⟩,⟨(R (R (R Z4082 u42 42) u78 78) u106 106),Z7783,(R (R (R Z4082 u42 42) u78 78) u106 106),(R (R (R Z4082 u42 42) u78 78) u106 106)⟩⟩,⟨⟨Z1088,Z5339,Z1088,Z1088⟩,⟨Z2189,(R (R Z5978 u68 68) u83 83),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7027,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4882,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1475,Z5493,Z1475,Z1475⟩,⟨(R Z2479 u64 64),(R (R Z6440 u83 83) u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3495,(R Z7223 u83 83),Z3495,Z3495⟩⟩,⟨⟨Z544,(R Z4982 u78 78),Z544,Z544⟩,⟨(R u65 Z1701 65),Z5623,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6743 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3789,(R Z7557 u82 82),Z3789,Z3789⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5225 u42 42) u106 106),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u102 Z1954 102),(R (R Z5778 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2949 121),(R (R Z6875 u68 68) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4236,(R Z7850 u111 111),Z4236,Z4236⟩⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5378 u42 42) u106 106),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2237 u111 111),Z6056,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7071 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4722⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4923 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1544 126),Z5518,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),(R Z6520 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R Z7294 u83 83),Z3594,Z3594⟩⟩,⟨⟨Z576,(R (R (R Z5014 u42 42) u78 78) u106 106),Z576,Z576⟩,⟨Z1779,Z5651,Z1779,Z1779⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6766 u68 68) u83 83),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3839,(R (R Z7615 u83 83) u111 111),Z3839,Z3839⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5272 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u71 Z2019 71),Z5816,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6924,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4350⟩,⟨⟨(R u121 Z1268 121),Z5409,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u42 42),(R Z6192 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3304 126),(R Z7100 u83 83),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4782,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1277 121),Z5423,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,Z6214,Z2278,Z2278⟩,⟨Z3319,Z7109,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z4929 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z5531,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6570,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7325 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z585,(R (R (R Z5019 u42 42) u78 78) u106 106),Z585,Z585⟩,⟨Z1793,(R (R Z5666 u42 42) u106 106),Z1793,Z1793⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6786 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3861,(R (R Z7627 u83 83) u111 111),Z3861,Z3861⟩⟩,⟨⟨Z869,Z5282,Z869,Z869⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),Z5828,(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z3021 57),Z6938,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4394⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6322,Z2310,Z2310⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z446,(R Z4947 u78 78),Z446,Z446⟩,⟨(R Z1600 u87 87),Z5576,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2632,Z6674,Z2632,Z2632⟩,⟨Z3663,(R (R Z7412 u83 83) u88 88),Z3663,Z3663⟩⟩,⟨⟨(R Z649 u78 78),(R Z5046 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1829,Z5706,Z1829,Z1829⟩,⟨Z2856,(R (R Z6813 u68 68) u83 83),Z2856,Z2856⟩,⟨(R (R Z4012 u42 42) u106 106),(R (R Z7715 u88 88) u111 111),(R (R Z4012 u42 42) u106 106),(R (R Z4012 u42 42) u106 106)⟩⟩,⟨⟨Z1058,Z5320,Z1058,Z1058⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨Z3069,(R Z6987 u88 88),Z3069,Z3069⟩,Z4490⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z4866 u42 42) u106 106),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5473,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6414 u83 83),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3445,(R Z7191 u88 88),Z3445,Z3445⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4966 u78 78),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1659,(R (R Z5608 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u116 Z2698 116),(R (R Z6728 u68 68) u111 111),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3762,(R (R Z7494 u82 82) u83 83),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z742 71),Z5208,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R Z5767 u42 42) u106 106),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R u116 Z2909 116),(R (R Z6853 u68 68) u111 111),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z4106 u78 78),Z7799,(R Z4106 u78 78),(R Z4106 u78 78)⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5347,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2209,(R Z5998 u68 68),Z2209,Z2209⟩,⟨(R u126 Z3200 126),Z7046,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4893,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1487,Z5502,Z1487,Z1487⟩,⟨(R (R Z2501 u110 110) u111 111),Z6460,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3563,(R Z7244 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z550,(R Z4988 u78 78),Z550,Z550⟩,⟨(R (R Z1734 u38 38) u42 42),Z5634,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6749 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3809,(R (R Z7583 u83 83) u88 88),Z3809,Z3809⟩⟩,⟨⟨Z804,Z5243,Z804,Z804⟩,⟨(R u102 Z1966 102),(R (R Z5783 u42 42) u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u23 Z1191 23),Z5383,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2242,(R Z6090 u111 111),Z2242,Z2242⟩,⟨Z3259,(R Z7079 u111 111),Z3259,Z3259⟩,(R Z4742 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨(R Z2289 u106 106),(R Z6244 u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3327,(R Z7120 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R Z4934 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R (R Z5545 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u121 Z2550 121),Z6606,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7366,Z3632,Z3632⟩⟩,⟨⟨Z599,(R Z5025 u78 78),Z599,Z599⟩,⟨Z1813,(R (R Z5670 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2826,(R (R Z6794 u68 68) u82 82),Z2826,Z2826⟩,⟨Z3866,Z7668,Z3866,Z3866⟩⟩,⟨⟨Z884,Z5294,Z884,Z884⟩,⟨(R u102 Z2057 102),Z5833,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3031 57),Z6945,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4834,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1373 92),Z5451,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6338 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3415,Z7154,Z3415,Z3415⟩⟩,⟨⟨(R Z487 u78 78),(R Z4952 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1605 u87 87),Z5582,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u116 Z2640 116),(R Z6690 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3691,(R Z7435 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z654,(R Z5051 u78 78),Z654,Z654⟩,⟨(R Z1839 u52 52),(R (R Z5755 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2865,(R (R Z6818 u68 68) u88 88),Z2865,Z2865⟩,⟨Z4038,(R Z7729 u88 88),Z4038,Z4038⟩⟩,⟨⟨(R Z1073 u87 87),Z5328,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R Z2105 u42 42),Z5872,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7008,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4870,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5480,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2459,(R Z6424 u83 83),Z2459,Z2459⟩,⟨Z3470,(R Z7203 u82 82),Z3470,Z3470⟩⟩,⟨⟨Z529,(R Z4972 u78 78),Z529,Z529⟩,⟨(R u1 Z1672 1),(R (R Z5612 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),(R (R Z6734 u68 68) u82 82),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3776,(R Z7535 u82 82),Z3776,Z3776⟩⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨(R u102 Z1902 102),(R (R Z5771 u42 42) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2928 u88 88),(R Z6859 u68 68),(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z4206,Z7823,Z4206,Z4206⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5358,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2217,(R Z6010 u68 68),Z2217,Z2217⟩,⟨(R u126 Z3206 126),(R Z7055 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4614⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4899,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1498,Z5507,Z1498,Z1498⟩,⟨(R Z2506 u110 110),(R Z6506 u88 88),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3570,Z7271,Z3570,Z3570⟩⟩,⟨⟨Z557,(R Z4994 u78 78),Z557,Z557⟩,⟨(R u102 Z1750 102),Z5644,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2761,(R Z6756 u68 68),Z2761,Z2761⟩,⟨Z3828,(R Z7604 u83 83),Z3828,Z3828⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5248 u42 42) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5787 u42 42) u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2959 121),(R Z6904 u83 83),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4322⟩,⟨⟨(R u57 Z1239 57),Z5394,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R Z6126 u88 88),Z2250,Z2250⟩,⟨(R u126 Z3291 126),(R Z7088 u82 82),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4746 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5433 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u106 106),Z6262,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3339,(R Z7124 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4938 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1582,(R (R Z5549 u42 42) u106 106),Z1582,Z1582⟩,⟨Z2570,Z6626,Z2570,Z2570⟩,⟨Z3642,Z7379,Z3642,Z3642⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5032 u78 78),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1817,Z5682,Z1817,Z1817⟩,⟨(R u23 Z2834 23),(R (R Z6801 u68 68) u82 82),(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨Z3881,(R Z7704 u88 88),Z3881,Z3881⟩⟩,⟨⟨Z932,Z5305,Z932,Z932⟩,⟨(R u102 Z2067 102),Z5855,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3045 121),(R Z6963 u83 83),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5465 u42 42) u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6358 u82 82) u88 88),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,(R Z7160 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4957 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z6714 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3706,Z7456,Z3706,Z3706⟩⟩,⟨⟨Z663,(R Z5055 u78 78),Z663,Z663⟩,⟨(R u116 Z1847 116),(R (R Z5759 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2875 u87 87),(R (R Z6833 u68 68) u88 88),(R Z2875 u87 87),(R Z2875 u87 87)⟩,⟨(R Z4060 u78 78),Z7775,(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩,⟨⟨Z1077,Z5333,Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5970 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7017,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,Z4878,Z247,Z247⟩,⟨(R (R Z1469 u30 30) u61 61),Z5486,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),(R Z6432 u83 83),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3489,(R Z7219 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z540,(R Z4978 u78 78),Z540,Z540⟩,⟨(R u65 Z1695 65),(R (R Z5616 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6739 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3784,(R Z7547 u82 82),Z3784,Z3784⟩⟩,⟨⟨Z777,Z5221,Z777,Z777⟩,⟨Z1923,(R (R Z5775 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R (R Z6866 u68 68) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4220,Z7839,Z4220,Z4220⟩⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5375 u42 42) u106 106),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2225,Z6042,Z2225,Z2225⟩,⟨Z3230,Z7064,Z3230,Z3230⟩,Z4694⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4903,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1535 126),Z5513,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2515 57),(R Z6514 u88 88),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,Z7283,Z3589,Z3589⟩⟩,⟨⟨(R Z569 u28 28),(R Z5001 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨Z2770,(R Z6760 u68 68),Z2770,Z2770⟩,⟨Z3833,(R Z7611 u83 83),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5269 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z5809,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6913,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4338⟩,⟨⟨(R u57 Z1248 57),Z5400,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,(R Z6182 u83 83),Z2260,Z2260⟩,⟨(R u126 Z3301 126),(R Z7094 u82 82),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1339 u82 82),Z5437,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u46 Z2300 46),(R Z6306 u88 88),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3353,Z7140,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z4943 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1591,Z5564,Z1591,Z1591⟩,⟨(R u116 Z2589 116),(R Z6642 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3654,(R (R Z7400 u82 82) u88 88),Z3654,Z3654⟩⟩,⟨⟨Z641,(R Z5038 u78 78),Z641,Z641⟩,⟨Z1822,Z5699,Z1822,Z1822⟩,⟨(R u23 Z2843 23),(R (R Z6809 u68 68) u83 83),(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z3886,(R (R Z7709 u88 88) u111 111),Z3886,Z3886⟩⟩,⟨⟨Z1032,Z5314,Z1032,Z1032⟩,⟨(R u102 Z2072 102),Z5862,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3057 121),(R (R Z6968 u83 83) u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4476 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4862 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5469 u42 42) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2407,(R Z6386 u82 82),Z2407,Z2407⟩,⟨Z3434,Z7169,Z3434,Z3434⟩⟩,⟨⟨Z503,(R Z4962 u78 78),Z503,Z503⟩,⟨Z1635,Z5594,Z1635,Z1635⟩,⟨(R u116 Z2693 116),(R (R Z6720 u68 68) u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3749,Z7469,Z3749,Z3749⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5198 u42 42) u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u116 Z1858 116),(R (R Z5763 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2888,(R Z6848 u68 68),Z2888,Z2888⟩,⟨(R (R (R Z4084 u42 42) u78 78) u106 106),Z7787,(R (R (R Z4084 u42 42) u78 78) u106 106),(R (R (R Z4084 u42 42) u78 78) u106 106)⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5340,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R (R Z5980 u68 68) u83 83),Z2194,Z2194⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7038,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4574 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4885,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1476,Z5497,Z1476,Z1476⟩,⟨Z2497,(R Z6446 u83 83),Z2497,Z2497⟩,⟨Z3528,(R Z7227 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z545,(R Z4983 u78 78),Z545,Z545⟩,⟨(R u65 Z1704 65),Z5625,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2713 116),(R Z6744 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3801,(R (R Z7561 u82 82) u111 111),Z3801,Z3801⟩⟩,⟨⟨Z791,Z5227,Z791,Z791⟩,⟨(R u102 Z1956 102),(R (R Z5779 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2951 121),(R (R Z6878 u68 68) u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4260⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5379 u42 42) u106 106),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2238 u111 111),(R Z6058 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7074,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4924 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1547 u78 78),Z5519,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2522 57),(R (R Z6522 u88 88) u111 111),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5652,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u126 Z2807 126),(R (R Z6768 u68 68) u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3854,(R Z7617 u83 83),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5273 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6925,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4358⟩,⟨⟨(R u121 Z1270 121),Z5411,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),Z6200,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u126 Z3305 126),(R Z7102 u83 83),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29626 ok29626)
