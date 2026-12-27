import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s35701 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 7969786155846221561878) (lf 90117)) (node (lf 53328528777241) (lf 1117019160754192486) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588483047582) (lf 954862082821095476) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1859683) (lf 1103489671985922086) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3309935) (lf 7305703376888051138596) (lf 352267)) (node (lf 15503515811) (lf 1144030862041055256) (lf 15503515811) (lf 15503515811)) (node (lf 5973254153) (lf 9150566945342316298294) (lf 5973254153) (lf 5973254153)) (node (lf 131407411962027) (lf 6051225685288554807304) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14026940553) (lf 1026906486007955484) (lf 7674755366246876266558) (lf 14026940553)) (node (lf 11879702699) (lf 8634031075386093895708) (lf 11879702699) (lf 11879702699)) (node (lf 16175079633) (lf 8855419056655101018196) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 7674737322161552801800) (lf 974931) (lf 974931))) (node (node (lf 48929945329673) (lf 1008906378532012043) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 8043735273822407524396) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007636) (lf 9150639028225121796196) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3211591) (lf 7969930271034297679894) (lf 1204359)) (node (lf 1008911880453079196) (lf 1008892084880637976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033746499) (lf 1144013269855027252) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1103496271069052996) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3506553) (lf 972878685722574886) (lf 95118293049477)) (node (lf 101166211170440) (lf 1144037459110920216) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772246211) (lf 8486457142587358347328) (lf 15772246211) (lf 15772246211)) (node (lf 15906676909) (lf 7674566185375712411656) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 11879702701) (lf 8486511165991677591580) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 9372026969911710318676) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 14698143899) (lf 1116998269764829248) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719541) (lf 8265123224305089069100) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 1103464381204840456) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 7969714097152671875092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 7305658338692754096160) (lf 2483134469)) (node (lf 12013854883) (lf 1144008871808172056) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 8855464075059188760628) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941351) (lf 6493884492663606050824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 94567328481304) (lf 891813893100847152) (lf 1187979)) (node (lf 1417261) (lf 8486276978811053899804) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 8855419045659984740416) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192058031) (lf 8191102041038283653128) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626117) (lf 1144008871808172043) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 7084360466799689891884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 1144040757645852758) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 7305586270103599759372) (lf 16712130743) (lf 16712130743))) (node (node (lf 720662262378037388) (lf 128651921014870) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12752142490) (lf 9371972904725949218860) (lf 12752142490) (lf 12752142490)) (node (lf 123710025195727) (lf 1103475376589717516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 1071957876316946452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 73735) (lf 3408225) (lf 7674701306558673305632) (lf 73735)) (node (lf 12148121765) (lf 105558888153112) (lf 12148121765) (lf 12148121765)) (node (lf 126457663250566) (lf 8412580088802280210486) (lf 126457663250566) (lf 126457663250566)) (node (lf 925797) (lf 8191020976244990836744) (lf 925797) (lf 925797))) (node (node (lf 1140957193) (lf 126453166161944) (lf 936857586492899398) (lf 1140957193)) (node (lf 792728653582860428) (lf 9371756723147742019612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 891813890416492552) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 1026919680415924276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 8412535047308448284716) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 8855491117547673960538) (lf 8120901719) (lf 8120901719)) (node (lf 69826975096895) (lf 828753600296828940) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805829787) (lf 1035951068658057312) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608588390430) (lf 8412535051706494795828) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332689952801) (lf 1103490770423824406) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 828750302432985110) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 936849887629803542) (lf 155659)) (node (lf 87045020344130017658339344) (lf 1117021359777448042) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1441187619047604256) (lf 8486457135990288580660) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1103478677137915946) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 3482023) (lf 7305793448880598712356) (lf 1400971)) (node (lf 11879637157) (lf 136347495612440) (lf 11879637157) (lf 11879637157)) (node (lf 663561) (lf 8486529194683838267446) (lf 663561) (lf 663561)) (node (lf 1071986469458690218) (lf 828747002958528520) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7674638256168252833928) (lf 1080949681804935196) (lf 8191327250706466537534) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 981870486714236956) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 8855446078252865290324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1666396739890462770) (lf 7674755336560062316552) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10330573015638421454856) (lf 1035927979182309430) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802102669463) (lf 8634031084182186917932) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 9372063007504822370404) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 7010438369321756573716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3342663) (lf 7305631313796454940698) (lf 1335435)) (node (lf 1335331) (lf 1116978477548142616) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8634058110177997701172) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1103512763877933126) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 7969885243834116915238) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 1117018059967332376) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027415749) (lf 9371900858127027437632) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574827) (lf 6493992579054663139336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 981879285827190828) (lf 8191291228506517274698) (lf 1220629)) (node (lf 16174686383) (lf 8634103132980131954716) (lf 16174686383) (lf 16174686383)) (node (lf 12544182333624451366932) (lf 1117012562409111638) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 116557292945492) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 9150566939844758159404) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1103478674856214536) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7305676353091263610912) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1008905279020367896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 9150620987438333214772) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846502) (lf 7969624018563054534664) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 105562176487448) (lf 7674737344151785357360) (lf 1695889)) (node (lf 3020251173) (lf 9371720694350722990108) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 8486511185782886891584) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 7305676339897124077576) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 810733704834072708) (lf 864790088797028363) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11289650596080848748562) (lf 8264952087519248678956) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 103367511432038939215151174) (lf 1117024657037197398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050661371723958) (lf 7305604284502109274124) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 87971467526284) (lf 1008926169741606923) (lf 87971467526284) (lf 87971467526284)) (node (lf 532533) (lf 9371981911925203976236) (lf 532533) (lf 532533)) (node (lf 140202833862815) (lf 1103490769752735756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522841) (lf 7305793440084505690132) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122439) (lf 3391845) (lf 7969876233336327274528) (lf 1122439)) (node (lf 15369412773) (lf 1035933474257109016) (lf 15369412773) (lf 15369412773)) (node (lf 581701) (lf 9371810780636921724982) (lf 581701) (lf 581701)) (node (lf 1925227) (lf 6051207670890045292552) (lf 1925227) (lf 1925227))) (node (node (lf 2214731785) (lf 139647037456408) (lf 936859785516154954) (lf 2214731785)) (node (lf 1062946280693858444) (lf 7822284264148849655836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 9371999937318829768768) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 999900281473581064) (lf 7583965233) (lf 7583965233))) (node (node (lf 86871553228934) (lf 1053941277911760948) (lf 86871553228934) (lf 86871553228934)) (node (lf 1098979476296319124) (lf 9371765739143089799212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 7453250294686092181516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 9150404814656219037748) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457250336) (lf 1103492969715548186) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 7969714098252183502870) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 7674701301061115166742) (lf 548899)) (node (lf 123705863954589) (lf 1144046255204073483) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 9371900851529957670964) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 1103490772168654896) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887580933094851559428) (lf 3506547) (lf 8191291207615796346916) (lf 9887580933094851559428)) (node (lf 11879637129) (lf 1035947767908483096) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 8855473083357955145782) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 7674539163777948139528) (lf 16175177963) (lf 16175177963))) (node (node (lf 3422724115) (lf 1144000076319801372) (lf 7674755369545411149892) (lf 3422724115)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 981890280943468608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 981879282807259180) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 9372026979807314968678) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3195211) (lf 936849887898239002) (lf 1597603)) (node (lf 3422871587) (lf 954857684640038936) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8412724202890844700724) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 1103512765488545886) (lf 7449927719) (lf 7449927719))) (node (node (lf 647185) (lf 3441023) (lf 7010555475006696325162) (lf 647185)) (node (lf 10994736874783047434250) (lf 1144042956669141016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13624713357) (lf 1035933474257289280) (lf 13624713357) (lf 13624713357)) (node (lf 110620845065368920025317422) (lf 8781388844198808289288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46730922074117) (lf 1035922479140667403) (lf 46730922074117) (lf 46730922074117)) (node (lf 16174686381) (lf 9150620974244193681436) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 1117015860944044118) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378261) (lf 1117009263874179083) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 8634085127377715462188) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1103492968507588616) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7674611227969055965204) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 855785095008075808) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1080962874132037656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 9371999930721760002100) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6493920521460625080328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 119855827861528) (lf 891817192172601406) (lf 1302663)) (node (lf 97318390292645) (lf 810733700605444124) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 9371954901322555981888) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 828759097586614280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7822230220957683957892) (lf 954862086377865268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (node (lf 136905708437720) (lf 6272613637970259607564) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 434205) (lf 9150666019036560490540) (lf 434205) (lf 434205)) (node (lf 1008928926708908190) (lf 1103473178103300116) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 8191246162823429537812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3342697) (lf 8191246169420499304480) (lf 1122313)) (node (lf 125906229436549) (lf 1144019866924613656) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436399625) (lf 9150539923744552026166) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 828744803935240200) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 810733703893778460) (lf 999913478834339920) (lf 5436088337)) (node (lf 4228259887) (lf 8412580074508629049372) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1008922871206690900) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 7674701293364533772296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619768341) (lf 1116991672695062580) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680295) (lf 8265006130714777223212) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 9371981940512506298464) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310257855) (lf 7674638245168773726220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579351) (lf 1080989262411497483) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117047) (lf 8043645206227906461748) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025179297) (lf 1103475378200330276) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 828752501456273430) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 8191237156723686408214) (lf 1204357)) (node (lf 123708011454621) (lf 819740897712504856) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115221553312) (lf 1035926877187522612) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442787) (lf 134703463465030) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940485) (lf 3408249) (lf 882806693175001126) (lf 9731940485)) (node (lf 12416491657) (lf 1035951066443415576) (lf 12416491657) (lf 12416491657)) (node (lf 13893198019) (lf 954868679890862144) (lf 13893198019) (lf 13893198019)) (node (lf 16175177957) (lf 7010483398720960593928) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 819749699509993516) (lf 7674755370644922777670) (lf 12013707411)) (node (lf 62126769446957) (lf 8855419025868775440412) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 9371981933915436531796) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 10537361555) (lf 1035933476472012864) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 1053936877918928940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 9372063010803357253738) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 828750302298767380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 8191327230915257237530) (lf 1409359877)) (node (lf 11476967587) (lf 1026915279751708696) (lf 11476967587) (lf 11476967587)) (node (lf 5704818755) (lf 9150593965840568942644) (lf 5704818755) (lf 5704818755)) (node (lf 131407143526599) (lf 5903588682303826657288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 9060401163) (lf 972878685991010346) (lf 385031)) (node (lf 11745452195) (lf 7822194192156302082076) (lf 11745452195) (lf 11745452195)) (node (lf 15906513037) (lf 1144019866924793920) (lf 15906513037) (lf 15906513037)) (node (lf 132507192090831) (lf 7231871349203642138632) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980732527781374738436) (lf 1080958477897957420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 9150666010240467468316) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 1080989262411497558) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 125353654517846) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819259547) (lf 8486529189186280128556) (lf 12819259547) (lf 12819259547)) (node (lf 105785658228184424664186910) (lf 1103463281961631756) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162391) (lf 882806691967041556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3211615) (lf 972878685319921696) (lf 11074183301)) (node (lf 12148056227) (lf 1008906378532012056) (lf 12148056227) (lf 12148056227)) (node (lf 127007486173379) (lf 7822284278442500816950) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121098343) (lf 7305577260705321746440) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695903) (lf 125353386082328) (lf 936856486981271620) (lf 1695903)) (node (lf 130303739125901) (lf 8486313007608072929308) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 7969786148149640167432) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 1008905281637974068) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 7822239236948668891180) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 9150612001129799385178) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905573990584) (lf 7969714092754625363980) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 6375596059) (lf 1117012562409111563) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 7822239241346715402292) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144036915530023070) (lf 1103500665894404116) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178785) (lf 8781587009179482718228) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79174032212100) (lf 3506539) (lf 7010528450110397169700) (lf 79174032212100)) (node (lf 10846928735012479320070) (lf 1035944469373550616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5973352517) (lf 1053942375477067830) (lf 5973352517) (lf 5973352517)) (node (lf 131407546245323) (lf 7674521149379438624776) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879456909) (lf 864776899690758172) (lf 1071978769453793374) (lf 11879456909)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 1080980466318360660) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919390896) (lf 7674728314962298044424) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48930482233367) (lf 864791193073483830) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 8855301941074556616748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 9372026976508780085344) (lf 8120901657) (lf 8120901657)) (node (lf 140204243140798) (lf 7305793435686459179020) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 35736342749209) (lf 1053968765970890854) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292319) (lf 8633941016587685855284) (lf 12819292319) (lf 12819292319)) (node (lf 123709958062240) (lf 1103496268921569316) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260715) (lf 7969741119849947774998) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 855785094336987158) (lf 155653)) (node (lf 53330676293661) (lf 1144040757645852683) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 8043735278220454035508) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1103490771497566246) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3342703) (lf 7453277329477995986980) (lf 614411)) (node (lf 15503581351) (lf 119852807929880) (lf 15503581351) (lf 15503581351)) (node (lf 565257) (lf 8412724203990356328502) (lf 565257) (lf 565257)) (node (lf 131407411765419) (lf 6125012661583527231496) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879587985) (lf 1035913683047514123) (lf 7969930293024530235454) (lf 11879587985)) (node (lf 11879702695) (lf 8855392004271011168284) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 9150566961834990714964) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 7969885227341442498568) (lf 974899) (lf 974899))) (node (node (lf 48930482233353) (lf 1026920779927552054) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 16644776148) (lf 9371999957110039068772) (lf 16644776148) (lf 16644776148)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3227975) (lf 8191291199919214952470) (lf 1335431)) (node (lf 8265006124671624773776) (lf 1026906483658555416) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 8265123228703135580212) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1103500669115629636) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10537246853) (lf 3539321) (lf 999900283486847014) (lf 10537246853)) (node (lf 101166882275464) (lf 1035953265466703896) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772377291) (lf 8634031095177303195712) (lf 15772377291) (lf 15772377291)) (node (lf 1941677) (lf 7969714090555602108424) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 94567060389932) (lf 8781587036667273412678) (lf 12013756563)) (node (lf 106114751783085) (lf 8855446047466539712540) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 9372062998708729348180) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 14698111123) (lf 1116998268757737483) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 8412697176895033917484) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 1103469878763061256) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 8191075026037589147668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 7453232291282698944544) (lf 4630618117)) (node (lf 15235080355) (lf 819754091852234776) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 9150611980239078457396) (lf 15369543875) (lf 15369543875)) (node (lf 131407143297191) (lf 7305541231908302716936) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 98965106622488) (lf 936849889374634032) (lf 1187975)) (node (lf 26941055131685) (lf 8633850931400998748188) (lf 26941055131685) (lf 26941055131685)) (node (lf 129755929673868) (lf 9150566950839874437184) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203907735759) (lf 8781397851398063046664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670533) (lf 819754091852234763) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1080992560946430038) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 7674521151578461880332) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971467575444) (lf 131950455947350) (lf 87971467575444) (lf 87971467575444)) (node (lf 12752076954) (lf 8634112148975479734316) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862875) (lf 1103478675124649996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408153) (lf 7674701299961603538964) (lf 3408153) (lf 3408153)))) (node (node (node (lf 188423) (lf 3440993) (lf 8191210140623480274976) (lf 188423)) (node (lf 11611185285) (lf 981890277923356696) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8633941017687197483062) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991333) (lf 8781316786604770230280) (lf 991333) (lf 991333))) (node (node (lf 2214731789) (lf 131950455947288) (lf 972886383511928902) (lf 2214731789)) (node (lf 1062946280693907620) (lf 7084369465202851627036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 9371981922920320254016) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 909828288926007304) (lf 7584211025) (lf 7584211025))) (node (node (lf 84023517438318590189256710) (lf 1035926879402246196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 8633895976193365557292) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 9150639022727563657306) (lf 5973401625) (lf 5973401625)) (node (lf 69826438225983) (lf 7453232280287582666764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829783) (lf 1035951066443415563) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070564040734) (lf 8486322028001467220020) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332287299617) (lf 1103475377529241626) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 7231844335302459260950) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3359031) (lf 972878684648833046) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1144042957273284714) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691389105) (lf 8634031088580233429044) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772459235) (lf 1103489672254357546) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 3359091) (lf 7674728330355460833316) (lf 1663115)) (node (lf 12416508069) (lf 139646433148952) (lf 12416508069) (lf 12416508069)) (node (lf 729097) (lf 8855464076158700388406) (lf 729097) (lf 729097)) (node (lf 1071986469458493610) (lf 7231817306008113594376) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1204243) (lf 1116978478555529244) (lf 7674737355146901635140) (lf 1204243)) (node (lf 12819226795) (lf 1008892084881113116) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7969903241739952013320) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421438472) (lf 1116992771199516683) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015642841255) (lf 8855392013067104190508) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 9150639029324633423974) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7305586274501646270484) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3375433) (lf 7969714100451206758426) (lf 1597579)) (node (lf 2617548835) (lf 1144000075715018776) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8855419039062914973748) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 1103500669920936016) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 139275) (lf 3359103) (lf 8191291208715307974694) (lf 139275)) (node (lf 58826892337187) (lf 1144039658134208536) (lf 58826892337187) (lf 58826892337187)) (node (lf 15906513099) (lf 981890277923536960) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574823) (lf 7305649318299359805448) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46730922074131) (lf 981879282806915083) (lf 8191327260602071187536) (lf 46730922074131)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 1026943867054456918) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236557) (lf 1008922873824018516) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 9371927868729675431980) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 134702523547656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7305703374689027883040) (lf 9463472261)) (node (lf 1351717) (lf 1026919677798285336) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 9371981916323250487348) (lf 15369543813) (lf 15369543813)) (node (lf 1071983720075411622) (lf 8781280757807751200776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 105562444922904) (lf 7969885249331675054128) (lf 1302667)) (node (lf 24741897609229) (lf 6715425576528734748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8634085138372831739968) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 7453250292487068925960) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848892909928580) (lf 864790093830291508) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282405043) (lf 8412526040109193527340) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1144046255204073558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1026940570868416602) (lf 1302559) (lf 1302559)) (node (lf 532525) (lf 8855491092258906521644) (lf 532525) (lf 532525)) (node (lf 140202699612367) (lf 1103496267310956556) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162395) (lf 7674728321559367811092) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3424613) (lf 8191237162221244547104) (lf 1237127)) (node (lf 15369281669) (lf 1053947873035026456) (lf 15369281669) (lf 15369281669)) (node (lf 4765294601) (lf 8412670160794827784246) (lf 4765294601) (lf 4765294601)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473609) (lf 774704906874748956) (lf 972888582535184458) (lf 3288473609)) (node (lf 1433647) (lf 864776896133988380) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9150666030031676768320) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 1071957875511640072) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100065692762246) (lf 1080962874132037643) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098977826827436180) (lf 7822284272944942678060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 9150612004428334268512) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884026638398) (lf 828759097855049740) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819095707) (lf 1144037459110920203) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 9371765743541136310324) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738332016672) (lf 1103489671583268896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227943) (lf 8191075027137100775446) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1144050653250650123) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624272048) (lf 981883680853770292) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1103496269726875696) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 828755801064947750) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 1117012562409111576) (lf 12416508041) (lf 12416508041)) (node (lf 12175256455500754599946) (lf 9150639002936354357302) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726117) (lf 6125039683181291503624) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 810742499986800684) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 16040583343) (lf 8412697168098940895260) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 9150611997831264501844) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 8191327221019652587528) (lf 2023651) (lf 2023651))) (node (node (lf 10404368998033136959498) (lf 981890277923356683) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135801968320663) (lf 1008900880974135340) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 9372063008604333998182) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 7674539170375017906196) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7674701303260138422298) (lf 7158066364012550996100)) (node (lf 6644097059) (lf 94563771711512) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 8486511179185817124916) (lf 15235375299) (lf 15235375299)) (node (lf 6912794663) (lf 5460866824533992112136) (lf 6912794663) (lf 6912794663))) (node (node (lf 253963) (lf 3473791) (lf 7305703380186586021930) (lf 253963)) (node (lf 11745468587) (lf 1117024657037197336) (lf 11745468587) (lf 11745468587)) (node (lf 15906463885) (lf 1053947873035206720) (lf 15906463885) (lf 15906463885)) (node (lf 110621361578709332299202606) (lf 6272640657369000624136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 1035922481624170540) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 8855491083462813499420) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1144037459110920278) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 123154362794070) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 8855446056262632734764) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1103496267042521096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 7010555462912068419604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3473755) (lf 882806692772347936) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1116991671687872536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839118407) (lf 9150666023434607001652) (lf 5839118407) (lf 5839118407)) (node (lf 7584145509) (lf 828743704423596040) (lf 7584145509) (lf 7584145509))) (node (node (lf 1433735) (lf 123154362794008) (lf 936853188446388286) (lf 1433735)) (node (lf 97318390292621) (lf 8043591149838238384156) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8486529200181396406336) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 7305703361494888349704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248516) (lf 98965106901044) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499315) (lf 9150395803058917769260) (lf 1499315) (lf 1499315)) (node (lf 53332287348821) (lf 9371954915616207143002) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437688) (lf 7305631306099873546252) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375612447) (lf 1053962168632688730) (lf 6375612447) (lf 6375612447)) (node (lf 368669) (lf 9372026947921477763116) (lf 368669) (lf 368669)) (node (lf 1144037465621479582) (lf 1103478675661520916) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293467) (lf 7674755343157132083220) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1677860873) (lf 3391851) (lf 7674755349754201849888) (lf 1677860873)) (node (lf 8412526040113556504708) (lf 116554004594712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 729159) (lf 9371900852629469298742) (lf 729159) (lf 729159)) (node (lf 1630363545429098538) (lf 7231799291609604079624) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 810733704162213916) (lf 1071971072872398928) (lf 5436219409)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 1026937269984608340) (lf 6510223439) (lf 6510223439)) (node (lf 132507057660081) (lf 8191210127429340741640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13745439023113) (lf 1116991671687872523) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680279) (lf 8412580083304722071596) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120967257) (lf 9150639026026098540640) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 891813890684928012) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966841503) (lf 1080989264223535204) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117039) (lf 8265006135112823734324) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025113761) (lf 1103478676735262756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7674584207470803320854) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7674737329858134196246) (lf 1335429)) (node (lf 123708011454609) (lf 864776894657298456) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 1053941275965440052) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 134704134553680) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3424633) (lf 891813892429758502) (lf 95118293082253)) (node (lf 12416589961) (lf 1053965465221333016) (lf 12416589961) (lf 12416589961)) (node (lf 14698537163) (lf 8043735284817523802176) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 7231844327605877866504) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 864785695515344940) (lf 7969903275824812474438) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 9150566931048665137180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8855491114249139077204) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 1035933474257109003) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1080958476085805100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 9372063014101892137072) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 7305649331493499338784) (lf 2483101701)) (node (lf 12013838499) (lf 1053936877918584856) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 9371954894725486215220) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 6051162634893771505672) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 126452897726475) (lf 999900283755282474) (lf 647199)) (node (lf 15772016811) (lf 8043555121041219354652) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 8265123235300205346880) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 7305658325498614562824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 1116987274648551468) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 9372026939125384740892) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 1117018059967332438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521223397517) (lf 126452897726550) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819194011) (lf 8634103141776224976940) (lf 12819194011) (lf 12819194011)) (node (lf 105785658228184424664121374) (lf 1103466580496564236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 891813891221798932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 999900283084193824) (lf 13221666949)) (node (lf 15369281699) (lf 1026920777309929496) (lf 15369281699) (lf 15369281699)) (node (lf 113263053914246) (lf 864791189785149494) (lf 113263053914246) (lf 113263053914246)) (node (lf 925799) (lf 7453151213295266594824) (lf 925799) (lf 925799))) (node (node (lf 1695919) (lf 125353654517784) (lf 972885284000301124) (lf 1695919)) (node (lf 97318390243469) (lf 8633886960198017777692) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 9371972915721065496640) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 8781442887394336833544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830836387863) (lf 1008905281906409524) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466515) (lf 819749695953223724) (lf 1466515) (lf 1466515)) (node (lf 6510288983) (lf 9371972930014716657754) (lf 6510288983) (lf 6510288983)) (node (lf 2007277) (lf 7010501415318493364236) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 819754093999734836) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 1103478675795738646) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 7969687076654419230742) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138699) (lf 3539307) (lf 7305676355290286866468) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1053958868151468056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 663621) (lf 1080963973643943990) (lf 663621) (lf 663621)) (node (lf 131407546245291) (lf 7969669054559328321544) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14026940557) (lf 954848891969896476) (lf 7674728344649111994430) (lf 14026940557)) (node (lf 4228243495) (lf 9371810766343270563868) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 1117009263874195540) (lf 15101206735) (lf 15101206735)) (node (lf 132507124760752) (lf 7969876220142187741192) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48929945346057) (lf 100064618528822) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 8855473108646722584676) (lf 136904298930389) (lf 136904298930389)) (node (lf 140203706269886) (lf 7453376395475658784780) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 53328528793625) (lf 1080990361923141643) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325175) (lf 8855301945472603127860) (lf 17114325175) (lf 17114325175)) (node (lf 123709957996704) (lf 1103500666968145956) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309867) (lf 8191102048734865047574) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3326257) (lf 882806692101259286) (lf 286725)) (node (lf 53328528744465) (lf 1117021359509012586) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362592289) (lf 8265096207105371308084) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 1103496269055787046) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3375473) (lf 936849888569327652) (lf 1155211)) (node (lf 15503646887) (lf 123151745466392) (lf 15503646887) (lf 15503646887)) (node (lf 729169) (lf 8855446061760190873654) (lf 729169) (lf 729169)) (node (lf 129207851638955) (lf 6272586614173472079880) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 1053928083772227612) (lf 8191291221909447508030) (lf 14027071633)) (node (lf 12819243183) (lf 9150539909450900865052) (lf 12819243183) (lf 12819243183)) (node (lf 16174948497) (lf 8412724220483030745172) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 10330573015638421454868) (lf 1035927978913873974) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015777091735) (lf 8412670155297269645356) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833497) (lf 9150666049822886068324) (lf 16644833497) (lf 16644833497)) (node (lf 3293443) (lf 6493929535256949604372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3260743) (lf 8781587010278994346006) (lf 1597575)) (node (lf 1008911880453079184) (lf 1035913683047514136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624713411) (lf 8412697181293080428596) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1103496271203270726) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11610988677) (lf 3187075) (lf 1071957877524906022) (lf 11610988677)) (node (lf 101166882259080) (lf 1053967664244621336) (lf 101166882259080) (lf 101166882259080)) (node (lf 129207314768067) (lf 8855392024062220468288) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8191075019440519381000) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 94567328825388) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 132503030849709) (lf 9371954881531346681884) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522516036) (lf 1008926169741606998) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 1116998270033264704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 8634058105779951190060) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410617757850) (lf 1103472077786349576) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 6272631656766815633428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 7674593220167616217120) (lf 2483200005)) (node (lf 12013887651) (lf 864790088797028376) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 9371972909123995729972) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7453115184498247565320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 98965375057944) (lf 7305766433879904206896) (lf 1302673)) (node (lf 3288703019) (lf 8855211860285916020764) (lf 3288703019) (lf 3288703019)) (node (lf 129756332327052) (lf 9371927879724791709760) (lf 129756332327052) (lf 129756332327052)) (node (lf 140203907735727) (lf 6494019600652427411464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 819754097556504628) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 810742496698466348) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1117021358502264918) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783927) (lf 6125012663782550487052) (lf 17114783927) (lf 17114783927))) (node (node (lf 87971467575436) (lf 136348502523990) (lf 87971467575436) (lf 87971467575436)) (node (lf 11946770586) (lf 8855473077860397006892) (lf 11946770586) (lf 11946770586)) (node (lf 123710025195679) (lf 134702523580428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424537) (lf 8191210134026410508308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 319495) (lf 3490145) (lf 7305793446681575456800) (lf 319495)) (node (lf 15369347237) (lf 1008911876090232856) (lf 15369347237) (lf 15369347237)) (node (lf 5436399685) (lf 8855301946572114755638) (lf 5436399685) (lf 5436399685)) (node (lf 991345) (lf 5682272789415183171592) (lf 991345) (lf 991345))) (node (node (lf 3288473613) (lf 136348502523928) (lf 999907981276201030) (lf 3288473613)) (node (lf 1062946280693907596) (lf 7822239228152575868956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 8855491103254022799424) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 936849886690279432) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517546408279781031942) (lf 1035926877187244043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 8855256905078282829868) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 9150666044325327929434) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563640414) (lf 7010528436916257636364) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12819112095) (lf 1080987064931844192) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 8633895980591412068404) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1103486372645683226) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 7305631311597431685142) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3408183) (lf 999900282413105174) (lf 548875)) (node (lf 87046201075363972919787536) (lf 1117024657037197323) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 8855392017465150701620) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 1103490771766001706) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3391859) (lf 7674737337554715590692) (lf 1155085)) (node (lf 11208532105) (lf 1008926169741606936) (lf 11208532105) (lf 11208532105)) (node (lf 12101460473105837752328) (lf 9150611981338590085174) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1062978719843958954) (lf 7305604282303086018568) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 7969885260326791331908) (lf 1543675923)) (node (lf 16040452267) (lf 1116978477548617756) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8486529211176512684116) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 8191264170624869285896) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 105562176667712) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 9371999958209550696550) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3457353) (lf 828753601236353050) (lf 1335443)) (node (lf 2885984291) (lf 810742494416699416) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 9150566944242804670516) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1103512764549021776) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3383707) (lf 8781587019075087368230) (lf 253969)) (node (lf 10994466657705893576714) (lf 1080990361923141656) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027415693) (lf 1008911876090413120) (lf 14027415693) (lf 14027415693)) (node (lf 69826438324327) (lf 7453223270889304653832) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29139004497941) (lf 1026915279751708683) (lf 8781650092559614853200) (lf 29139004497941)) (node (lf 12953460909) (lf 9371972895929856196636) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522401300) (lf 1053965465221333078) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214830107) (lf 1035944469373550603) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 8412724198492798189612) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 1103489669972656136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 7674593213570546450452) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7674638256163890004000) (lf 10000343173)) (node (lf 55528894341157) (lf 1035926877187244056) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 8855491096656953032756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 5534689829625983565832) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 116557292929048) (lf 8781650074967428808752) (lf 1433739)) (node (lf 3288703013) (lf 7084360458003596869660) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 8855446067257749012544) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 8191120055436793167880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087519248530) (lf 954862086109429812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482931) (lf 8486313016404165951532) (lf 1482931) (lf 1482931)) (node (lf 103367511405016791359471638) (lf 8412724223781565628506) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 8191048000041778364428) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846491) (lf 1026940568519524363) (lf 2214846491) (lf 2214846491)) (node (lf 532509) (lf 9150638997438796218412) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 1103500665357533196) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 7674737328758622568468) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3457381) (lf 7453376406470775062560) (lf 1368199)) (node (lf 99517413499013) (lf 1080969471201902616) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973352519) (lf 8634031089679745056822) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 6272568599774962565128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 774704900767711243) (lf 999910180299456586) (lf 5435957257)) (node (lf 3288719403) (lf 8043645193033766928412) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 9372026958916594040896) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107217) (lf 7231979435594699227144) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100066162565254) (lf 1080962875944468532) (lf 100066162565254) (lf 100066162565254)) (node (lf 1098979476296204436) (lf 864785692227010604) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901717) (lf 9371972933313251541088) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 7010555458514021908492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 7822284277342989189172) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401054597152) (lf 1103500666699710496) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 6272631657866327261206) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 7305793441184017317910) (lf 1106053)) (node (lf 106113677893777) (lf 774704900767711256) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115624272032) (lf 1008905279020646452) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 1103500667773452336) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 828759099599880230) (lf 9887652997285959254020)) (node (lf 12416589989) (lf 1144034160575987736) (lf 12416589989) (lf 12416589989)) (node (lf 12175328513094792527882) (lf 9371999931821271629878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 6493974564656153624584) (lf 1941739) (lf 1941739))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 8191291225207982391364) (lf 10134659219)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 9371972926716181774420) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 10671595675) (lf 1026926277217255488) (lf 10671595675) (lf 10671595675)) (node (lf 7010591510958326464662) (lf 1026915279752052780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 9150666053121420951658) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7969687075554907602964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260747) (lf 7674728324857902694426) (lf 1089541)) (node (lf 3422904355) (lf 981879282806915096) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 8634085131775761973300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 5534653800828964536328) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385035) (lf 3506559) (lf 891813892698193962) (lf 385035)) (node (lf 11611234467) (lf 6641602571436743295004) (lf 11611234467) (lf 11611234467)) (node (lf 15906513093) (lf 1080969471202082880) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090855) (lf 6494001586253917896712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801187861) (lf 1053936880133685292) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 9150638988642703196188) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 1035953265466703958) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 5682272791614206427148) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830101) (lf 123151745466379) (lf 2214830101) (lf 2214830101)) (node (lf 1116998273120780468) (lf 9150593961442522431532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825364418639) (lf 1103500665089097736) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 7674638249566820237332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 891813892027105312) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 1144013269854748696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6912925767) (lf 9372026952319524274228) (lf 6912925767) (lf 6912925767)) (node (lf 8121016421) (lf 7010429355525432049672) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695879) (lf 123151744958475) (lf 891820490707484740) (lf 1695879)) (node (lf 130304007577771) (lf 8264952078723155656732) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 8634103152771341254720) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017742) (lf 7453277314084833198088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 981883680853491719) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 9371756731943835041836) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 8634103167064992415834) (lf 5973401685) (lf 5973401685)) (node (lf 1121531563521802424) (lf 7453205258689818394636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2080595991) (lf 1080983766396960858) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1103489670777962516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326235) (lf 7969930269934786052116) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9739988966106397196292) (lf 3441003) (lf 8191327234213792120864) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 1008922871206674456) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973270537) (lf 1008906378532274230) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 7305586267904576503816) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 819740903148535836) (lf 999917876880851032) (lf 9731940489)) (node (lf 3154468903) (lf 8633941003393546321948) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 1035944469373567060) (lf 7583965263) (lf 7583965263)) (node (lf 132507124990160) (lf 7305793433487435923464) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48929945346069) (lf 1116991672963498036) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 8486367059599694495788) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 9371999954911015813216) (lf 6510288921) (lf 6510288921)) (node (lf 140204243271902) (lf 936849886958714892) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8191210140627843104918) (lf 1117018061242564708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 8412580087702768582708) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 1103489671851704356) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 828753600967917590) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 7969885235038023893014) (lf 1597573)) (node (lf 864779649745649808) (lf 85767678558232) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294659) (lf 1080962874132316212) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 134704671424600) (lf 1876069) (lf 1876069))) (node (node (lf 10537279629) (lf 3449251) (lf 909828290939273254) (lf 10537279629)) (node (lf 101166882275492) (lf 1080987063388209176) (lf 101166882275492) (lf 101166882275492)) (node (lf 15772278987) (lf 8265096213702441074752) (lf 15772278987) (lf 15772278987)) (node (lf 16175177901) (lf 7305631303900850290696) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 8191264204709729747014) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 9371927859933582409756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 9150639019429028773972) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 14698127515) (lf 1035933476740448320) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651826838) (lf 1116987273641639980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 1103458883646619656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7305631310497920057364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7674584212968361459744) (lf 4630585349)) (node (lf 15235063971) (lf 1080958476085461016) (lf 15235063971) (lf 15235063971)) (node (lf 6778691653) (lf 8486529193584326639668) (lf 6778691653) (lf 6778691653)) (node (lf 127008828350631) (lf 6124949611188743929864) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 85770966892568) (lf 7674737340853250474026) (lf 647215)) (node (lf 15771984035) (lf 8264916049926136627228) (lf 15771984035) (lf 15771984035)) (node (lf 129756332376260) (lf 8412697187890150195264) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735783) (lf 7453232278088559411208) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 1116987273641295883) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 9372062967922403770396) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 1144039658134208598) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114800375) (lf 828744804203675660) (lf 17114800375) (lf 17114800375))) (node (node (lf 86322065875085) (lf 126450683002891) (lf 86322065875085) (lf 86322065875085)) (node (lf 12013887643) (lf 8855464070661142249516) (lf 12013887643) (lf 12013887643)) (node (lf 105785658228184424395685918) (lf 1103472078054785036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 1071957877122252832) (lf 13221798021)) (node (lf 99517413499043) (lf 1116992771199516696) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 8043645207327418089526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991335) (lf 7674512142180183867400) (lf 991335) (lf 991335))) (node (node (lf 7600842271574581133446) (lf 126452897726488) (lf 999906881764573252) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 8855247889082935050268) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 8634112159970596012096) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762097385646) (lf 855785093397463048) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447000599) (lf 1026919680147488820) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 8855473103149164445786) (lf 66526963769431) (lf 66526963769431)) (node (lf 1999084) (lf 7305649320498383061004) (lf 1999084) (lf 1999084))) (node (node (lf 6375596055) (lf 1144034161180262490) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 8043600170231632674868) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690018385) (lf 134702523662358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3244399) (lf 7453250307880231714852) (lf 106507)) (node (lf 10847144912193109417990) (lf 1080980466318344216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436383241) (lf 1116992771199778870) (lf 5436383241) (lf 5436383241)) (node (lf 130307900137643) (lf 8191029983444245594120) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 85770967367708) (lf 7674737351848366751806) (lf 10805715081)) (node (lf 7449468967) (lf 8412670146501176623132) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 8265123246295321624660) (lf 16174948559) (lf 16174948559)) (node (lf 132506990543024) (lf 8191237149027105013768) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143619751945) (lf 981884783385329718) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 9371810775139363586092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007636) (lf 9150621013826612281444) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371))) (node (node (lf 18143888220177) (lf 1080990363735162982) (lf 18143888220177) (lf 18143888220177)) (node (lf 17114325167) (lf 9150449850652492824628) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976446263456) (lf 1103478676869480486) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178801) (lf 6494019608349008805910) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 891813891356016662) (lf 548869)) (node (lf 53330676293657) (lf 1117021358502264843) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8412670159695316156468) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1103512761730449446) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3408241) (lf 7674701308757696561188) (lf 1269899)) (node (lf 8486322024707295297670) (lf 125351037157400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 9371954895824997842998) (lf 5973352457) (lf 5973352457)) (node (lf 1071986469458690250) (lf 6493947543058389352456) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027202705) (lf 1080949681536499740) (lf 8781587032269226901566) (lf 14027202705)) (node (lf 16040468655) (lf 9371900838335818137628) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 8486511196778003169364) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 8781541966586139164680) (lf 679987) (lf 679987))) (node (node (lf 10330573011789929414664) (lf 1035927976698888203) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 8486457131592242069548) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 9372026978707803340900) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8191327228716233981974) (lf 1204363)) (node (lf 1008911880453062800) (lf 1080949679992307736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161584323) (lf 8486484157588052852788) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1103500669249847366) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11611119757) (lf 3219847) (lf 7674737338654227218470) (lf 11611119757)) (node (lf 1400875) (lf 1080989262411497496) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 9150539929242110165056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 981879282806915079) (lf 8781650087062056714310) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 8486529180390187106332) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522515988) (lf 1026940568519524438) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 1286173) (lf 1144019866924613639) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 8855419034664868462636) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 1103475376321282056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 8191102054232423186464) (lf 4630683653)) (node (lf 15235113123) (lf 98961818288152) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 8855473082258443518004) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846534) (lf 7674476113383164837896) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 100064618266648) (lf 7674701315354766327856) (lf 1433745)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 828755799051681800) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136283269) (lf 864790093561856052) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405347) (lf 8043591158634331406380) (lf 3691405347) (lf 3691405347)) (node (lf 65427317907479) (lf 1144042956669141078) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577781943) (lf 6272586616372495335436) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321998758028) (lf 136348770959446) (lf 86321998758028) (lf 86321998758028)) (node (lf 104465551409306) (lf 9150620983040286703660) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202833862863) (lf 1103489670241091596) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 8781505944386189901844) (lf 3490073) (lf 3490073)))) (node (node (node (lf 581639) (lf 3514795) (lf 7674728328156437577760) (lf 581639)) (node (lf 12148056197) (lf 1026926274868150296) (lf 12148056197) (lf 12148056197)) (node (lf 5973270597) (lf 9150449851752004452406) (lf 5973270597) (lf 5973270597)) (node (lf 1621361844068073572) (lf 5903633718300100444168) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 5435957261) (lf 136347495104523) (lf 1071965575314260038) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8855256896282189807644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 9150639008433912496192) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 972878683709308936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 1035926879670681652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319140) (lf 9150404810258172526636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510288981) (lf 9372026973210245202010) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884563640382) (lf 7305676342096147333132) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14966595743) (lf 1117015861950873696) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 8855256909476329340980) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315872) (lf 1103490770692259866) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 7674566193072293806102) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 1071957876451164182) (lf 286739)) (node (lf 106113677910173) (lf 1117024658312331376) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 9150539922645040398388) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 8191246171619522560036) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 1026940568519524376) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 9371972910223507357750) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 7453178234893030866952) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 8191246189211708604484) (lf 1812111379)) (node (lf 12819226791) (lf 1144000075715493916) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 8634103163766457532500) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7969930263337716285448) (lf 2007251) (lf 2007251))) (node (node (lf 10404098780955983101962) (lf 981890277923356679) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 9150666050922397696102) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7969669061156398088212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3162443) (lf 882806692369694746) (lf 1597587)) (node (lf 2886000675) (lf 864785690750451736) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9371927873127721943092) (lf 15235342531) (lf 15235342531)) (node (lf 7449927751) (lf 1103503968992739416) (lf 7449927751) (lf 7449927751))) (node (node (lf 385041) (lf 3408255) (lf 8191327237512327004198) (lf 385041)) (node (lf 90068884478223274941366282) (lf 1117021358502264856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 1026926274868330560) (lf 15906463941) (lf 15906463941)) (node (lf 69826438324303) (lf 8191093033839028895752) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 1026915282369413164) (lf 8781650096957661364312) (lf 46731190542357)) (node (lf 11879686289) (lf 8855473069064303984668) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1080987063388209238) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1053958870097805396) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 8486511174787770613804) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701911) (lf 1103490769484300296) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 6494019607249497178132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 7969786161343779700768) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 1053941275965161496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 9150639001836842729524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 5903624711100845686792) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 9060401176) (lf 882809992917844030) (lf 1695883)) (node (lf 26941055082509) (lf 7822230220953321111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 8781415865796572561416) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 954862082686615563) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 8633886968994110799916) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 8634085152666482901082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 8781343810401557757964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 434221) (lf 9371999926323713490988) (lf 434221) (lf 434221)) (node (lf 1144037465621479630) (lf 1103472078591655956) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244315) (lf 7969885233938512265236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3228009) (lf 7674737335355692335136) (lf 1630343)) (node (lf 125906229502117) (lf 1116998268757737496) (lf 125906229502117) (lf 125906229502117)) (node (lf 663623) (lf 8855392018564662329398) (lf 663623) (lf 663623)) (node (lf 58830516477995) (lf 6493929528659879837704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 774704907143184412) (lf 972891881070067792) (lf 3288604689)) (node (lf 3288719399) (lf 8265006121918684200988) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 9372062987713613070400) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 7305766411889671651336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 819742003734659206) (lf 1116991671687872519) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 8855473106447699329120) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388927) (lf 7305703363693911605260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819095703) (lf 1035953267949748324) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 864790090273521716) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179345) (lf 1103503965234642976) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 7674728322658879438870) (lf 1138821)) (node (lf 123705863938193) (lf 810733698323546136) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115624206496) (lf 1026919677798563892) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 134703329247300) (lf 15772442819) (lf 15772442819))) (node (node (lf 95117487743109) (lf 3375481) (lf 855785095410728998) (lf 95117487743109)) (node (lf 11879620745) (lf 1026943867054456856) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 9150666024534118629430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 828750301493461000) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 810742500255236140) (lf 8191327254005001420868) (lf 10403094675)) (node (lf 35737416622125) (lf 8634058096983858167836) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 120407194837147) (lf 1026926274868150283) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 9372026982006338224234) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 6493974571253223391252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7674737332057157451802) (lf 872488965)) (node (lf 11208532131) (lf 1008900880973791256) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 5682227753418909384712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 9059893259) (lf 936849888971980842) (lf 647179)) (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 14027366541) (lf 1116998268757917760) (lf 14027366541) (lf 14027366541)) (node (lf 140203907735787) (lf 828753600028393480) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 1080958476085461003) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 9371999917527620468764) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 1053967664244621398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523800631) (lf 6051207673089068548108) (lf 8523800631) (lf 8523800631))) (node (node (lf 10477894764999764770828) (lf 125353386082390) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819259563) (lf 9371954890327439704108) (lf 12819259563) (lf 12819259563)) (node (lf 105784551419033653416149022) (lf 1103512759717183496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277077) (lf 855785094202769428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 936849888300892192) (lf 13221601413)) (node (lf 11611185315) (lf 954863182198259736) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768159698950) (lf 9372062981116543303732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843877) (lf 7231790284410349322248) (lf 843877) (lf 843877))) (node (node (lf 1433759) (lf 123154631229464) (lf 909834889216999492) (lf 1433759)) (node (lf 95119232770189) (lf 8412526031313100505116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 7674638242969750470664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830433718291) (lf 981883680853491723) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 8855464095949909688410) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521802424) (lf 7674566187574735667212) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4228112411) (lf 1117012563415990362) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 7084369478396991160372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 1103490770289606676) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522845) (lf 8191291198819703324692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3457387) (lf 828753601907441700) (lf 9731907717)) (node (lf 56628540203047) (lf 1026937269984591896) (lf 56628540203047) (lf 56628540203047)) (node (lf 581641) (lf 1026920777310191670) (lf 581641) (lf 581641)) (node (lf 1630361895557480490) (lf 7453160220494521352200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715085) (lf 864776899422322716) (lf 1071975470918910040) (lf 10805715085)) (node (lf 4228243499) (lf 8855301932278463594524) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 1053958868151484500) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 7453367386077380771848) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143619768329) (lf 1144013270459334708) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437260579116744491030) (lf 8633941012189639344172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769369) (lf 9150666047623862812768) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271870) (lf 7674701295563557027852) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1318945) (lf 1053968763756265483) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8486367063997741006900) (lf 12819292335) (lf 12819292335)) (node (lf 123709958062288) (lf 1103490771363348516) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244331) (lf 7674593214670058078230) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8191246163922941165590) (lf 1138823)) (node (lf 1008894837821505680) (lf 981870486713761816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5033730115) (lf 1116991671688151092) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 1103490773510832196) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611021453) (lf 3473785) (lf 936849888703545382) (lf 11611021453)) (node (lf 96768164659336) (lf 1117015860944044056) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698504387) (lf 8412670166292385923136) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 7453205256490795139080) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 864785695783780396) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 8412724189696705167388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671579283) (lf 1080969472745799744) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 1144008871808516140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 1103463281693196296) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 7674566191972782178324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 828753601639006240) (lf 1409392645)) (node (lf 11476983971) (lf 1116987273641295896) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 8634103146174271488052) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 6272523563778688778248) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 882806693846089776) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 8412490002516081475612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362766885004) (lf 8634058116775067467840) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192058063) (lf 7969741112153366380552) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 6715425585324827770924) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 1080990361923141718) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223348365) (lf 126453166162006) (lf 88521223348365) (lf 88521223348365)) (node (lf 12752142506) (lf 9150611975841031946284) (lf 12752142506) (lf 12752142506)) (node (lf 105785658223678075989245982) (lf 1103473177566429196) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7305766425083811184672) (lf 1105927)) (node (lf 125905692565667) (lf 954868679756480536) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457193447558) (lf 8265006136212335362102) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121098341) (lf 7969660047360073564168) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187857) (lf 126450682494987) (lf 1071964475802632260) (lf 1187857)) (node (lf 130303739076749) (lf 9150395794262824747036) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 8855473088855513284672) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 882806691161735176) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832446984211) (lf 1026919677798285323) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 8264961094718503436332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 9150621008329054142554) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 1026943869403299936) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719620923834398) (lf 8264961099116549947444) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690018337) (lf 1103489670912180246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 6493974572352735019030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3285391) (lf 7010555471708161441828) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1117009263874179096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 729157) (lf 8412697182392592056374) (lf 729157) (lf 729157)) (node (lf 131407411962059) (lf 8781325793804024987656) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 1008892087498440732) (lf 7969885257028256448574) (lf 11879456905)) (node (lf 7449600047) (lf 8486457122796149047324) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 8412697198885266473044) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 7453376393276635529224) (lf 974947) (lf 974947))) (node (node (lf 48930482233365) (lf 1008906381149601846) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503480342) (lf 954857684774584364) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15034163412) (lf 9371981942711529554020) (lf 15034163412) (lf 15034163412)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 1117019159478976523) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 9371810779537410097204) (lf 17114325151) (lf 17114325151)) (node (lf 123709555343520) (lf 134702523793446) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211569) (lf 7674638250666331865110) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb21b3c72706cd1d563908754a277021c89d41a5810e069222fc06f08bd11860378460a5331cfc3a851778e4e45da8b9c42b22e54a5e0289162a26b01b489a52958626486a949c69f0eb908261048074a523078c8f2c06b23c94a3e30b8032a51b04540b5c06b02d5482e075920aa5171a4437e528983c605b6035816c82cf01ac0f18166a3e31a8c17147f5a3e21fd2915c1d700ca0dd49154079809601a403c52878bea088222ec021005e1172942c5f50a114a0e0f385f1043d4a062f8822088c701bc231527f820a142293ec7bd102949ee2f8927983ce175a3b0c7610e9949de34b82e4a45f1adc3bd481990b620623f7d22f0fdd49d638a8778a4e716bc5c84837903620da938c79d0f9722943e5526f89c61302936c07d01ca0b3c020808e8f0b004c3c287eea4d7021c0f69260a4d300bc00c844ea4cf078c06e526580a245423d6c30d0dbd09ee032827a817f1eb405f5263820e137c06e5261820e497e27080dca4bb480c049525b864e037292cc32901b91ede43f87b6a4af020490952558f9a2082920c4212481474e8e980bea3af0bd48eb5253820e4942418c8a710614946044830101b90cde19b80dca49f040c10f51eb817e47ac0b144a78116129a926c06d06060372924c1d700fe4922127c24f07920c6a925c37523c5492608983752425491e3cb87f6a48b141406e47b18f6202fa1f1c76307c5490e030817702c5490633684968f4f1e9c05f51d98676105a454d1d904f52236454888d0e1145be02c916ea47b018491e523f8f2e200291ec03b00e948ee0bb80e905de478a91cc06123a948de203831ea3c701848fb885b0fde09e4007800523c547de030879b0f8247da8e9d1d304f9205e43f8816a46b1ef43e751e7802602fc8f3877e8ff7216c3fd523381b61422918c06b03e205a2414c81b105148be42d87d2a407480c05f47a98f5202fa8f4c0bf23d2063a104d215041148b63cb87a0a457044c0b052298a2216ac2c842ad81020ab2904c7fb10b61e9216dc08501f20b6c904478590b61e12913c50f0ae2473a3c6c78d10814896457884f9152213a44dc89d11351ebe3d780bea447212c43388b4907722a441d52218432105a90fc7350b5e1da290ec419037f03dc0df48ab915a22ac8e347b38f66229c3ca521b89c60372900c0f52401486620680fd04391fce45287f2a42f08bc31b827e8fd722543f552158fba1e5e44a8796a4170194905521380c602fc8f58164a42304142fa8224a41f1094262520d8fea47c418e520b807201d23cfc8a70f3d1ff63fe831ca41301540545207914e1fd28e9d1d30fd5481610c8418a3fb01948fe52038f4e22943ce5201810a012c0544ac195822b641268b26a3ff1aa45e247ab8f5602fa411c895104547f6117827aa3f710842a28456a3f301348b151f780ea000c0b051f5811e0c6c8f9c79f23e3229c3ff51ef811647b626e80dc9007200c05f47bd912a1ef28f5c7bd23a722543d548038f5a45e40b047878f0e200a0dfc085037e474a3dcc8a50f71475603a80bf23aa1e4a3e8c87f0fa11f9e45287e68f9b229c3e651e98f9a479e45387a8a3cb04540b347bf8f7e21fc3f651e382c201d48f0c7b9114a1e4a8efc8a70f6545c60459170a3bb1e1c3f751db915e21ce4548872a3b31fbc05f87870f5d475e11782788ffb02fc3fe91d5914a1e9a8e9c053015101e607a8078a3a313c425e481184d2460a3c7c6bd0eed090e3c7881084830904121871ea39f149c8e6c8410e9a1e363c688a08f231e4445551cb8402179a8e4c09d0989471e3958768901322a440451c58e4e47123c8c791112e1d328e2c34b06d1470e06d85d6a3831d0439083a90ea91d4e39087528ea31c843a851bf8e561d328dec23b006546ee2f3850d10c646e641e8526a36f1cdc3b4480b915a202a8dac5690e9946ce5a583d1157d46c60ae837a911f223c384483d913a20f28d7c73d0eed1f1e3c687c6a35b20e4426c8ad109946ae42688ad112d46a610c85fe8f171e2c407837aa34f1c24428889d111d46962a491a3907221164568844a3430f041e18359057d0cfe19f832b01b9467e04e821703894676123830d057d466e10a809d0389466639d855f232f05742a551958e1a1d728c9c309057d464644d889d10c5463e2aa918d8a1a14928c5c3c1078a022411c830b057d46262759164a30f0fac1e051858116139421584a6a3071c9c1d68366a3034604787846f1e05460624284731e0145fe18e917d8fce22943fe4813914a204a22dc06f08b545ee412917990fe1efa8bbc34d06cd45d606780d5006508ee11d823d0e3d45ce03784e508b545c627384a6a2df0d940a4516d8d361a8c5de516b81fa078c10e51698dea1bf4183916789de03728b2c1e70ba11d5e39f87568bd316b42f4516381fa4586034807890af229442b4227822a052a110c227018a08823acc7210eb1457e2f984e10a11457618386dca2b71c9c134862aa2b3137c2e9c06f084611722e7c5d301b2173a8abc4df0a1145560f385f309c217528a9c06909be11728a8c069020201e28a7c4df08b5453639885770e99452e387875c90d322a443451498e1e451e351875ca28b190c89a51438ece450644b913f915a22aa89ec72f0aca1d3289dc125034944e6398874ca26f145428b8032a26b08fc1848286a26716ac898c5110b1d) (ReplayFast.packedGroup 6 0x167c251849b13f61b64189877926731c2c9ae4679a666278c2e187150ef21dd418986790946126c36c4679a666278c2e187150ef21dd418986a50a1619e44d6808301024d7c4fb86d90cea138c43a85f7107a15442928437267212f29afc70f248119e64fd87250cf24d7639e89ff0eba1a7c9adc65f13d919e699989e30b86144c2cf87250ef21dd418984e90db219e43ae535980fe020c2ca851113794d5e4e8931f13594d5615b8688a6674ccc03f808326aa27dc3ae87270e4a1c443918965135a27b41e883c92676240c4cd8879230e21540ce931f13a14d569999353a6821d74393871112ca0f3c4989351856e0efa9a0c75d0e4e25941e49340a69f0f4c1e8893112ca0adc9a6c34d077d4d2e19a86f8a6674ccc9a4c69b13f54d1e11c82bea68b1a5434f89f726874cec4f6534187d6266a99fc3ad22ed4cf634b893107960f3c4cd8965069a0fac3bb867b077d4cee041808126454cce370933326731a8c34a893107960f3c4cd8965069a0fac3bc8777077e0c3427786d8a66f226c43a5335865a104a999d32f137a1cf44ff87290e2e01fc999899b230e4cd44e8819d12060f4c3518930a66b15749965333937a1cf44ff855d0e8a261c38b8715010644e444c884f226627441e68903266306742d0877107814cbe385875ca65b48a4995c8512653226c3a6532789c2141c06e53218106020435286b726414c9604180810d321a444f689f72647181433b53218cea27da98fc50f0b29209e0328827104647743d5800b04f54c7604280f701b9483e90784a6a5d704149754f7181da03840758f70a27713ac0f0913b0b32085c2e8531b83ce041492f517b80c61514441917b02c94c660d9808ea62f0bc420383dca62b1844343531385e2101c3d7881907b93d569898e9f01c23d52989c0e901c63912988c6a3098544ee2cc913aa557032406392ab261f184436d530d880e0744104530b83b60dd40b052c38d264b0a157c2c3045a0aba984c1e504490e260b58389229d4c1e0f78168a60b1bc4284528f8c324a3a894c5890ba1447627085d6a233447426684d72231447689484cb223918e631c863f0e3d4c0e31684608ddf1bbc1a053018e4a1d7296ac1d925a94bfe1828340a5fb079410e438987020e24217c42f085a1c7a8f4c08105ee47a2915c37524561efc13c516b838e45aa97dc6c30ee94be61a58366a5ef108c8a747098e12090c1bd52f58d2a1a32979c60b0c454bc634892ef8d6e1a2a933c06b24cd1bce379875ca5db038401b8074a5d717cc11152e98226063a973c69b0eb94b960eb818ea5c710041a983c4a5c31a7417352df87d2037296ec30503e649828b3c1f322cd4b6e07f9160a5b31b7436d86110d194b5e35c80dca5ab135c44e529583de01ac94a52d382d24b46017845aa59f082c966c0910f3e1f6a965c429089d4ade27792b6a59313ac23152c785de18c437286b0a2cf0c4c8b352c589d61182961c60b0d191ed63da87a0a583184432652bf8d221a3295ec11502d1485690a820aa577108c95cc4eb08b54ade3b992aa9ef718cc7bd52b5889e1a7c26052b382c645e43c152b18846116a957c7210eb945fe17786310dca45fc13d52ad8a8a0592955c3130db94aa60168272a54f04ec12c80328f6f1edc3c152a5870a4a8e0f7816ca5431dcc2ec42df85be1d7211dc23b04e54a7e25d875ca53b1c9c39083b4a4c7013c8b0506d899641b292ec4df08c549260f791e4a4870c4c906c4ed01b90abe176920d055d490634a875ca4771dcc1898400a46f00b408f836904e5485e4258806a3f71e5c03a51f58846113a8e9d24700e910a621484270e3d22b628c85a4915321942f2439d8fd2481c1584395872a1c5c1ce48a780fa47d2452c07d24b9227603288a8912b01948e94893809a4582448c2f1246d223e041924091170bec924488980ce485a441c4d323f52206037926290ff073c921486f839e48ea03ac06100e9063e03f818e84f3019413c409380fa024a04ac07d01290abe04082ae832301fc0c8419380fe064a047c07d011d1256041849488af019c22b427f80ca09fa13ec06504f90596031816482c7018c0b1416180c60582249c0830925024603e80908563020415844978106125a435c89d111d212644e8848901f227440747c5913a1f12433c89d10d51e0644a8780905f225443747e3912a1f8a3dac8950f691e9e45287a68efb22943be481f914a20ba3ebc81f0fad1f2640f87c890cb219c432485590ce2152425c86710952106433884090ef222443b482d911220b2436c88910d91e2645687889037206c4414871903621c242ec81b10b9216e42d88808fcb216c3f2434990fe0d223efc87f0fbd1dfe453877e8fc3229c3f0470991261c22403c8910e111e2644587088693201c1a440138f12004a3c1c78300251e063c080128eff1dfc009477d8efa004a104c0e900c2082294dc1d705ee0f728ebc06523ad48660f29218a33b02248ce51938112464a8c4c5f1231145b634f916c8eaf1c843ab514f80de453a8abc10122ad457e082915e8c4b1c8c312436b8e4e0daa8a2c06d22890a1e0368286857f022415f45398e4a14e20b7c06b02dd02a604280a882d301ac0b446238e46188a315c7230c55189e39186268c531c8c314453d8e4a14f229bc7250a6d14ee392853a86d31c9c1b4436d8e4e)) (q (ReplayFast.packedGroup 6 0x1f5c45983cd07a60f444cd893112ca0ebc1a6917706d204a40db81f7082a10641ea83e505ba0cd44c3825d13f61cdc4fb86a90ecd09be9a28595120636ec4ff83cd07a60f4412e899b126225944fb83af069a4cec1b3826f13d909762ca89031b7627fc45d807b079a0f4c1e8899b126225941d7934f069a0adc1b4836707d20f1402c825d022e00cc0d28617094a1a322cac595115a27446dd89ff0b2e280c03f80830aa24c944cd89ad13c616b42c9885110aa213c42488b510c2179c0fb89bd11be144490f919907aa261c1d48414935b36ec4ff88ad13a24c944cd85510b2e280c03f8083043215ec46f89bd135a1cd42d9931f26d2215409988b512ca1da41d7935787aa1052992c5511b7627fc2cb8a0300fe020c99289e30af6237c4de89ad0e6a14342d9931f26d2214442a8133109222d44b2854b0ed205540ae83d5130e1d041a983a507314c962cb8a030aa201fc04185ad0b26213c43085e7040e237a456cdbb13fe1c84456875ca3830c2c20048ad8d4622b28c7c5130a6d22b68c78dbb13fe22ec03d893107960f3c4cd8965075e04ec0a0819d069a45dc1e28239231619f44568032a31f36ec4ff8721231e1d727edc72125cd3796348875c9bc710ac2314595a6ae37944f185951b7627fc03f83d307960f3c9928903133625944d6813b2382378c2b388df130e27440ce89bd02d605747ed4de59b7627fc45d807b1bca24c41e983cb079e240c4cd896504320ebc2ff85f908324b7420a537d8e42451a9abc9311bcb1a8c6f24de380fe020c6f1931ea6931a6437e532587a60f3c481814512c916566dd89ff0e421d742ca89ad010601fc992931f13a2463e351918ea64b16546f189aca31f4dfc4984de390a621dc6f1843d26fa27b26f2cdbb255e27fa6f1c851107a463c4de45959bc627442cb8a030a72142c2ca89bd10a21cd42d988491bca152c38a8dbb13fe1d546dd89ff11be05741d589869bcb158c46f4de38a2614e26ddcdbb11324d226ddd38b13da21cc6dd933b13ed36ee439938f264a213c03f80831bc6278c3ae870f0e4a36ec9ab4de390e64e3c992884f1bca165c501807f0106164c4e8937f1262378c3ae5391869a0f126f1c07f01021c9c4b283d112060adc0ce8de2a71f4e2c4f6865f13f54e36289853aa7174d2444c887326fb4e242cb8a030106020434c869326fa27ea9c4c7230eb94e1e137836aa7030d341b54f4d814e3d329bfc3cb079e0f4c4cd896512060d340ce8369038610341e053758d4a1d929b1c33b0ded4d262cb8a030e564d243a6535b90ee19da9a4c5611379464622386289bcb46446f289d102521d743929348a32346444fd935b12620f4c1e7890326c625929adc6a126b54d8e6f289d1025205149a4c9ad11be15c49b451919bca274403f8083264a1a7443c893110aa0f4c1e7931f270137966f29363269137969bf919113c61d746ddc8bb00f601fc03e872712ca0f241e883cf1336240c4989375033a37942d08dbb07d20f9c2e0809b01b94e16393875ca7070adc1e25363a6fe165c501872b0106020434a89f70d5219d443b88b30eca16a42d0865f13da1a849b18930a703240c4b2814513594dfe094859714061cac2858513135a26f42ab91cea6fb27dc33ac6a90ce94de63058686a6eb0f540ce83c126a71c443ae533d843210528c8d191135a15a4094933d02524d4c8c889ad0ad24dd49b489d1010602042f285a926f2226441d88730a4e1c1433b89f726f7128c2cf53798b2e280c8c889ad26ef15a48df53758b2e280c2858527137a4dce41d85af26e146469a9859714064644289859513a226f442785ad0aba4dc643085e4a32346449b889030402237a9b8d3530b2e280c39588df0aee1d3445088650bca16a42d689d126db06742d05191a6a6165c501872b11be15dc2f691910e994d4e9a9855d13794d4e2cb8a0326a64db29b7c60f00654db6278859714061cac3a68899112e21cc89f87650d4a1b8c4fd93250de9164e2d685928b2b01fc041850b0a2616529b4c07f01064c7c28791b9a37221429b3c6970eb94d6619d8418a6a716bc4de534391321d329a0c72325254cf643088631076226c29387010e994ce610385eca667050c29d53218c1e18340194f698ad2149c2928129086e3d360e484c503ee13c42f646798a26167a2cbc59710a621dc33c93530eba27dc39193428cf319e44fd859710a621dc34f89ed267627dc99c933c8cf319e47a64337864a0cda7a6c59710a621dc992932f0b2e214c43b932526821dda79ad32f0ee919e62cb885310ee4c822cbc07f01064d6428585970b2b16544e845978cf24ccc4f1859726b21c543ba86c30d8a1de445d807b00fe020c03e80810a32146c23189bd1ed214042fd81e5263a3d347a4854502d23cd27b4c7150eea1b0c36287790b3a07ac06e8507077617ec98e8f68a6b301fc0419367135a4c7c4e89369120619e499989e30b2e22ec03d85a1032e4db43ba870b26b14db636286c301ba4d9428385faa6d71b1406e5369a6b21c9c1e88964a6cf1c949ac5365842e084406e53598cf24ccc4f185970eba4d6434e89d1126216849b1c3d3033a240a9b0c89b22714d7e0a2836a8b2f01fc04185a90b8627444de85110b2d19e69ac867913a14d7613483668cf34ccc4f185c313f619e499c87748cf34ccc4f185c30cf2) (q (ReplayFast.packedGroup 6 0x25fe45487688bd71ecc2a888d311d225fc4c288c713321d4c38b88cf0bd60f544ca45eb91a6034406183c1082a06340fb821f0bd6067443088d1109e48a24ccc8c711a61ecc474855111920f5c4cad1b7115322a445a49858e821d4a4bfc74f076250dca4747b38e7a51fc1d894370f66523a4b1c19d03851ece4b187b328fe0eac39e943712f225fc103873d01aa030c037806b00d226cc0ae8e791cea142422a948913c125fe39e947f286e0eac4b189790f6625fc4cc806f00d601a44c6815d290925fe39e943728fa52244ca8661133d25e64bf820712f1258e3d980d101861cf4a3f9437044a0eac06a806f00da01a47498ea11d3a18cc4b18985291214224b1c73d28fe03440619437044a1ecc0348ea500de3a740368e930c6601ac73383b106ea3a643b9864f12c55246a3991988f671ecc2bf548f9192230e1e488c2a91b05dc0be8f8c92c726641e489628f67030c39e947f286e0eac39080d50f664b9c284548b9366081c4c6548980de01b435e864e8f67147c06880c3044a01bc03584770906406c837910b01d205dc29a88d31192231c4678fcd0406057c01c81390f6601d2a43d47d089d521622a8e74a9072374a3e88d8a8830fac20b48bda88222f2a40c8dd08aa233aa3fc73d0ea551e6a3c8ee4a8fb01bc036947b8c121932a3cc46b21b151de4469370a8eb1794a39c84510bd468e286947323464662a39c13311594c5e0e89316a8e30bbc44e546f86a60f02a36c1e902d151ae115946985fa09eaa33c537029d51962768462a8c71b243088646a8c3032406387730dbd517e08781af032151763a287768fa70b1c3e9818f0006003c90447d38fa61f443fd87a3055a0014047545b8b16064a1f1c1df05fe0f8a904c2ed241151660ea811302c9515e03181dd0f5d515607b81bb0151514e17a827ea8a30c0c169823f057d513e3939146a89b086c28185faa897140ca24d3650bf5511e1d38414a88b05a41cf5443a8865114511813315f95116096813514ed510e5258ad7025e301a45ec8bd119a04d44615441a88223c409988faa88304bc096894ca87f1af4a1ec7430ee950ee3a083ab0ea950e63a283f10ef126b60f2934e8e0b16b44d687050e0219c48ed8764935b16b44d694308a431c142908620a86f0ecc3a954358946130aa19c351027e0daaa18c5ad0b1d50be35180a705c950b686f8eeb08d6439aa15c46b213550a6849909d0cda4292a13c839108a152aa12c5ab28314ad604580850056005c95a84bea847033c066808b01121c4c39f873d281d508609793fa8f1f1d0c3c7541f8252149aa0ec08b010e168aa0dc73f0ea550660ae900ca82f44fc3b352ef8d224bbaa0ac80710821492a09c8452331504619d86fca81f1a3434786910db924960ae8924a8171a6ca05540d84ca0b82a03c08501120cd49f8507f810a021ca0346b38d66216c3d74f6d85960b0c7b64f5b9eb60b1c83f540b8116021428084c0a813022c04385c30b45501e10c81c4a80b1c6c1b554038e62489aa00c56b27ff143c29353f58116021c9fa53fd8e7646c29fdc50d0ab2149a9fcc73b02ba1564097854b2346149a9fbc085010e07129fac5130b494fce2d48590a7e31a7417253ef811202149f752ef8116022497753ef865a0b92121c73104851e2e3c588b084870dec3a6824311454fb62d68590a523021404381c52522071a9f5c5ad0d5243e29f4c86b11613d660d78f58a7cf0914123871ea7cb1c7c12383c4a7c744cc2ae85ab27c3213c43085e6a7bf020417687ae8efb0194115877ca7bb1354210863708ad4f6e08991eaa7b3020c26987a6a22f0bec0ef87aa9c7303940778e38a0d341a42ee85e320d541a688b85e120d14f5e3998766a7ab040c9e9c1e501b94f46257875ca79f040c0f380dca79b13b423053cb8822103486253c9805e378c89b814a99ab0f2c66a53c799a60f2c5dc53c597820f2c66d53c399da0f2c5e953c1977a4efe1e58cd6a77b33ac9ddc3cb17a122ae4558896a7732f349dbc3cb19cd4ed62878590a7672f549d8c3cb19dd4ebe9d08cc2a75b2e349d5c3cb194d4ea63028620a74f017496553a5a69e037404383c4a747328c1e58b88a7430f2c5d4539f9e5e05ec78a4703a44a16421bfc10501ee3cb21bbc3770e060dfa9cec2c305594e6e33682aea73300dc04853978b16124a904c2c724114e5602c814ea413023c90482aca5d3075497449fb808227ea9c9c91f271f0f2448b538ba3f61e82916d22d011d4dfe070803725d6069c048534f81120c2c06e5345821a044c78b4e7f9cfe19b473b51eb80c647aa99dc10d035e48d60ea818f246a058a923d24705594c9616391f3845e0ab28ddc05d0065378e30987470e3d36ee06480c70ee61b6a501c3330d4627fe04f82e48feb0bb418d87f5055927ee167809313ef47cc18e49ed83d204740b749e389ca378a4e8c741074a1d524dec67307aa0a9c1df49ad90aa22d442988770d5219c44cdc6ff0ec9261e1dc92e292cb0f941a983be9263029c0e448df91be1062481d13f0ec9237e96e85fe9177154c8dd48ad8a1a154c29345958a1a165243dc5530b5e487c3ebc5e70b2f219445a45958aa6487c293883d11610b76196841884df0ec41b4425d87661d620a9c26106cd05360a98019029906de03e807f0b2e280c6dd89ff0b2a240c137887b10ee) (ReplayFast.packedGroup 6 0x1bca6e400381d60bbc3d391eb0f26000c03a54e78a82233aa72c06f00d211dc8c054e38a8a270c33289c4a9c3120c245910ca9bf537ca66c4772999537e0378069230152de3518340846752dc23b8232a9b308bc44e4233846652dc0378979046652dc03794d929bb389c241864f2219536e318946aa3fb0bd48fe54d9891652daa66c06f12f1530e0ed924aa96f08cc0378069296e4602a5ec69d0eb952de11994b180de01a484494b129673c0c2348efaa96342240378069295f11cc23f8ef4a11312d47f5c75d1357009400a87250e46113a327c4b50eb908ce4d5823300de01a401280150c9e3fac2f78f0508d24222847c535211d4226a578efc9fd708cc32790891fd5443ea58875ca11f52f429a94b0a1170674a37508980d2009400a846f08d252bc77c4feb8c9e08cc0378069004a0054780847b295e3bd2327c4830c9d2786255875c8c9f26ac3278233211e17bc0378025002a2784a5794a521b1278611989ab0c9e423c2f785f1221e27847f5853500de122423b910a9fd703a4037806b004200540a7814b0e4e0d940d3875d2962422c23890151fd64222845c0e900d6405c8458feb839e3faaa58c025002a1a7c227510f80de009400a94af20ca11c4833508f804a0054847910f08e252bc835d1150bea41aa887c06f004a005488794af8a6a52c2847c9e100de01ac010801501d211dc88790e5203e14d40e7814f02960d940d38feb211d3f3e01280151f9d3fae90a923c93c3009400a89e10a6a3f3e9a0844e93c301bc03589e108e2443c80a85f1298527864f09115202e17c40bb906693c317bc2fa901902ee41aa4d5d4af1355277e2348ede935726ac23b864f0bd6279c4ef865d13c1277e06a80d1018601bc03489b31fd6175ca448509230126ae32785eb13ce01bc03489df1f9e26ac2b694b31e06120c8864fcfa95e277c06a80d100de3f3c89294b70a6d277e32785eb13ce08cc4ef8025002a52c6227869f2979277e223866313bd3f3e32785eb1f9e279a4acc8ff07a225624bcc4890916447a119c23300de01a472c897909123f327e8c83b0a5925e6327823312f13f3e2b089b292f301a40378e591fa2035406880c309163f3c2f785eb13ce142432e94cd13c108ce23b80691cc208cc2f58ffb0b0a397a119c06900d63934a588e4f29ae397c2f789791cb908c611982310f11535e0bc94c98a86233aa58c5f10be6397c2368e5c8c9f01a42ed94bb0c9e52c472e947d00d2367c3ae54b1a992176c2f5864f297601bc03494b11e0251f4a6b8f02a993176ca6454b18c9e52c2a6ac6090c4952c6a58947d0bd65354a6bd3010b0d5356034875d08e636d2a5ec021002a4e140a754b1a97617ac03494b1297a3c3aa58c069297617aca5894d388d23be2a68c8310fd1533e17d924a8c9f193ca5d806f08ee122c24194cf1c4e521488f54cf8bd601bca588e1f290a442a327c4770c9d5336a4485d68c9f52ec0378fcd1bae5212325c64f0e26192aa65c0d101860892a64c5eb2979531e802817720a55316241847721a94e2e37982a2a0534e2c04847b583661ed27a4cf49205206bc7a94f49836606a47a454bb891252eaa61c17720c95306037806b1fca05cc7ce54bf8e561d92a5dc5eb297652f62b9855b138952ee037846f00d252bc78154b98d46029c26254b78a261742a5ac22b28e152ce2f5857ca96314d42c354898e865222a57c5eb0b0952862108492a7b707549ed549f82e2179aa45c0131052115a3dac0910f6a04e2a13d4a51dc13a4e037806908de3b824bcc06f00d211bc72c48c987562612461c73b0a1a509c29445eb81a2528406188c3044a17aca4f8e930ea61224464948b132a05741d58978932b01bc035806908de39d2464c06f00d211bc74e48c3932a528446483b1118552b634c8622a9570cd420c54a9828a529e1a68368a94b11c423e90d4a9471d041d48752a9430ecc4ca549f80de01a4a4ec46f09123c124cac5eb0ea63a4c2378994a933057481348c7826614b213bd23d0f2609dc3d345eb918e3a4c2f58750a91f0f541cf4ffb9ff6158c2ba89b29ff7234c2ad88ce9d270354068948e918f52641d985eb00da3fec857806b204e3a4c7f5949901a60344061822520ea05dc1d588c706ea4424200949b8e7a1d427fdc5eb1d263fec7f5806b00de11d480f4ffb9d2617ac7f5817b0ab6234a7f5c06f00d601a47898e7d0a863c12749c5eb293201a44d98ffb1fd63c4c749898d119e03440618069040e08947524e9380d601a473e83a9119e25ec0bc8e93081a3a927f5d49907663faa987c64d261e193a7f5c9b3131a526c46780d1018601ac10382251fd5526e2f5898d136603440618225119e081c0bd90749ff701ac0368069215e3b047fd817b119d52662f5806929323ba42f5949900de43d423a90e4a93303540688755291f1cf42eb47b39dce05e473845eb8f66523c2f5549782e239c27cccf9902ee05f47c34f999f3205cc7f0549584fe1efc0b254939cf205c472e548f81aa03442eb4ef382e640222f5c0d10186523c74c85eb00d21c8477994851e213bce779806f02ee11dc838548f8e4243c4a42d47d0eb9416e0bb905aa8fb0354061869b0a113bce037806b08ee407a74cc3b304493a4e03580691cfa0dd4779499f9dd240340b98fbe93330ec40a749039206217a4cac06f21c9)))) (q (q (ReplayFast.packedGroup 6 0x410411782f501c2474c156451f846601bc03581391fca043403690410252056ca60920b05de1e4c3f987b92616417c28f879b1ea63d241dd932520911e6e119815b027201bc28f81a702525304036904124161e6c3c382ef01d6030c00a80a905820f3418d47b58912120c83784b720c9147e0378129298201b4820920b0f2a1e7c0758039091241bc28f848320c9147e03784b701223d4a27ac489203504e64168138891b176c27a41398f6a12340ad823300d601bc80d81cf021a05f4074803929be01d490a87950bb6477c09c851f0afd1ed6246815b046605f407480c300de01b40358015034e06cc0d4882d214e406c7be9037039e02a416087b505b60b4c84690bd247a08ac17a92468f6b01ac037901b00da429c86487b52416492c3c990fd0fe60eec8f990bc905b12240ad47b580de0bbc17d82f5218a0eec85946ef89ea23fa2dec1cf01d24852246c48d039e056c119806b00de05f407480390906405403a84b70f2a3d043cf84f2891b056c119817d01d200e4246947d0b7a1bbc3ae4761807247ea377c12900de01ac39189ab1bc2387c6e481c9021a06cc3da843d120116f6a3e806f096e1d7439287211c3e12042be8e26891b056c119817d01d200e424691fb0fb912362ed815b046605f4074820b00de08cc0ad848d036616f425a84831ef116f60378dc90eb912360d481a700de034401084b7091a06942de8e1f29fd16f6256806f090253fc3878e270bde167a246c06f1bce53fa0adc06f00d208cc0358daf1dc239d4086815b091a3a740b881cf02c61ef43ee89990b7a3c0437780e32a011bbe2ed806900de01ac73a81cf02e236bc10581b32a0116f62ed806900de01ac73a81cf021a05c40b187bd0fba36bc061801501e2082c0d381b31c86451c05444f58bc252ea279c1b301c60242246c06f00d21234781806b1cea04346d785bd09e6521478044f3a99601a4037806b1cea103477781db00da3aec2088ed305de0dd437780f309e6484c445807d1d1a06ec72144f380d201bc6d784f309ea4b9c4f245bd80d201bc0358e75021a123478186ef0bb608642fa85f11e023c143b088b9138a16f476986630cba19944db89bb13860a54415c609102f1a6c31245bd80d201bc0358e7503ba13340368ebb01a6034402f82ef01e6484c3d8836f06ea217477785bd0ebe1002377c06d00de01a475d806b1cea03440619283043a087c7828411081a17d40ee8ed31dde3c0417780f306ea133445c9212891b01a4037806b1cea05d4467415b80d201bc2468f0102b61214781415b80d201bc2468f01133208cc0358e75021a3b846d7882b02ba05c40ad8e9d0be23c143ae86a3099a01b403780691d76034c061882d102e0bbc17d82fd1da64f2c3778f06902f227c036806f00d23aec069805f004602fc3d587d1102e1fac8eb8ec9057e19f433d8eff1e0e516c1f18e8d07763bba44fc0d300de01a4011808101063b2477f867d057d20b606980c300de01a40798ed30d3610441a0476180d201bc6d7857b0ec120ae2468999105615ec034806f1b5e1d74472869b0cca238a415c06900de36bc3b0d10f1d71151e0d992ce891b2664034806f00d639d4119812921123a740b888cd0bde3c142a3806900de17bc782855109e23b8424688e50e9e1404471865b0cc2520a246c06f00da53b432e8665086e2374471848d0c965224415882d0d4a23a489f889f0ec21d9a466c06900de3c0c2b0855511ca2334a7cc75129631c5429c508980d201bc0358e750be617d478285411e053fee3118e998e3214ea4ccc06900de08cc770806900de01ac73a80d101863fec78185850bd6266478090891d323a72844c1712961266603780691b5e5212119c99904664224a7c9484914b01bc03488a4a11342244cc8eb89deb119474e4eb980de01a44d9d4d31d723bd2119c999211226cc03780690466277c77a8e9d0bea3ae623d8f0093bf01a42348e9b0bea534a119c999211201bc0348233114b277c77042339d722664844823329f253f403780691dea5414721804301c6074c0fb85a9114a17eaa82c1f70b52540ea7f85faaa03390ca7fc4b90eb922963ae80d300de01a402f80230d461a5425582bf1dfe3b2426982f5114a0b1c1658ed3052a3aaaa7ec9b32112266411981f71d7216a4037806d29fa17eca7f857b29ee18cc2a289bb138a192c33286ed138553fe844899900d253fc2348e56a9ff26cc0108015029e0ec42c154fd933253e43ae54fb80d601a473984651cf1534e23794d2a9f301a401080150e4e1c940a78d9ea9ef01ac03494f588d239ca75cc999211201bc03680691d7611a475c499989062662a79c37510dd48560bb921500e953c61678092a9df17d4a3e499988ee422403789991f9312248854999a11211dc4cc947d00de387c3ae499980de422423b90d513663f240359015004200542fa906502ee53b4472857b133153b632e86650cc6237447188d90d321824311508f8a8a233a844c9b3211e53b4844847700d226ac3278e5ca9db11bc84454dda5ce270a844c06f00d24224a6e94eb9f9a53a62448e58a9bb423c4d954cd8e5e1d32a58c5e111a526ce11994b1299a539403780690b5201ac7808f031cea17742a085f7136552c6a588477296201bc03594dd29cf122c80e54dda96201bca73817b29b9539ea58823329ce) (ReplayFast.packedGroup 6 0xeec20b81e1043d1e6e39081a104461e6c29185e11c55148e2a88ded0bba178c83485231f4537b684691150bbe419a2f0cded0bc238ba846c5231fae177c7cf48f191e20f344a347d385e21f4a844c267254d417e0eb91e8a093045491b48a781ca229a45bc0e3116d3db607292089eb73db47ad503780ca445a815c1dd22f5407617d922aa037040444950198e360f0244fc697113d405602094f0a00b11dca7047058d521c127f5c1d928b53f9618293d49f9f14349fc4fc9822648d27bfc03f263122460778890911f1344447488985f22222441c0671105234e26488d2917b07b445e47fb83da1fea279c03f09e53de60f181689eb30474a364e3981d638e27a5c3d7236d3d060f9923a9e7f079c9754f0b8d264de2781c68123393bce02a82729ddf06742d14ebf833a3ae62d08e938e3a0f124e2c4ef061a0372496c92d138924761e483cf123939c638b83be9c9327943c6c78d2279379e10c85fa9bc306744714ddd8e2e461a496c69f1bba1a8c1e7892c9bbb1984351869b126f0f3c49b4d7d86a60e5a4f2c13327f5277e9959132938b271434d896a938b198434f895e93874cdc3a649bb8e3619324d5c60b0d2618924d4c34d07812666274830d0d061b624cac22f28a525e61e883d316a503460688f59205523fe330865b0cca35f2474c8e923010b461e282d1231523a623b8978919b00dc46648e584560bec13c48e38a26168246ec71f0852236630a803291a7107c24948d1847e464a466c0e1245a01d245ec4e70b361752452c6950c2e128434346d7846e0a1a36ac6d501b61b5a44fc2b705c51bbe02b80a88a8f01fc08981d523cd13d62ac855f0aca342a119c05122c104e631b9468802b04e400a823308ee01ac03484731cf508ce0358069002a04e411984771b42399c44f88bc846704e423b8233002a01ac03485471c6a06cc0fb84f5025207243778e7928fa01a40358da10eb9151e034801500d6368409c8547253e22922a3c06900d612dca7a44f5802a04e411984f5119a11ac46880390bde17d42ed806b0eba53fc25a8fe320323cfc074817d03a6151a468c06b1356377a466c4f500d601a400a81391b421d7425a94f689eb01ac034801509ea22f64ca8e788fc71e843f18250914b01aca7d846b08e2405a00ac13908ee005202fc5f509190056119813900be0054452817113be1614034872129a6227c2348e9a914b017c09c88a511a61612452c01500be04e403494d3119e17bc2a284691df91d862878524802b229402f81390466233400a81731f9e1d840348feb0d3612d475085850be2538c7884761935615ec2f58545088e26dc33094dc802b017c09c88bd002a15ec46940158ec2017c45e874f0272009400a88d0919b017c46685db0b0a23342ed823302e204e4469d08f0bd52336119817100be1d8409c8025002a234c466874f0af62346a439480919b08cc0b888bd80be23942c184470cc6236245cc7910ec922de01f8546914b11bc09c482d8bde44a23fdc59b03491e6e392857c8f03073c07791ea891b1c94390857c88a71f0440c931684eb0ab43fd93de80bf13d402f40d1836606a47a5405f8466017c09c81752991017e09c80d100be114c467405f81a201a411987811d4601b475f813900be12342348efb095212dc7858e49084209d2246c0691d463c3c24685ff11a51e0609c94e501a201a46da8139290a01a42f9908f1e2503460348db50ec204e4119812901a2030c0b88ea30f023bec2328f0f0f3608942f9853d1e2615144d4843d252626da3cdc129290a14f445c4781827253940348db50c9d1d86119876100d204e403587811ce237742358471200a193c779478184661d840b988a500d21d8411981731b56193c7728761046605cc749476189ea01a43b08e931dc91d8603484f500da36ac06a80c30ec24e2c2844275807e01f408681cf09e6038c3d0879d0f7a1e043d3827502c11d863b084f5027201a42fa85f31dce3ba429f88ce8ec301a403584f51ce204e474b94d7119e3b9c2a285ef1dd113d623b8138882343e4876866d2175056e0ee854502c504e6037815b027253140ad806f02723864244864f21c104e609c815b00de104427a87610916432a3b0c4f50ec204e4119815b0f3620b2166c2cd04a11e6e037879a905b22dc0378979119a12a4245817301d60344037806d00be42a4416911b05de482c20687930f2a1e7c9bf88bd224923362458f7e917b07749ec48b780de01aca7344f58ec226ac119815b0272227c27a45b187960c7227ac41101a2030c037806d00be13d40b9810d116e22f420694cb043a17c40d38489214e432489082ef01d6482c0ee87930f721f2c3d381630b620644468819d206d22f627a806f00da122485390c921fa0bbc07594c289eb01bc03584f48ec304e40ad806f0ec2538444f888a917308641d688bc913f53bc3ae482d81d601bc036806b203a42a487f82ef2985104620887610eb91046208882c9117120c7e4482d81a6030c3dac69b296d1e6e4bc84b729c11d8603789ab0a3f120c70f413982b608cc037813920aa147c825876100de1ed23b0c06f00723d4c070879b0ec21e84048476180de3d4c070812929821d823cdc06f1ea603840358fe500da410409494c100723d243cd905f03b6533a3cdc06f077641243cd82cb052a40ea3cdc06d00de)) (q (ReplayFast.packedGroup 6 0x1d7438890ed16022b9c59483d1160a197c57e4b2996520f442b68b3b0cea1cac4e14b3b8cbe2cb2594c3d116362cf43548e310b662c32573cb2915ce0f445814ae7854e0f4459d920b16562c6439586050a1e19dc43a887910d621541a2931f15ce473e0c691b987ca51ba599c4e90db52ca61e88b3896032c0459991b907a2197c59451b987a22cd2599cd971ac22ccc6ca872b0a1e473c2ab8d42a1db43b48dc9237981a303c32f8c06a37346e491b923b248e19d4354872b10f221dc42a88b3263e48d43b352478cbe311291dc65f184948de6168c570a1e19d443c88550b1e16cc60f51b998563154620850f0c0a19dc43c88550b1e16cc60e50ed989e30fc32f8c4c9f83479c287856923712b8e7e091e691ef23dc3ae89990e160ffc3ba84e9094e48dc2128503013e131247bc99907d642f491d88f713320fec1f5848f21da1dd439483d107922b8c5758aed15e20d142868605100e21548998aeea1db48ec47b899907fe0fac153848f09d2129c91b8425013e131408382e904960f441e490ed15e148ee4cc83eb11fa19843328c4291ef26641f588f6a46f129c012934ea46b0f540c683c0a0d3182490a4ca38792328a47bd06911ed432619690c8a24f16cc893522d8e661aac3b2522b879a2fc290ac73f0c8d337667286ab19b9482e1e48af6a24f11548934b33966604d468d520987a20f2457d51fb8afe1d62580c3d1160135be35486ad1add47ce35486ad1a2d47a609a8133145546b635486ad188d06c6390873d0eea13a42538431086606c20d6d1ad0359479e2879430a3a714942a484650bc9473639e92faa35b13a427e91ab86621be28c9cc29186a313c628850f0ad250c48c0d1ad0a4945ee99792faa0c730bc5708c21239a315a7d1c1350266286a121c05d089d06b619881ac83631cf412141ad80d6129c21284330c4601ac4bb81b105ae467411081ac8a470feca3742438e3e0edc3bc41ad85ae4abc4bb8523035a0f248f341ada33a4abc4bb848f0486123c153897701160acc253802501ba4674017801d02a226b48e981ac935b0ffc87f424395b62fe461a82030485148e28286fc836301ac25392af22f600944bb848f05d212b404f89ad036207dc12183c923e62bba121d10f23d22fc45fe93e317dd06c6247806b12ee129c0128425005e00740a8917b255e0ba4256808b0566027c06e89ad03620ffc1fc852320d20f24121834507a22b8a291c2a711ee06b48c983cd15a62b7c5708acb159e07d6291850f227246aca1841b1854e0f04a3790ff03ea0d0c0aa81b120d20f24121caef217a0f445768af915f62bc4287872b0c0a469ca1841b19f7e06b40d8910f079a148c56741b18486181433b83cd10ea2b7c9b08aca835b2fc45668bf317fe46042d681ad03623e8a7dfcc2915b62fe461a8be520c631424d6c5fb0eba26b47df51f387a22bb457c93e315d547a61e68ad315be4f8c5685193879a2b52121cc4518862f841eb8242a2f70cc4035897722f60ba48c9826507924abc8f3c3d115f2198c5785193894e0eec0c68425086625dc153848f23264abc311918123a70f3456f866315ad418e2d6820307ae418a8e6c20327c546068c08beca32746742538425091e302c6148adb17f230d498f884f10c2464a8cec501241d464e10184c521fe13c42f48c50a2f701ac253802f034a07841dd818d084a10cc4bb82a7091e0b5c256862722f643fc2fd906907a20f245778aed15f62bc47e08592a2f70a9c47b90bd23020f34569917b15ad46065f88bf522f74c7c7e0c60526b6214a4bbc2b301160cd448584a7004a00bc21289771f82446e3ae84c50e22141496f83c09f830cd4485808b013e03743ae83e91f7f1c441e04977877606940f08416921713f427486f880d7242c035495d8616512c9a7495386660ba2488c0d70449242e0ce91490b4122ae455874c920f4734456406b80d624168a585a09203017426247918f22487a47ecadd079a2fea47dc6750d5221dc459876691eb197c5fd41b597e62b345f78595036a21ea2f0cae1079a2ffa035c06b0bc1178e7db8fc10ec63efa035c49b093e022c03588f1056a068c4ae406b87761d7438587790e420ef44a9849b054e022c247944d0bc601ac036839f12ee1c8c39088fb07a224144808911120e242c47e88f50c0a19d4395850d068a445e435887492ef14042c185f692e31aac9eb496983c203724a9c49b093e0a9c045848f03460eec15a875d0e161de44a9895d8bc600cc281809f0bf61314081911692a71c8c390895d12d225c44a689770c0a1cac4a986770aae270a88bc05d05d12bbe1e883c915dd443e56a83cd17e543fe9978778a1db181433b887510ce432e21e93a8a193099417450c58402299a85ed0bd07a20f2457450bd959e0f345f648f795b60f345fc48f191ee23c285dd0670c9542a63a7829ca11f081c50b4def861a1bda4ccc77b0ef21d0c4cc4ded8e7a1de24acc1e1044517862f0849b093e022c0d182b5002a178c0198959020e098c1744959898a01743cdc32f05d1178624d849f011612c425680a5013e17844ac85e38566068406e45e18f3637b22eec5e10bba178c6f7508d83ee0f5420b4ded8116068c15a803311f723ec1e8894c8f370b4c0d181510f3523de1e883c911ed1e6e3ae8ded0f3541a61e483d115e9419e18686da9bdb) (q (ReplayFast.packedGroup 6 0x129c017801d02a210944d692af00d60b7c24785e107aa07940f583f9078a1c446b0910f036a418c580920b079a07d456545e1935a03642538425255e0b7c24783bf07860d0c3888353133235847df910f21921814580920b0bc21cac28791a723cd43266128c43188a07d45f04eb980d63ae4862d35307893ae665181a5005e129c27e84e91d713f061e8920915f243b45764eb986621bea0dac1b517fd0b7e19a82e305ca242c16f84a70e2200bc1e283bf03d606926b0c4ad0de60b924ffc33713fe0c4c37c4ca3811601ac24f849b1d72328c0d081a311e235826b3c0a505c9358619b82e305ca029412b803299470cd417284ad0df927fe19b89ff01b9309e27491aa96531cfc3284a9b840607fc54b4a0b96522c02502ca55229a2faa4eec4a709ba13124e1d0c515e127062bc8a96935f0364200499983c2088c0d280c9005e129a459c5af1a4d21e622493328b1f1cac994452b822e05220d8c9c10b5e282a0d6c84f26e101ae0d6806b0b1e26bc0d888790a56199433ac3c9194914ae43c81b113ba163c15388b32712123c4cc852b2646270c33a8d609387123c9918ca30e564674553499993320f2432f8cbc93330f246604879836227742c782b3014e0354153848f11ee26644e190c9140a21e454d87050cbe341254dc65f1a2921e61538d111a124c8c43c8855226633e2502cd010cbe33fa4e1c0a701aa266454d80a7091e270c2959323140a19d433b86ff233a2aaa502cd692326361a4e1c9c3140a1cac33a88751136197c8da8d4c940b197c6ad49c39ace355c6a8872b138506c64ee858f0566029c06a81b1140a0f249578ca6940b123c47b92af1332348c68f8d030e0a342a0d8d389140a27742c782a7091e06c4613852b1f8219d41e4932319ad35861e48cda99470f246764c27879233043308cbc83630a9c24781b1184e14ac33b860507923362502c9dd014e0a9c47b90c9255e123c502852b0cee18146c286751b1128169578d590cc235924eec58f13ba2814651858f13ba28146b088b31ed21cac8ce911b879229aa6b0c58f13ba2534502c2b311ee28143328d1a940b029c8648a049537029c8644a05814e03544cc848f140a358488d8a9b0e56467206ac02501a9446e50589991ae935868c98d970cbe360a502cd550cbe35824eec58f13ba446c50292af1a3928161598a05255e275a7b4c3c919d1281628780a7091e4abc5028d9913323da46b9511ba55e358a4eec1b111ee275e1e48ce6935f01ac0d6858f0566029c153848f27124cac92389af1b1a275c4ee911b254e4a4c1e48c9ea5270a9c3028677079221e442a930b25263272985d13319314a9e39580a7091e15b48f652378a0217da8f6c50f261546760999226a237446c1e48ca8a237123c2958fc1879219dc3028cda93bb363495789dd1f820f246534fc1a48e123c2959323255e123c7e092931ad53f062878f698b5a479c428884f107a21842b391ec93bb0f2467749d785663634923938913ae27747b483c919353da63958fc1054e123c1e48cbb197a270e2b48605138619da6c6d247066a446c4858025094d27764ee911b079233124ebd2af13ae446c613c3c9198526be03581ad0566491c053932b0b1e309c6c689af2236328a6c6d2472712029c8c2848f0a1e36348ce8501093252e42fb84370aa21494227883900b621340e3818d263d363628780a7091e3da46c6872b0ada4c2a6c6c0a71aea15a49539139192a1d3439693371b193da628792af091e35cc6cc85ad28622144427883d10c23da48f6c5e70a4e07dc09489309ed3154c6a24c278566491c2c789d3223625361e48cbe8b1f4e24153848f0b1e253461392af1ed247b42959236a3db19dc3028c450cea31027b4cc25185a197c615452b8a1e029c247887510f220f442a931f031a071c094852b086e52e426e93249e9b1cdc1eb8766984f30fc62692af0cbe313a4ccc08b043251340e285fb032a47b24a6c58f11673cd405384e9094e00bc00e8593077626622c9c14f038d163e15980a7230a0a9c24792af26563d34923858f180e300c608894d181e181488d867717da21e443b88551166164c9498c048b2716b42c991c71e9606341ea946f17b1163e94992af014e123c613850f15c63da48c98c310c0a19dc43c88550b1e16cc60a4f69988a30ec302867710ea21e441e8f6895c7310c62b8ae31871309e957848f184a30b461186050ad219dc43a889b227219545ee8c27266f0a143255247814e022c27484a7004a1094a5c850501ba1d740ca8711038a07941e04f4d987e30a460592471e994cae87f917b07764c9625381c7263300bc00e814ea6171d3444c883b109e149c98f8129031a071a06ac0d5094d4bae21984a6a54f2264450883b1ed321947b452938a021bd28c9c50f23ce2144427883d10c23da27a6c48f255e3d347e0c50123553d366278c51186a464c2b491e71f8210dc427812910c23d3288dc0a701160cd49a5890b0952141488d819501b9491e053848f09d21b6c957919d087a464a91dc7430ca106b69c481ac961316bc584522b95b20f345fb520ba4562b4a876c5690b5a479c2878851109e20f4430852508f61792718c3d717c92cee212862295cf1c1c29348f787d626620d6d2af035a0acc035848f11ee2ccc5734b2987a20f2457c4b0195be0f345fe4ae7854e) (ReplayFast.packedGroup 6 0xf9c1df88d10ca22daa654c0dd057e0fa41df49778d364dfa16fc69b195225dc16f4ca9866a1a6c6c64ca1836a303c3318c06970f0f3c5c64b6b879e2e1432a8b86935b1a749a5406b836a01ac85e8ca7166e06d4a1f8ca10caa327a035cb37195214040da89ad217a1a6c1e7806b16d542f61e489ac9ed310041df4ca9836a26b44758ca89e6b0d4c1e34d7386b60efa654c48f0792326c6548ca7193a1cac64c89df8aba277a4d6c1b517da26b4628c3cb168526b634e948292bb4f545a741b591d626b428081b50d3631442fd8f6912b926b64d68b378d324e224d6c69b255e26b2580d0ed1ae526b658088eb036a314485e8b3701aa129c01884251e6a1b1415f89ad21db0f241e89336957f0f4455f49ad8d361d742f08711135a4e9428291c8a17b1a6c9494b0191d606d46288b01166f0fac3bd85e109d21b14a4084a6960323ac0da8b3718a21a6ca1f80d5011642f42538031084a43b436282bf0bc20ffc06e850523922c0432a922aa1db06d479ac69b1e6942f60da8f698d3645ea6b9cb412665314634d88eb01aa022ca4389ad22f60cda59bd43f091e30c46218c25187a15a439689df182d06d634d81b495c70f245b749d7879e2ee24a6cbf707962d320dad2af24162b8c6b988eb0a022cdc0da94cb27961404395894d233a275c6f390bc93af140488d894d95b62d3c6f393d4836b23ac9058ae31ae6140459b894d0a0206d46278b351bce275a0dac501091e1cac0da80a70bee15448f6494d98522c5c6f3894c966f314459b8de71ed135ce57188eb2906123ca6494cb28aa479c8768d72a3cf534c39591e70b5a15a442a884f116a21843b2932b0bc95156a2a94caa9a70f3c5d854cb974a0f3c61454c998a20f3c5e750eda1da52e61e78bcca8ab313c8768c34a48f10f42924ae3a55e2b8a8d5c3c929a52b8e8d58ae311d614042fd924712bb035404584a7241e007407b875d28aa02a438883c5078208444ae51ab95c623ac28091ab09d2483c05381b480d701ac0da80a729720b9c212824295c74e2457154c3916a4dd2a2dd4c317e54dd635687330ec92b8e90588eb091e520ca6494cb15c64dd4a7194e50a1e539c1e7945aa9cf1814429885510ee4c8c1e782a712ca2d9c1a28737100d53961e78ba8a9c70f3c5df5375891e198c9ba54e1868a535e4469342a90b0f3c5d05375a32643b41e78baca3270f3c5d15063850a418a571d4cb091e464c6218c2d18722b8c302850f23ce16b4153885110aa259445a8be9236e1cdc1ea948510d5464e331872b091e2b5c6128c3123ce16b48c98855095a22d49ba86f4a997532ca6b94df879e2f52a6bc66329ad53761e78bb6a9af0f3c5e054cb988a198c62b54c9a90623ac24794b729965322a69c3cf16f55326a6094c917fa43b45f954cba9960f241e78b7121da2deaa65c3c9079e2dbaa64d4c321da53161e58b52a9870f2c5a454c197e20f2c5a354b7a96e52ee1e483cf16f952de5aa83cb17fd3636a1782b31b19521e0da806b285d52161a183bea90706d40358331285d520601882bea8fb2da45cf815d1481482e1e8920aa8df06341e15469857e0efaa2dcba923ce2ed2a29c0f7015151360978a54a8971c2c3868646a417512c0d381b52415512e33181a7036a0f4c9c48b4a91d71a6c475543187962ff29fcc3cb17e94c961f585e087530d4c4b283e50e820ea44688396a54f0fe49a74eb98b5e1d92613c3d315ad2bbe0d083ff24ea1682475c8eb15de4c946138eb9254e4cca992d32511d546d61a287390f1143fe19e86fc91d743fc4758aef184e46d29b7c62b0c4a112c9b750ff87a243fa9ecc33b082543fe57788eb21fd20be41787aaa3a7219442588410e6a14342d791d291d74e24475520981ae0872475c8eb24122bbc61393d8a7c72dec1e78bfca7b34f641e792af158d4f669578adea7972f34922c3cf189d2b261e48ad691d7482457793cb11d6309c85e48eba796482424d8aef01164f6456485010bf6309c1e788eb156e084c19f86fc95934f649e5920915de309c24d808b091e0f3c4758ab70eba1c3c38885a103420cfc56482a7077e0f9c92286fca7bf0f3c5b953d987924f2a9eac3cb17f14f2e9048663184e2b5a9c5c3cb1695164e04e8592a6ff0cec37c520995de0f4490453798a0217ea6b0cd6117f14826904866324154dde35286f6a6e3057442187c903094d8662b86ad1891496619e9258a6b71cf43ba5337879e2ada999cab507962b32992caef07a24c92995c4f10d4a1bd2992ceb9168146d68da8acea6170f3c56352a7879e0f2455b529389ba491e27486f4a4174abc4bc520987a62d2a5a0c3cd16812e261e78b88a36b0f3c55c51a78792443e1e78b6aa1ff0f4c5a150c98aa21d6285ec3cf15852b2655f9323079e21d45648abd11364dda55fc3cf157d418e3a38d7c9f830f3c5bb4b4187a62d0230dc4330c352cee2198b3a9f7f146c0d185a09d730fac87f4e7187f61d143bc4e3186621bf26f1c3531bc535867188c5099471c741e04c27833a2412577c06b1d7e06d69c481b493ff099417149998e2e0f122f0ce710ef106d60358ca301aa022c0da85010bf61d744cc8711077e309c4ff41b580d6328c16f90bd00d63ae465189ad255e0b7c24785e1036926660f081e5078517861e48fc115dd07d61a983f9077d06d66518eb901b2))))) (q (q (q (ReplayFast.packedGroup 6 0x57d2ad6d1af09de37b29f3d58b2aee48d41e283c10036008c016830b27ce0ffc06e85130b25562e2e5849b0b4522eead6835b2be207dc38e85a526da12cc2d481c70252562c45d9560ab5b56b491a561b803600b40a7561982ba1cec28896178b5648a4a40d4810a95585627385d0ac2732f41e58ba2ac2332bc1e58b94a41b01bc90645538a1e154ab07c0310a39154e2c88851107a583c2b5855314660f2c530560f8a1e149c094826eac1b0ff48d7830d2699582ea94819d2a5556eeadd93b4ac130f249ef5607ac0e0f249c55607a7be2fd2b02c19d2a99580e1e494c0a21f443c5f6560194622dfc10395ff8b56179aafecc5914be3264a73c51129cd57ee91a83c5005a57eaa73c5ab29ce48a2afdc0310a3a4f9aafcd1af061a0afaafbc34d2beb462caf9c3b122ed57361a683af2b9957c60e181c500a6053aaadd55b0b4957be2bf8754abd357a467755ed879657ae5ea8595173957a62ca8cb6a287450c3a655e78e5e4cb28e8c43723a157960de8368abc70fac9a682bf01b60c34aef55e1832a13bc2e855df8ba21deaaeec12102d55246a4885e4abb75204899499187962992494c92907962642a4fd3fb293e152aaecc3a306d120461a68810abaf26841e5893aabab09a431355d1aba24fb2ae9c5ad0e5615a4994885111624fb48e395d1831a0f544d44ccf976a0f2c66755cf8796330aae6d18b06cd572e1e58ba4ab9316cc42685909997332c1e58bb0ab8f15542b78a84ab8b156c2ba8a7281a70d34abb80332aa2034c200934c99d333a41e58bceab87326c1e58b8084e30504138836aab830ec43a955bf99560f2c5c855bda9864fb28fdc3af23f556ee428883d0ec156e62d483d51bd956de02b81c6ab6b31b467b8a7b2b6714442d59198ab631aa47a655af8e2e1d4a0d8c1b10bd547061e291c10781530e42a94c2ab5b006c0169584937b0feca7d48878d4e35c2442c301077d1bfe443888510e644fc3b2876b0dfe26f2ad5c0c90bad56a635487370ec954a61f59528ab4f10048d055a5854e19caad1c18d29dd1ede1a387b7026d568610a8339082d567e0999400ab3b0a04326559b8c12189aaccc6990c55565e89c8bd8ab2b1b0c2e8559380a20a7a9f6c50f27d95646135862aab1f46ac5fe558da34e562e6288becab130f3c5c14379868a1cc41bc558787820f0c00f83592aa156160a7954cab07487c8db8c7cab03032ca82401f810e007caa3557f9a0248a467c557d8046092415c80dcaae355c42b3857314fe13d467d5571aafa15b4ab85551aaa25502abeccf10ac2342aabdc3cf2a7155e622d864aaaef021c0149234aaeb244cab9c3cb128d55c62aa8d30aadf46e41f2819502d20e52ab6c5730ab6307aab5cc2d0aba304aa95c73d07d6546c8d784ef0ba2032ca9541ada45216ac0d6556989ce13a49ad555d869a0514134836a97cb306c5278be52aba14448cc55678c0e1a9c33955658e621cbc5ed556387962cfaab0cb452abf0f2c5f7555d985216ac60d555b89ce175aaacc64d0c8e0a0c36d55578aea156c5235555aaaa30bc2d58c20a25b1aa489695558b5e16b46095553983a30ac62a8c47235a449aaa8c0d3057d553e5a883cb17f55536a9783c12a9707940e155498cca3132aa3c3c107860224a9b5545810e02241e155438182032c11293f6aa8354dc019953f833248d2a9dc523033254eaa9ec5790ac22a12a9dc5232a4606540b45539975248a45ce553786b20d6c0195535810e02140e355338e9a1cc43978c5aaa530f0c1e080890e2e54a26eecddd2a3554c61f58414aa5f070c0e380f7044927764ee84c2aa5b0c0415f552b83da5412a94c3eb23420f0ca93c30d0eed5496397873118e9548e1a983fb0e8a4cdc1cf55218ba2547e2778776aa3b0efc781871eaa370fac3bc5519879e2ed2a8bc28b0ea551be30386ad137a4f5a380c70107aa19cc2c882a728dd545610a8416aa271d1c14286090c9154461e78ba6aa1f16bc655544587ca0d4ca22550d8b6652faa85c3d529f5542632686492a0f13b422d550581ae07cc8d0550187922de2a7ec3cf07922dc2a7dc74106a60efc1e088d1032a0664a2254f78d521cd43b354f5838e070c24d931ca9e304a4a77c1f7038553b61a983fb077d2376019835911b9472e2d791caa9cf21444249198a9c70574a43c3b3201952064248850a64b0f3ca4048f791ee4c92a41c72b0e623252a40c6651795515634f9300a82306e40d253f980a602a2451c8a322713f061e48fc0a7970f3c5c8537f8792334a459c5ad11654d4e1eb921e97fb53145fe534b81f202a299bc8d1077d4cce08b83c4a6574fe45a55293a2c20a925f9c3cb17e548d61e283c106160afa7f8c15d049a3fc2915c3cf16e901ae8f3806aa217121423f84732215482e38d83bea3db25e456f51e78e4a4b9a8bdc60f04b6189288dc53b21db10dc9d450bd843a17ea6c6d13f236d328639294bc96d7144c59dc05d00b214ea475d235238d01ae34d92af00d50b7e1d9833b053906d61e78b8e81ab1c841a987410e3d01ae475806b01aa1a6459d84a70676242a06ac06b036a23ac65082df170e23ac34d82df01aa022c5b584e9094e00c485e8d8d0a0a4d4c65450bd87ce0c349a983be9b1b1a6ca084b6b91d61a6c16f81b501aa4614045897709ba1414253875d006210cc388870b1952) (ReplayFast.packedGroup 6 0x29067ed85ad075229041e783b30ed61b549f58b9b16ca506451e4a6b80b24aa2531cb9b16ca28f48d18b8a948316b41d9876b0daa46b487c476b8766506a382c73913261bfc45d85cf01aa1c142f583a90ed6266ca434a35878248d4206802d2be1266e4f6816b02da4a448cd802d06b6035c06c8ca88ed751f41e78c2117d6057452a47058b5655541e78b9e8dff22ec2e780d507520d341d795cd06ce0da40c689ed049604a40a281b9037a10541ea86ff0e0a16b43b588af1162213c42493b52b691dae90f91b718f11c166a38c95284a2ac237fcfdb08320c5420a83d5133616b437586ff115e213c9da957e8dff487c8db8c7a8dd716b438286a9091e1dac37f86eb115e13c443490ed097d266e4cd85ab2452214441e88ad18e65064540499b9a96194ca0d8d4093271ce44c986611fb65444615499381aa0d341d78369028a47ea39cc0d511760674a3a850b0e321c742899577078a0f0491a802307d20f5446882a7033a57341d4919b1fb64d3c24d8eef0b52459c2758b290e72264c4cd83cf17322d8cb058bc30e6a0d1445786031119266e60d8c0b0b2b21eca7885949327240c35486ad235a263e1e78bc4920758848ed876a8e73240c39c94c8920731541e78bd28e73181448183cf17922da439c86a7068a445cb1049038ca6312a469c99b0ce51c061e58b5c8aa70f2c5de4205ac122d2a0fdc5ad0c0a1aa43b587010ec9035606a818d1fb622eca82934103f64f14459820519ae355c69c87352452215445a8f4b0ed2542c645420583f64d04a8288bb01aa06349e282050796154a102c8b3195e081465e46718792553a2f4d38b17f50aa61e78bf083f703540c68fdb2a0a29040fd90750552154c5cd8ba7147a48a4103855f27c1154e83a85530ce228cc5cc82070d52234c45a886509f217a2469cf4b0ed6542c5ad46718e6a48a442a88b51e96487c3b283d50d5253ec5b14553a0ea28d45c88ba5040e157c27bc7350d52240c2f342a9a0ea2db45bc820516dd07ee52080d5031a54141e58fdb09ee35841e781fb05520814ab044f79ac232d46608a6d0a2248a44288855109222d48cc921f2a163192154c34d1ac207ec1028cb305520e942a98369028a3262154c6a91ac2316cad488af10d2213c43993ed0b22588464d850b0592051488d42058e6a1444914885110aa212445a921f0eca0f5435494fb18c6466453541fb9ac2263c6558cbf14c6264c39a855f0c0a1aa43b288af116a21a443988652c4219c42f385e505920aa40fd820509ee4ea43d4883111a5290606a818d1176541465c8b9f17562df4520855f245216ac10393e099733f6c1e58cc514e232e4676855f09f206b2866c7350e6e31da83ac5ad24e53bce39a873717b51abe1a6960681ab03541a6954306b24d0435783d5078646844688301018e035c11281c51de601e414f46af8d5e519ca8280d506a60d0c7ed83c9271635847e086a90ed622c440783cf16ae2db45178737236140e62d685af150535862d6950e8d5f519c06a834d2a860d4c45d95050b9e3f6caaa86af07aa0f0c8d08301061a031c06d85091ac254bc1eb8b3f219a2f9a357d505117603541a6955528ce550c1ad835302d6173c7ed81a712ba52ecaab912d204e442481c95a700c64ba40ea831300fe031c06d82eb0fa244bc11285090d5e41d489580f1017d52ee45d950501aa0d34a3383532a860d6438e8fdb268215fc43c8273297644b64ae85cf01ae031406c85090db654bc1e5912d16a143363548319219954be5fd912d89f244b2a5dd5a7018e4584a5d83c311a20c0414f54bb861e0c1414f546781aa0d3445d94b6a153070ca9780d703ca468206ac0d523164d04af9960681ab0f0445d9235078a091c7ed94bb01aa47040f281c50e4200b4aa6801b231642a4af9929f28cd42a645d9235078a091c7ed94bb01aa470439093e5057203141a088d1231642a2a5dc8bb2a0a173caa69235006200b428e81450a621c54b11845f2aa652ec1e083d5078a0a9c1e7960b115e21cc7e083c92c421ab45ba54bb917654142e7954d246a00c4016851d028a14c438a962308be554c45d94baaaa71b54aab955512ba44bcac29552ac4748d41e2824711a200c4a8456218c0a19ca8ffc6ad23fd582e90f8b9b12e22e5aac2d1ad0d4e312a9f2d3e5246954160ce88bb28ea1c7491a801b2316146c28995f32b0951de24f9536a8eb06742d2936d093656042eb53df833a0d344d49577238254140f285a3096712cc0e248bbac1622ea522c3b308291d862b3843d0ec122ee45d83c911761c843ae869b148a4e2e1e78b78948b22ec4de9341148a4f7c1e78b7716de28bc5ab860509f215d41a28b6d0e7616ac2889476948b22ec1ae95430e421d7439e819d27ce1c741ac85a526da127c25985a9038e17acaa081430afe526a45dc7210eba1a6c4de88bb2716553c52283cb168e2cfc51684f90aea081c2f68863109256cc5a24a4597e22f5c5fd8a4509f215d45f7873b02ba16ac28894750a954e2e9c5834d2beb0514137538b8e421d7434d93412bfa57d4aa786612715587e1e58b84abfb1cf41d895eeabf30d641db95f8abeb2fd43308bfa91771cf4390819d1176144c6f093f50b4a21e42d485cd093e17aca979537028a4f9a45dc19d0e421d74afa88ba993757f464d561d8ad656eaafac34d033a)) (q (ReplayFast.packedGroup 6 0x57c41e886b0f6e22b227ac1ad2a7654a40ce818d0b2613d447a8c59171218141e78b8116b2144491486ff8dfe214247acc03180214442d5872f0aba48a4558885102aa226ca9195968b2706b4a948195033a14861f5834d269a578c11c918289eb54a40ce818d01aa54ec27a8c70835b148445d81ad0792148460a81ad0b2654ecab288f50ad20f2c5a38b3f168a44e42d58bc311322284094884f10ca48a4ad185e691eb0f242b4895d033a148cab2860507962cfc5a291390a1a302a2c9c1ad0a4203548d594c4835b316c60a8c730ad214849a088f518ba06b47e08605079e2db45ab872f0a1a0d1444688992a6506b62b489472aca2fbc5f889df091e1a6c0d6818d0b2506b62d581ad23a256ea2c9d2e70e2226f434d83c5078248d41ff801b0062164c9a784fd089e12f262dcc730a42316c47ac8f5079e197c5bc4c0b913222341a18c0a98e7148406a93e298bb0fec3a285231ce21ddc0ca959498b74b9c3888c0a98b30f3c5bf4c158a425632605c19d2b1655dc4de918b078a0f0491a88d107fe006c12385932af9148639392e70a42302c60a83cb1767197c5d94c158cbe3332605c52101aa333a290c72725ce1482421d14d0f8f466442288968a431f1c60580d52a76210c0c6852097e70f2c5ce47018e760574b0b4521869a14845f98c59182a1c04af383cb16b5305662e95e718b5148660a87310ad22f0c3a6812911320dac434883b049614849234c1598e64e8460a850f0ad60f2ca9c8b9d10a21cec0ae85ab1092152a639ccc314de32dc2d5850f0ad62e2e39d8b8a98c7330cb0e8a6e908754ec2f580d50b020d3439395fb13525534394877102522f0c4218c5998ce0f2c5b34bc38ad21d3444c883b115a149c28795be90872f0c4218c15879628fa421c56b040e2f2442187c9079606140ae8b9c979322b4a008d289787330c5378cb70b5615aca4c47c798160354a9d87c7178626a227accfb1a0629fc27a96188f8f54ec60580d50f8e2f0e0c68c9b275a2f0c5e48577229a228443283cb2c022e023e3c3fd2a760d3406a918b078a55344688129275a2f0c60a8bc90f8e01c414f4c15868203e408181c48f8f15dc8a688a10f8e062c0c3820702ba3262605c19d069a462c91a8023078a23444d483ff2b164d3c04e81c501fa040c14f4bf38ad215ac52e4bc998b20f2c5ac4bc394be0f2c5184bb1833a26a41a6872727ca1dc49b64b8b82ba2ac25bec73b068a201a5b7c6c5067e2d8ea8a80dc956352042c841b1833a144c9f385a510f251da06acb63036203549a08bad165206c406a93411a9a2ac41a683af2b9a34aca958369031a35b40dc935714812d8e06a934103622ac45d6819d2b9a2ca61e78c30956303549a081b1146b2eb41e58cc6836303540d88bb1146a0f3c61a4a35836203541a68a35075e57346968369031a06740dc8d4f2a5610546ba83d5148128d60d880d51995221e1e78c368e130d4c99b8d7c874b2e4c1e78c148363221c1d2952b075203547ed8709146a18145278ab1079e2e4c5af81b117652ac661b876b0ca630ca527d485184528d65db83cf18751c267ed8887074a54ac1d480d5069a0ebcae68369031a04a40a281b9082a0f5451a8709148231d46978cf10e6e1aa42878767115e20ec864852694831cd428885b30e061da2384cd250e122a3467e8a3b915e20ec9fd4a359af2194ca0d8d70874b03541d288ba937b00b4a9f41b18e6a14442d981b08e1334946a894f71aa50e961a695f51fb60d34abb8709110e03544de83a52bee28d40c68bb717422e0c5af8b9317661aa47a6850f0b661c0a1d2c741074a57ba51ac0d5110e1c241a695771fb60f2c4deccd1197632b464e8a65199a143c39a85b30d521d94457883b109e4fec2c8899b82520634854470981aa22ec3848887032a26f41dc95f5133526f66f695ad0ba1266e06a95fd133653f45a4499b81aa0f3c5f9499387621d52384c9bd110e181406a8993133628d41a195f907860f54a7e8c2317be305452485110e7605743844a358e421cf49f2954d0a62526a4cdc34d028a55324c9c7210e7a221c06a95fb069a22eea7e945a910f067430280d511760ea4a9495cd1fb651d428587190e3a466cabb83c1078a48d41ea83e907ce0a9c468802301ba126c77785a909de13ac5948887120658846438d3318761bfc43a48879ade221c6bc48bb91760354a7e48bb833a0354afb945a8e0b057446146ff868a1cec43541b1868a2ac206ac0d511764d040d887050e721bfc2e788b30fae0ea42f58993079e2e545b094e31471264e60b8c3f17c2292c2889199109622d4ad48fdb18811f5e8c98c248dff4d0406a83a9219a1c1445d94750e2a1c74289851b033a48d4011801b07820f9c1f483d52be228d40a781f70eaa53d42a88eef0b521bfa39ccbc1079e3112382c0d5075222ec9a0834d075e57342f58369031a06740a281b90b9e10541ea87050e7222cc8668769115e213c9da922919e51ce669e8c8f284a2aaa382cd5b18fe2a3c69388b328311bfe3eb87688bd727b40b5802d06b648d20d8c73913261bfc45d85cf01aa17ac0d894c90b5a3f6c1d4899b0e0a0f3c5cc8b6329c628ea382c5ad1de6313460d8be5149e212c424855f116a218c2f286e30ec917ae39c89930dfe22ec2e780d50e0a16b42f583a913362902558d3e92b51) (q (ReplayFast.packedGroup 6 0x21541ea88b5269a56a411c8d85057e0cac20b420582be03549a081fb19b22efc1b88b5883f70f2c5df415f81aa057c5da82c50a41057e16280d5040a004c4ab815f17aa2d4c5e68605048e1c74388835316ce51d45d4850f0ec2214443a88b103f64b9c5e8424781aa2f541238ba90a1e16b4339818d27da214441e959f147d1d861a2873710d519ce8dc83c116ce0f541a2873727d246da123c0d5033a0f041ea8bd52bd62e7409494ef10f5057e10282c50026057c1a9871106861c7406a8a35079e03546278be90c0a1cdca3a8c2d0a1e21ac4288875116207ec9738c5282bf255c10282c501aa004c123924501aa28d44de860502be259446883cf237206540c68965054e30b49f6885310ee19cc9b087472889057e06a8a35079e03540d38be9185a1d840c6815e8ec316b41e083d5236e22bc41d8760848f28d49228605079e06741e288d1246a462cabb819d23722fa41e28247054e0f041f4919b2afa126c2d28eef0e1e16a497386eb18a528d61e78c5692af03541628a3512ad2e8e0098b898e3a51d251ac0d5058a46aca1842c58e4e0354162866125ce35da4efc69b09890b1616289df12070d344de890293bf08141628371069a004c06a89df146a358c6498aaf14ba20e45c44a5d8b5a44fc42695d1236d28d606a8013040a0b144ef834d0e4e28d42d6933f231606349f6885110aa20f445a8a5d171350045adc1291159297652e95a925ce2aca51ac0d500260814162837113be0d3464088ad152604a45e48d29107216bc286941293bf1c9c973899b8cc2366a456c3ad06d10dc61a688ac858b08141a6957701aa004c162837117aa2dec51f856b040e277c5d485ad0bce218441d884f2802266c9f649df869a55dc06a819d135242a41ea81292bd50dc606a837127620f2c06a8cc30b5a277c0c6843d18c5277e1a6918b10cf0e8c8bb4371869a55dc06a819d135242a41ea8129079657a2162c34d040a004c06a82c506e22f545d48b7b16ce16b41eb8f4b12de22bc0c6883b23160dac0949401147d0dc606a8013040a0dc41e58c6686e34edc162834d06e226a40c693b10796330c9f6885110ce20f44ef836b0496432a4efc129280229ba1b8c2c5069a0f541b8918b031a4ec4ae7896f8b5a4fb491291b686e30d341b5812927620f2c5378cc3280216b46c68838858b0d340ce89a923160f541b581292bda57a2102c0d5171a0dc410280d51a16004c691834d137a25bc68182c518e2240e4b283a111a255ba162c5ad0e4e34743028b8d146a0b141ea934d054e277c375c6a92b520b268ed8672858b16b41a6872725ce347c354890305920b1437583ad2bc928d62d6834d0e4e34744d483c507aa0a9c48186a913bf4b9c68f496f869a0814456c19d0e03462c8c1420581aa4eb20d6c5a90a164db2009d34100261c040d68bad1a0a2ca49a0834d040a54a41f5819d032a4d3454b8d4d2bc608e48bb836b074204a4a018c82840b4d0451a41ad8e02004c9a081ad2a5206340ce8195040a22b4a9d856912de2e8c5b08731265a2e524b7c56912de31fcaf38c7692df1cc43eb932d120f0f3c60b48ad8ad20fac1a6934d2bc608e48bb836b074204a4456884111421d34397873118ed22b629388ad0a1e349a102d34100262e1410283cf180d08169a08013035a54a40ce8cff032a06341f58701269a578c11c8a7722ee15dc1d08c6b0e624cb467941ad8e02004c9a08b5b120e08149a081ad0ad22d8489c88991076213c4b78ba313be2e524b7c34d033a462c4b78b94920f1c049a0801316b6241c1e583cf17e9241e1e59341035a0d342b48c610e62241c65e932910a22e248c5818d245232ba5c4c34d06d604a49138a66920f0d342b4819d231632bc1b58129120d2d6eb0f8c9e835b0fec3a281ac8e03004c06a9341177e344c3808b59879e310a380d34101aa35ac5ac952907d606340ce8195269a2aa46ac95e30ad6143c11c9177074232343808d3a96b34d0406a8ab1977e0f2c66c49df869a22b49148129031a462c1b5496f86d604a445642a987960aa24aec3cf1859255e8d58b5292ab1af4a1f86f725ba1bd24a3c81f0f391c269738d648b270504133836a89eb0f2c88743a5a34e2d0a13ac2ed04e90dc61e78c0e835b0e8c38440138026164c1d2953b002613d42c989470aae14340d68371079e2d7a1b8c6770c0a534a0d6c4f50a1a06b4a94819d2a76004c2c989470aae54944f6818d07d6035461a8c2317be18142c08a4902ba44f48098ab1113216a444685e106e223447fc494781aa1ede5da8521879e30e227ac0131706164c1a3c3cf1809004e0d6953b2a5206540ce84f50f6e15a42908013068e251c1e78b98928f18149e5850f0cee0f3c5ad46778e6253821a3c5692a5206740c6872f265a532c286872f0c0a53841e78b5c802715a4a9d9529033a06341f595650026306c60986050a1e4d0c4278873111a16441a185a9077e1dec15386a50ce5004e2b4932d18522f74302850d0ad20fac4aa89572272226441d8873111a22b42928343068e044421d843f077e004c15388370ce619dc26a84928f6f13d40d6953b2a5206740c680d5034e164c0af87b711eb0f3c5ce47b78a1a1bfe37f860529711bfe1e795390dfe2d9a0afcc1f185a25cc4b78c4f17d2159c28685ab2452181439d87012b762ac4428843b087e) (ReplayFast.packedGroup 6 0x336cae98cbc8a4306c40af80d326825844290855d170a06b45e0452181a64d04b0883cb0aba327c0d68cda836306c49a080d30d5d0dc663f914d151d06c69a080d32c12034c9a0932b2aee06c4009815f01a603549a0814506d6462c0c6837110ee26dc4284371828a0dac4e588508593584c43b96108363034c9a096090026144c5d880d326824caa0afd34101a603545df8b5901a603549a0834d02be05141b48bbf07960eb466c40d383620dc406941b18592034e06a81b101a60d343db43718362034c38883cf25ce2eca164c1b101a60d343888b490cbe4b9c44341b181aa06c416485730aea2aba164c0d303620b241b8852106a615a4a418fc1079e2e945e785ad0e9a179c992456981a606c416485210e2e279c7e045218e3a0674a3a95291f810dc616481b101aa52e2164c1b101a60d3406a8c4f169e0b241e58bf9069a255c61442c981a62e240d880d3069a2d3c38b82c90796279c5fc42c9969e0674a9493d485530ce406e41b18592034c1a9834d0e2e1c740d8885313ce0aa429083cf0ad215cc30283710cbe19dc8f38b648cef16b439586770e9a14442f38b9a86e32e7c28883708ad32e445d5855d0ec1148615480d30e2e06c438e885313ce0b243028353069a0f3c2b486ff0a4216b432f897a8a4314845c742a981a60d3438e81b110a61c5c4f3955506a60b24ab280d50f8e55b4154865f12461baa3e3d5552aca55ac617865f124630aa375c84317cd0aa63e38bea83630aa40d882c90c0a034c1a9834d0dd50aa6069834d06a60b240d888692aca18141a182a91156558428894d68dd71bac1e7857312dd21a65a38b450aba21a20d8c0d3069a2e8c38e9475131a4fd438b8711079e0f2448d81b0931b034c38e947501a60d345d193f50e2e1c44aba81b085931814069835306861c7406a82c910a626345b38b9d17521cec2d58511111a211c8cc8a3e931b03540698343069a0d4c30282c90e3a214c1e7898c93cf0faca94951b2bc21dda4c6cbe9183e1cec61685ab0a222234423919914a5214e0ce952928e90b2606a91ab01a60d3442940d381a62634a698a4f0c0a034c4f38a55048e26344de8a6312ca46e4a9d82a711a20654a2287290e8e2a0c5c98ba1176e2ebc2d986ad05921d92541c3cf1319298e30283cf17262e845af85110cee159451b4a4f931a034c06a951891b3184c46c49e7931a034ca6989e701aa55c24f3ca6302be26340698a832b121cac3a6835d079e293c4f38b929507004c4c680d329b9298e0098a5528ea1c3c285815f01a606748dc8605131a19dc32f92e71909297630a959c94ab263406994fc946b211489f85110b66152c3b48155291d28160ce83c0931b198c4c649e78a1e16cc47548ad828a22b24ead13713a7110429d498d81a603544c68c38939f1cd40ae8f4b1343488c2a5498d81a603540af814506d6279cabb885081a7198c069497d91d61d324bdc72b1246298a4b7c96f0a2219dc1e48b5692df0f245b648eb9132225c427913f11d616424abcc1b0e5e1d3460d85891132225c42788452452473c5f2493b9132225c450883b108a2194a4f48cf8e5e233a491c5e70e99210e60e8a510a22210a467c8cf230d1f1e6108a55140a14443e348f5854e21ccb1045e7912e228489f8865238e179c1ea81f723b1233e0c6932c91571574ab0487b8e5622aa434cb45167e16ac2889139112e21148cc8a2c8ee30e9c9ec47618e560f3c83a8b910cbe2e9c3a6833b112e228489f8865243e42342f346ff97022d745c8850d0ced163e90f858f116115a62ae856916fd1bae1548ae281a71dc42c480d501a626f443486eb2a7625948dc88d1031a0654a22874710f616b437f876110aa55ea3b0c8b5079e2f349ba8bc68dff16b46278c1f1892530c91446eb8ee2057c06a80d3119e1d840c686ff0b5a307c52083d5077e0a9c37547618b5a0f041e283d5054e560c45886eb079e2f345b38b9d0c0a14443b046eb989e2fa430286eb23ce314a467c8690ee2035406988cf031a248c0c686ff91ea162428886fe92472fa460f94e714a5233e8c3887ba9be315a434c0d501a646ac429c0d517f91dc60af80d501a6091c4ae8ba8848f06741e087250a263784a3a877127c9034e123814506d20eb40a2836906d6462c0c6885301a655dc06a83a310d121de2ae95e690d321a4133825910ee579c491885090d3099c12c887710d2579c4bd885090ef15442ae85770a72233c89b48698e621d341e58899109e48a44c6885081a7214c0a2836b231606741b48877074605141b5918b033a55dc06a825904ce21ec39880d313a62142069c1450e9a2264434836b231606740ca824b137a55dc9d486550cbe10dc29d8515226e034c4ea9489139d21ee4be885090ef15742bb8a8290a705141b483ad10a521ae5f98cb690a705141b5957701aa214c49d885090a705141b580d52aee21441e589a090a3099c12c91370b0a14e2339c25904ce00ca0d6c72b033a0f048c583d506d604a43a68899112e20ec89f8527035a471a290cbab0a1e0dc65aa867716d10b165ad9226848f198c0af4205880207ee189830f0c95057e06a934102be2efc0fd834d16b107ee9a080d502be344c5df8d6b002636240fd8cd9040a35645ac85ad1b02240c5548c8d0ad6297441c885f2802179c09481f706d6462c0c693ed12de)))) (q (q (ReplayFast.packedGroup 6 0x10ce67b8c6d086629ea28ec6611b2d06d6088843f1fb606d221dc5d909f617fa1b9c01304325734af841b58c0a0ea40da843b0a1e50dc394873f0cc210f429294150cae20e469f8c91227e21142d9854b06e646da21dc51d0e521cfc8f98371087633e228ec3a90b121c84afd818d0cc233e46378a7d086716cc137c511171506d60da850f04de1cfc330859484df198428e41b59a4210cc39f81b504de304221fc111087e3f6c9d185810e521cfc67485e70cc22f2a2f3c50f0bce10f40c6852507820f2c41c83d519ba505a2c0d3a30a1e162439095fb031a33a42f385811731179e287843d0a4a0f2c41c95c91965165632b8d908b0316cc2b4c43d2302164228ec60517a610f4292883f0ea621b41d88621049a315221fcfdb0222198421f87290e7e4f0c28e8b9b23fe0dc228ec3cb0cae337a21fcfdb022219842c487212bf606349e1843f17362de452083d507ae53ec5b2443f87960f3cae08bfa8877194c67a43718b660dc43b2818d115e23d41e244338ca634621b8c7350b661444381876482233f6c0888235286e1cfc33086571ab90d2606485d884df0ebc3a94235833a0f041f383e9086104467ed837104de0dbca7d83d507ee0fe421884332b9618141e5892712562eac5c88ba70d521cd42868767115e20ec439888d0a4a149cb1083c9087e10ec088823506921e0a137d2af04de3f6c2198fdb079619845d344338cc233021b8d2af06e253ec1fb83f92b8610c6abb8013033a48d48cf802301ba126c2e08eee86e3570c137c9bd002606749ef91c1042257c20d6c3ff032a0f0206ac0132aee03540d6826f043254a41f58417032a0efc18082bf00460b160af8de70b8e0aa2137c73d235508f61fe83bf061a1dea0d6c0d3002626f4abb843301aa46ac1e781ad0792246a0d6c0131fb61c84abb89bd01a657ec012871f032a0b141fe83cf2a020dc40d683c90ca62dd206ac0d3002626f4abb80d5047a10c41378433843254a41f5951b082e06541df87770b8e23441808f03057e008c01882392afa057c28e84a7013a0b143ad84c088631c2c39e874325ce31243298c5284df035411e8bfd01a6004c4de95770e423f6cafd8195004a0b1438f83fd04de244c5a88371035a194c5a6426f80261c84abb89bd01a657ec01282c507fa1c7c7ed95732a9e0654009872101a655dc1b881ad0796194c5fb41ad802606540af86152a82028c13785c726ca4bac0e4805b035909be3ba85fb0da24d9211ec013047a08641f583ad082908f6137823c8593143c2888cfa84df1d0c39e872725ce09bc5e88653178d09be1e5826f19d508f6009872701a626f4abb95fb004a091caeb80130e4e55dc4de80d32bf6009416283fd2a76164c38f8195031a4b9c0af83712a8208f41b58129037217ec2d485c725d606b4218843705922e345b38b9d0e0a28fa218cd1f192e2acc6a4850f17150dc6214843303590b2638f8615079609be3298ce0848f005412340d581a6004c4de957701aa30b4390873d2bf6009416494c081ab034c00989bd2aee1c9c13795fb01aa0094164c3eb058b54743bb40d581a61c9c137892901a909be39e87430e12194c6af40d5802655dc4de80d30e4e035401293af048f1c9c38f819501a655dc009960d04de057c3938141037217ec2e392eb259606b2012c1950e2a14740128429086206b40d8c3fd2a4e0efa0d6c15f097e06ec04e85fb0b8e03720afc50309f6037206ac7272bf61cf49d740d3802655dc0ce85c3078248d457783fd0046467cac580dc8027004c069934102be03544e08d6a8027034c9a0815f175a06b4069934102be2eb4594934101a6057c0098bad079622b4663401381a64d040af8bad002606b61a68b288027034c0af9341175a2ca4069815f268234140d68d4d01aa35ac0098d6d0e562eb41e58cc7058a2a5a0d6d34101a603540af8d6b002635b46828bad035a2ca20afc0d301aa4d040af8d810362157469b41b1a682034c0af8bbb0362034c9a0815f048e2eec1a688ad19a9091e9a080d501a6057c6c080131b06343c5dd824726820354069815f1b02004c6c18d0f177606c40d6c34d0359091e6aa95d303630f3c61f415fa68206c4123834d0e2e0d0c38e815f01a6214c4f385730fae1ce42b4872b11661d342888899112e213c439888d227e44cc337866b11a5091e1b89341059206c4123815f01a616042ae85688b031f5c2b4872f119e16ac288897d0e7115a64838b9486e306c445682c9802626f40d8815f01a64d041648371120625944688739116646e40ca94450e8e06343eb856910ee0f3c5ca4569980e56f461e437181a64d04164815f002619dc1b8873911661f5c2b4872b180e305c286897c8ad31cac1e7874d170a2e5428688ea86e3004c16485cf2682034c0af867701aa179c2c085eb0ad222cc8138595236e22c444d8371229a574c53b459587aa0dd49a688d1215d15a63988d3d1a2a356c55585ab0a2224ec89e42c9a682034c0af8677002606741e083d505921ce43958569079e1e445ca4569980e165460b42c9833a1c040d8c0d326821abc06993412c0e0b240d84521828a57620d8c1b102be034c9a085212c0e15a4b0983cb170a574c5e04521a682034c29096068593091c0af80d3268205141b5918b031a0b2233bc56d0aba33ca2f3cc6b18fe574c6474569993e) (ReplayFast.packedGroup 6 0x1c7a24cc0c901b2089221dc357072d10c604d81c4858b146c2d0424784ca0b9a11ac72326cd06d61f392de804b026c19982e4804703542a88023002608642fc851d0bfe13ec2818501004a004c83f821907d60b1420b87170e3649343bb83070db2220432640258bb2067411a81c50e2253fa011c0d50aa2004c01283532aee091c0da869b0a0217fc2fb8217042212640dd9235004645a20dac0d5004a06d421d84310a42164a21dc0d50aa2009421d943b2b1d148632f83cf0ac2307221dc1b5004a10c61a98520836b035401281b5086210ec2f58557079e197c60e443181aa00940da958f0aa250ea0dac66f0369091e1a98013033a091c8cf83c5246a0f0427d8023254d091e0ce83c5246a091c15c8430836b15444e880d30aa227440da44998982483c24c9170804b198c012466f8ada17ae2bc866114f9164e2b0857914651606013837289eb0f24600443b8ada15845bf43a58ada1584088c57914e5009601281112b1d091e0099581042217f2088c24701aa154400992af02220e9438a87170a7214dc38087b6874b15443a841118222009406a85eb0749044612380d509ea154400992af0b02044438e835906b621e429b8441096a45d42fb851d0bb104462a88013255e16043908111032a10ec38094f88b03144c37f84af0a6d13d601280d509ea0f3c2aa955e848f0094ac780d50aa2526a012c0d50b2600942a885810552004c12384fb069a1c9c95793df022217e4302c1950bb116061a680130e020da41d882a98b0215bc15445eb8ade1554519458199f6158c53f402581aa1544012873d132500962c9802501a90aa62aa8a88848f004c2ff834d0026084438091c106d6067412380db0bb217da123c401047b4d1c9a64025804a034e5c68b9d0ab228fa012c59301aa06d4393834d004a034c39e82472bf506d69d5886b0ab20f2c537402581a626f4abb80130e2a0094afd40d58cc603543378581002608642f580130c0a15ec39292e7002a08f438b8729055252e40da94e48553004c83f82192a520faca8d8777032a105c2e38307055108f600986050af6005411a823d297215eca72857b0e4a4b9c0dac3cf173a2f545e88b67036a28fa2c0c0d50cde19c42c0860580261c943ae82190bfe17e425a84b90a3a14dc0e2871d0a2610ec1f586048b031c9497380130af6160211ed07f04320fac0d6823d082e0efc2e3833924a11ca638e8879033a1ca2403c72b0e5e352a3c8c6550cbe311a337c6630cdd1bfe0ce85a48cdf19c437f958e887710ec3374701842206e48e046ff8e021bfc06a872500264abc3c8871d06b20d6c29c853710f211049e884b522ea17dc2ff851d03721f1e2d285d88f231c04a1d87908f6f12d42ff47918026035495787010e4a1bfc088866f033a06542ec84fb0bfe06e4a7c4761818e031420047298e3a4fd4a3b85a48223004c8e095810422044237fc70100260354392875d0dfe181438e85390a6e21e422084b52b0e06e42ff4605802655dc0d683bf0c0a0ae418687770e2a14dc43c84412aa1181630287288cdf19bc0dc85f88dff004c06a87250eba1c0433883fb07fe1d8438e835906b60edc29b887904e605bc9e884b50bee3d043b283b521721bfc87b866d21d51d9638b87508ec30ffc1fe80132aee0054394c15f0e1317dc2ff85c726c91c16211845e8e0713fc28393a48e0319c406a80130af6563a37fcbcd189e324c6a28ff1155d1bae1519263053908f60d6823d02be17ea357c6571b1d19de39a8a348ce303542c9c34d028a0dac4de95770b26005412c89d50ce519be29e84b50bed19ae10c85e8858b004c10c83eb082e54a40ca83bf06020afc011907f05891886a9683be859316cc164460580460afa2f5c3e5288d17a61d693588bcf0c14200459587f61e3a2b4c72725cd14a633885e881ab198c06a43a98ce60d9a164c511232d0446a8181c481ab035438892e701aa04441644371897217ea164c353069a1c5c38883430e3a004c29482190eba16045c383710ad252e400982190c0a266c1d494e505921e24403883910aa149c09481c9038612e40c693f31bcd15a60ce84b30b490dc600983712a52546c2d4818d29ca0b242b445818cc2314a294c34d2b1d149693892e888670ee4af84373802e053ca9a411180260d6c088821906e60ee452241118e224b9c1a6843302220f243308b5088670f3c330954e86e3170c9b641118cc22de206ac0d5002604442198219046a0dc428085fb0a3a176427780130a0225da28ec1952b010dc62198235002608641b88d1d179a35146cc8d630b660f3c6278903155e10fc64943718866266c29282c906e219846a443718e6a14741b886a917a20f3c629451d8b661cd40098219120614741b886a9156610fc64b451d9a3e29fc63886a902ba1472292c23517523594354895d046a340c694850d002608644818a931902057428e85a90b0617e228ec73513421d9221fc50d0e7605745c5854b031a211c0e1883b283d10ce9dc84330d364e14ac74433a76610cc9d793bd0d5221ac39a837088674eb4009819d07820f14153830b08621714108936d1dde070c285848f02524c8c43a883d087a14a21d4c7350e6e31f20dac7370b6614440ae89a12b5104467ed89bd022210fc1d48373031a06d428e84330a1e10f42928839109a16442d986611a85)) (q (ReplayFast.packedGroup 6 0x22404592c294af09841714a4381fa498a50cca4314ae04d450c4cf5893a1a1a3c8c7210e4a160a32cc791187a19646204ced8e461c9c331865d187933a62cd916496c706748dc49ad935a004a582c32316c504460888b05026615b43908a88960b15b458241118e421c940888cfa99bb08642fc4cd58902121c7104ccf84563266177827a9157076c45544f589ea3262665c239175933163888906998301448fa4cbf8e461c948fa4cbb8e461c843928d130cc2347a582c7210e4e15bc5294adf960a04cc56f4cb987923122659c6c50ded29ce4ea86f4943b15c4543466f948e287409a8a728b2719bc2c98aa0995b1d1c1cf4a8383c2493a524c3ad27b1235e1d788d693cf079c0f08ddc91af0facad68ded235e279ca98481190222a5c46b8a9d1492197c54f4a498ed6299454183b114912a0e541947f153d21561cb839b03de21540b44cab87d6104a541c811152e235c32f8a9c94930f2452449918d8e191a46bc01511ae2a0c34e8a370f1e0fac4c848118c1232a451b83cb14ca0f3c4088a489953099435086249937111c29b49d589de275264ac6c726b5234e0f688d29927018403180671ce90c6e18d923c93434d6c96e91ae8ed31cd44d08768991b463428691a4990f1a5c15b83c3077e1c6c09187fb0d19244e3088912849f1fa43f587e11002093a642c69f0c55320608b811b0b4131fe28084bc98fb1ad498a4c7b81120c345314c79836606a47a24c758daa1b6427787789093137c230480f874e0a1414e43f587ea1de21bdc80f10920dec639c7070a990fb62bd875083e307c45ce85d907da51723f2c7e51e5131c636d92c10db931be7978f9503563e823f2cf9d03563e42126c9f5127e09344ba47e380820b3c3f18b5c8f4b1f943d248a7806e229a636c3130db51ece3d9818302ee402a631cc63030605dc8004c639cde05e476c4c61805a052262ec11302c5316e782858b1dfd31662f781f10a72145c0b44c438b12069218dd23f063530d617d87a6973b07c40b6496f973a25bc7284c2f810201fc7a347db8f9a1f6a3fac22d05861fd2615c1711e452c865908a25040e2bca614c661165d308e07e81e30449306e0f181c2982b01340a74c1381fa0892605c16d02d60314601c01922c100360068bfd8022227257dc5af15d72bac103820314392bae530820115d528ae5158cd114e2080457d4a2b94562c940ff8aa09457081c1018a2a97f31a649b14b9b8d262e6a5f9c4a30b492fa62e185a097cb20ec4f24bdf836a4d34928841297bb0c4436b4bd580ba09ca2c7c55d0b1d16de2db81910f9a21625e7c695255d2f260f2890b81fa087a35cc90b0d721a1a5e1c4a50b3d2eee1d68a54976f0f0c20b81e114c52ed63b583b3294644d414e4bb3874247125d8c3a125f12ebe19a8416975b01744594903854e0b2c481478b8e6e1e2c8db4bab87821c441e180890eba1a5435191a097530aec15980128f07107c0248782974f02f405c80b529152e96080806903e6497a5d1c10f039a06425d0c1dd25592e7e3419066973b05f40bb8f849737182c3444b998d6e1a225c9c74b0b092e4630888e4971f1cd43c5921e971706746514b898e2e1c549984b87a01a416c77448f78d3623da5c0c50d0a912dfe34e83350ded2dd64ab871b073d2da647282b72415239634b93548f0b08ac3c288e48fdb05c43f648878b52221a489c69112252d96053931096bf1a7c8c84b5d81ca40525adc69528692d360718f7e84bf1a8412f4b29822a3de2571c031279109de03282769007018c4014aaf83a24c4a3f6c1cf11550cce3f6879900ea001413d432386660c8c06e4a9587d6105c199952895271cf43ba83131bd92a362c18e1c95171d0c3698776950725543c74a7b8b9217ea531c105243529561309176949f1ddc18681b10786048c0d24a4584360fd251ac6c326d528ce1fa87770ef210544f3c41313ab0c1c9e743f587ea0fcc06e49d18436105a4e5c5c30bf5254e04d89529383031c06486da937b035c06c86da936f021404584c29337021c04585a493274014a59498da24a11dc789439987320a2c1cf497d8e2a1c5c093444b8d32112cac8401f810e022406580cd25c6007a4bdc747050a5422222c60d088a188a3e9c0e50fa525de4ba83c9134925be0be81711cdd1e563e687948c83190438f495d843207224abc7470c9921aea9b886a8ce31134338486b90d600ca12fc60f04be189249dc0c7122124a60e481c5022e4e52493c05b029d248e01981992a8d246e7cc8e97292e394a262c4470989244e35a8688920f021c04483c492073d7c84182c720f923d686790dd0ec6437a475cf5b21623d9416790789167022c45948d383e60f02467d1730c950b160cd82c49173175c2d148b3884a00ca456c89b1f42397c0bb8f8e915704340b1489b911a39ec0be8fe8911b05c40b98ea2910f134c88c487987364c1c1cb48778e3216921a4c0c5069121d618986de90db15149ed4197832e1682435c13d03325532434c5732a7921561cd885382421c7a428c46f09123b82426c6250e361834307836b108704ec019483f869e0d440194671888a19c241ec0c701921b7a3dbc72b22851ca639588b8800701940014671828a50cc1b5834f0065159e2b3855b180119be81c8a8d0b662a122f5c5672b89164e54a85218b562a2a28ec1190236) (q (ReplayFast.packedGroup 6 0xa1c67b80cb011601ec0138089010e526c0b78919055a24cc24882751da63b547628e871d6a39bc26882f5045e075444e4275992607e467b861d011601ec0448087062e0b1c18c82751d0a3b2c736866703aa134441744918116021403d8089010e38fc7228e431c6e390471e8e35045e13440ea9470855b021424882ad1c8618cc71e44919da618cc75a42ad9926033c066808b00f6022404382750c5e18cc7598ebd1d0639ac76182c705da13440ea86d90dc21ff213acc93011602240438eff1d923a3475d8e7505ea08bc16381d5022624d415682750ff212443e88192923f55140fc8547125e0fac4a588e1079e247a497c9032a8a03340658089010e1004126c3c5049a1c5ca1b8a00920755140fc8903132223842a38967131224bc49fc975079e24fa4c4c3eb134a247ca3f828b13112646044808711b60f124b3c60919ee033c0448087051a0a4c41583c50e2e56bcaac83eb1349240e0fc86092a8a0334065840308021d0c32688e112ce0a4ca3f890292cf07e4aa280cd0196100c20086090e861934470854712ce51fc145938f13130214044898393b6260c71d82c31c81260e16382cb1d51259e201958e849b03340fc8cf7019e1b7c0148287049a347a497ccf7019e0334834892f0d321b6a126c633049924be304873f0c9a545ca6a4903879624fa470c085011250320fcc0c1002e45840fc48db8e2e26ea43bc0c1002e458229fcf1b0c3e3c9a0fcc53f03f221dc4648c5a90ef2324500485986a6241a29fc1f911b60334065853f10b209343198a012a8a50dc200424d819a033c0448087049a1b7c4c1838a849b0334014828701163af40438089049a3b0c31789f913061a3a42cc0cd00520a1c045808910b221dc75e824d1d8618bc4f789f925e219844fe48778196009c31989ef131221dc0b7808b011219844fe92ef11c227e40ae8e7f1cd921de31989be90b321643198a010c6651fc1d983b1133a0f244b34859804e032c0668029050e21640b78e6a90b3033401482870ebe21646938ec090b3021c74181d501163af421084d10a8a162c2df8859106b20c4249453f8e2e241a1c5c0cf019a022c044940e849b3acc3368ec283f3022404389990112021c0fc89830c8d07e60fc8903125e20d443b853f2a8a236c06780cd0196022c00b808900524b646368697120e0e2c1268204925f033c066930e920702240438983106a21dc29f954503f2236c065801700521934483838b040a501c126c5470ed6093413989c70a8a3aba41ac08b0112021c74985a48a7f236c01580170a7e20d443b93f508d2113c739487783f2349241ad54503f2033c065808b004e021c0b785d9071a21dc4ab453f8a7e032c01381688a7f18b446d808b010a00ac00b80871cca38d473e8e770b16135c0ec8421092620cc41a88230fa2115ca2f853f08d2393473d8e730a6a113a35ec3c912e907e60448087078624940fc947f1412022c0448ec71dc61af43368eea8d7b07e4a3f86bd13e9151e0448087272107e646d890307d6264439089250e8618b40658085004e0224043892f03f20eac2a3828b051e0b840b789b90ee6485438c871b27c926e60078087137208b47408eaf110639a24dcc089010e3a147368ecd1107220c92a8fea925f526c2a3828f1233032c04289191c8238e407992111c8d246607280e701c63b5c9088e948a8f1d0c4dc41f9932210842688067019602140138089010e07e47428e3f123224bc3b9864b1d9e0a2c753828f008205bc7628e6d05e6151a497c089132207e40438e851232021471f842109a21d0c31680670196009c76689b905163a9c020816f1cda044c2a28ba70a8d2466316836f07060e143258e6d0ee6044c8158ecc83f3264421084d12936154449287430c5a07e44dc48c18e36241a0fcc067019602140138089010e0e0c145828f02de0b840fc8e871c823aa473780410596044c2a388c1123205745d341f9810a07e416382c31c7507e6065802702de0304460891f123224bc13a80d503f2056410e8e669323526c2a88925019603040458085011239147658991141e0a2c756876b051e010411682cb05c23b54460891f125e3db40ff80d5043a3a7a507c08901163b2c0438e8f0c5a01ec75e864b05ea08bc3b992d51e19264604580851c8a032c0738f551e1210349084903924a27d450489030d7b1af43308a0e92070214044864b05160a3c170893f1206264433689db9c7e3a9c1678ec49323392c76d82cf1d61240e0458085011239144818eca924b1d0c308899091b7236c49289db1a461d0c68e8d278ee65512691c9db1a46266c692c0cf01961762691c089010e3a4a4edc0871d1a022c4ed4d1d81123b240458eff1e0e191c33686111411249639f87530e7e0224764808513720a3c14589251da60b8475582c3118126e604380890c9a260e38d83c4924b032c01383ab02de39d40448ec9010a0a3c1458ed305c23aac16189251231236e68e8c5b0cae348c06580270756236c0b789831cea05744dc4c5b8cae27d24edc5a318b6276a691d47f0ea6033c066802928461d0436f82871a3f3c1c3188eba9a3b2804065802711922624470816f1cea05744df4d198d3e4dba689c9e324ba1302687c69f0c45340e14f807905d133fe2238e9916bd33f601981a32a8d170624d85c10b3d33ee350938899ef) (ReplayFast.packedGroup 6 0x1fac3f088711002094c3338891063e0d743a58f2508060fe41da4d6d890627ce4f98f2a9ad703bc0758d639e3226ec7194d559ac235526a6c2f31a99358606c84831e4e11dc9588f289abf27e47924d5ba6063ca25d3c4d909aa2e9a6aacb931c65354e6a78f20863738cc792840705e203a44ba8f1b06360b0c78f91451a4d354691e8f1a9a9f0a3c7914d4d8dca0c7a691cd23247126fe9588f2684ff01bc00f80dd269e0bac18783051e3e3c74790822f04fe09ec07587f1103612249638f2d0cda26fc7954d4b8c865192691c03b1a45351e17882ff1e423ccc08384e3249926ee4dd8b9385263c8a4ddcb9313764a5c4fe49bb93763ca25c9d2971e4e2e4c23f8f2e97273ccc6a38f271e3a18c45218f1b0a7e51ac23d87f11e5a21c42fa8b930ccd351e3728a569a8b120c23184231e4d26ee8b1801d2a0d09fe00f86330c623ca49218f32801f076c031837513761eac90987eb001e09fa4ddc0090016525218ec6e701e60bac187830b1e3a3c7c4dd8f1b23fa45f418e4d4385d60c0c1828f1d1e4a08bc1ba87bf84fe1efca2c4d419a5a08321c6c1cf03a23c541c68f2490a7047c4294d37845a0bd413d4d3388e23cb2697c40b1e8134b60bb816e9a530bb49ce4d2788ee3ca2692c1f30ee61a0c3e34d239e460a2c78d4d1f93723c6a07fc06901fe037268ec1d105e21e9a67bc0b10176132c26484cd099e3ca47958f311e66022c4f189d513323c82637c2ef05ea3c849298f1e98b7138c3b985ef0bad2e9e4c48f28974b10bc8a74429885246ea57fc06d1b7248f403a8f1b006a08dc01e803308523c9a1c3cf23070e3c52570ca0f06fd05be0b78f1493df135c4f78f30957300648b14a8185e23c9252bcf2114630a6c7914a258c6609ea507c47108ca38cc94b8f26863b0b0c18e4a09870e3c8a4fec4691e4d27e61c18f2293eb0204a6c49bb88e226ea4f9c4a91e4d27be26884cb1e563cb40458ba493b71b94318885b138f020403f8f1f07763c5a42dc2ef00ca22743d787fd045208bc42d82c11e3e1ac41dd8669076e48d24dfc4e500de4d3c78f822f22fe0b0c78d84a91e4e120c4ddce3313730a6479149a5a2e63ca24ccc1e709d601bc00f89992636037479680fd133b122471949998c863c74177862d061a1b0478f8081045e22748af8f2d132313244c4d1731e5525de78a939f249525d61458f2292cf132c26c8f2d1e66459c3b98505255525860e5816c92b704e4794494b8c6e107426c84568ae715b42bc857314e924fe34e833114ad24e636b82a4926b416474b817b1fc124ce89c8c8e925f05ec0c081831f05247e48f82cb05863cea48fcf37058e3fba48cc8a71501244e4898919157204cc55a4919825a04bc5a149139462285409a8a2c921f190c9e64909a98e3b7a481c5c725f523e602d81508fcb1f9417348ef83d6049a470c8e10c6218cc71448e19c0e18bc70148c580ae32fa460c1a1135122fe1e281eb077d22e65128aff02662b62453d1e9289a2b82340c71b0d020f122eac5d50d7a0372445c8d30bad216623d911e905f3c4423b912090570514a9a47f9850a0a8a2bbc08b01124afa293c50d0aae149a00fc547003e20ac3fc41f98d3e216200fc1f927ee007a068c3a32389007e41581f9003e1d2c0428027002e021ca05869b0a8e2314479814912b615dc068882f12c221642c3482f8cc6007a068c0d118dd20ae1e8882b03f20214043882f0382222a417c35d03f2009c00b882e91170f241e788f9280e23ba415c01f0cca20aa42cc447136d20be9fb8148905707e41e893f7121107e600f854703f21fe4415882f0cba27f43048ca9079e24e2417c1f91056007c33189f29057199400f47f9803e19944b6438ba80e0224483954500260fac38d8913071507e63fc854703f22cdc3f2882b010a022497047e5802e00a43f241f9966e151c00b8029105e07e4139482f8ff2151c042808905c220ae9c983cf0796252a3fccb370a8e030400b8029280e09cc19d9545081a4a4a3f2c33104e51af606780cb0116021c45c44918912120c7e542ad85960b1c7d3401f855a007a1b9c3310ded0ab6067802b08b5091e38b871b0c8d007e2a3801e83f3021404493f0803f07e400f8975048e0f44487424783f2007c123897684eb41440bb9002849b05cc7db4247834e07e40428089080655149fb840d081e091c85a90c11ee60bb416388a6848f11dc0fc40cd819a032c044808710b210041e1401f848e4fdc12680cb018200ac00b8225119209d4156801e862f11dc44542ada93617c46f64275819a032c01384010e7a0fb41b94247849a032c060821d048d09360448087133250da123c017004e05240428087048e11dc1564247802e009c0a488bf11e6091c1e488f8848f032c01394a3076605bc7cc41f990b207e413a82470c1232a412680cd01820d044158289132109363048cf7019e0224043954507d60f1438b833b2ab1091eaa281f9018203341238275049a0d0434c80cb08020c5c14a8490862f07e413a8317019a00a4143947f14023adc3198ee0849b07e413a83170112021caa283eb0499091e0fc86a1010a02241234317810a022418b86a1048d0c5e14d8547062d12464608624862f022404383c52b5e24fa13ac87704e90ab67a487e484eb247c2a386bd03f22384aa28903125e0fac48f80cd0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c54010802700924b740838f25249a0dd478e42fd87763c7a158d2d109be3cb4064801922c2267213fcd4f1e3907f60818f1902ee478a0e6c7cf0fd608bc0e0c37504f102fe01781cd1e6609fc6af80bf039a3ccc1888f1d03820c3478f91d706de0bf20e0c0bf039a3ccc1888f1d00ca047478b830d1e3e08bc1838f211ad6070406d807f05ea042c01787e90fd6481c3e687ab0562064c268866903f909fe05f81cd1e660c4478e830d1e3e08bc1838f211ad60c4c79280db023a3c5c090811f05ea36e431686391e5235d43f7827a839b02fc0e68f2106020c0c78f8f1d04fe1fa418f862d23f90c7e13f87e9017e073479083031e3a0c0478f822f12b602fc06d845c84ff047478b80bf039a3c841808f1f06063c7411781c101b60bd4085802f240e1f3415881930cd219b40fec589094e3caa0e6c1fd1e52073478e80bf01b600bc141846283fb073478e81fd1c66018408e8f17017e0c3c79283091e3e35ac0e080c700fe0bd4085804909b21ebc82f8787034e09fc2018407043a3c6213fcd6b1a9907f605f81cd1e3a0c3c1848f1f1e4a26ec78c84071ad61fd41468f1a83e335ac31b94b51a3d073601786411ad6070408e8f1700fe0bd405f80db005e012422d8f290c6e22541b7816c838302fc06d80c7023a3c5c0908021004e012405d81d9039a075c7988f191e4a459c4dd8f331c660704794847108ea11ac7968f2f1e4e484425485a503e10706024827e817f00bc0e080bf08b63ca205fc0bf1e66009c01080490382037406f8a091e4a18f478e811d1e2e0bd431b84d903f902fe08e8121023e36e42d380bf0d021c7a05fc0bf03820e1436e86e10092047408f8a091e4a169c3b78f2b004e008406e80df1e2e0bd40858391078a1004201833f1e420c7c3ff87cd1fd635ba1c2cdb9023a047c09085a70ede3cac3168639070a3ca23b7c6830789169e05f81c11b724b9c36d4385804e008402481c101ba037c5048f250c7a3c7408e8f1705ea13440fec1fd039a2b8478c41fd80fe22541b792a2817f009c01080490382037406f8a091e4a18f478e8065023a3c5c03f8121023e0bd4085802f1b721dbc3b9871f1e6207640fe8f2b09a602fa0fec67f1ac502fe05f87d11fd507061c28a091e4a18f408e8121009203b46a58f2d09be138426e8f290b4e070471980eb01d23c8478c840f242211d479741c19e2e03b479684dd1e561384798858b09be3ccc4dd81c10c9626ec78c8f1d01da3cb426f8f290c6e2c540fe8a90870b28247928d771e460e144b04d77803235e427284dd1e523cb40648d769af3047478b807f05ea131c31e8f1d00ca02fc3e880c9021600647958feb1e6213ac2708f291e5a35de23891611c6535d60eb82f5021600bc11789f523fa064c26887e90b123cac90384a70cd20ac26b1c5a1094d357ea328f289a970084013804901be03b406e84e31e592ff65fe8456941304741ea86df823e0f02320c4cf09b23cb48a78f288c7b282417e463b8c7a191438f42fd809205b217ac02705d6008402482fd0c763ccc01682f50dbe0a1c36480dd0c823ca42378f2d02022a0623b8e328dbf0bd46a78f2105e2357a320c2f50c8218ec7994641805e352a31dc63b05e90bf617a82fd1e6618ee1798d528a473fac79542fd85fa138c2768f2d067b11bc79442fd804e0bac010804901ba0bd40178019005a36e4a9b82fd092e0a1c36c86df067a0fec5408f20892f18ec32042fd805e009c01080192a6e0bd4175810b005a0124090851b024a3c542538f171e560bf431686431e520f0444192a11e610bf614385230dbd0bd605782eb021600bc00c8021004e00b40248f1d05fa0bec17782f51e663c947908f1f18de3cb46b18fe501ba03fc78c8e332a6e0eec78b8497057e0b4419b8f1b1b761b647988d750242146c78a84a702ee3cac91e87951fd535d66dc86391ae311c479444979e3a0bd478f82fb1e4a0eec6b182fd1e66012424b8d6f9e6234963b98d250a36176224bcf1d05ea3c7c17e8f330d063cac33482fb1e4a0eec78b80bd021600bc2c58feb0faa20dc24b84212a0e3ca26b1cf1d05fa3ccc2768f2900420944637c2fd1e6601242718c6e8f7f0bf42a286370f7d354626784d909aa3cb47948f2b011622026a3c75f1e32073c1b780df01823c84024807102ee042479183831e4a351c20383e1102a1e5c1458d509aab26ec78c84ed1aaa18b42318a31884628c26aac2ef01de08ac13d91dd1aaa3cc426694571ac3020c4c44d55a57628c623d8f26937f0c1c90d48719e3e199e04082c30ff914fe52b866709c2040429f8f2f0bde142434d83150ded199e03484e10202012400f853f1e5e17bc2848a350bad14fe29f84731e5114fe95c842b084612fc95c801d22a10fe68ee899480933584024425388fa26fa024ce3300923ca406c80c508b603c600e916081db03b40788d6280930124128c46f1e5901260248f211ac228c4719404981b203140248d551e3a0bbc6b08e3301ae49948b092630a7e321400d801d006a3c6c115825304f61fa43f0825105820b0c78f82bf0d2a130c3418f332af21b946bd42538c5a18cc12940499ac238cc4dc804884a7454c79440498dc2358471992650a7e355478e8f1b04560c5414e8d611c6626ec78c80ef05de0314793804908d23ca48b0801d22a618b413d87e90fe2) (ReplayFast.packedGroup 6 0x17447998f1f0c6e2654a6883dc83370ac479480bf1e2a150c797818f1e62004478b8021004e09440e781db1e323c944dd8e3303364c6c699419b8be2031c06d927b22ca0fcc0cd895884a3094479282b11e5211540f88f1d00223c5c17a89f505f909461588f29017e3c540f88f1d06ea094479980ff08aa0bd40f888951e39094612881f11e3a0ac479482f50c6e22541588f2903e23c7431b86a5031e3cc40088f17005e008401380490102020c0db8f1f1e56139c2cd84a701ba0d24342923a84a307c478e818f1e62004478b82b11e5200bc02480db04a202040418f1f1e560c342cd84a71e6617643428637247606da128c1f11e3a02fc78a806305ea1eac3f582511e660c348eb8f1e84a30ac479482f50c6e09f20f8c18f1e6207c41848f1f06223ccc04082f506063c846b580bf1e2a018c1878f2503b61ec441b83dd0f4e1f643d788190f561ef406d810b0092094478c840707c247ac43f8c2b052638ca1f0c1db0ba217642ed875f041a05741f043dd80223c5c1588f290b12166c4478f2a84a307c41848f1f01020bd41818f211ad602fc78a8063061e3c940ed87b1106e0c4479980db031e3cc40088f1705623ca41ee85431e5e17c412891651e56162444743dd937638cc0f883031e4235ac05f8f15061e3c940ed83091e3e020406d80c7031e3cc40088f1705ea042c02491eb273e4a0c2f8819b0ba107c60f882b1067909462738ce883e3063c79881cd00223c5c1588f29017e3c5403182f50042009c0248f2d2636138478c80dd039e0404719817703e2150c79785ef0ba216242cd8f2b0106108441a87a883e30ac479480bf1e2a0bd408591eb010611ac4f941cd8042009c02480df01da03742708f2c831f063c2318f1c831f063c78c81cd1e420ac479482511e6618dc05f8f1505ea3c8c1ee80e903e10f760ee85450019063e1288f33039a3c840088f1705623ca405f8f15021606640c783051e4a0dd41f1927d1741063e0e68f2102060ac479482511e6618dc05f8f150092063c1ee83751e4a3c8c205821c84a3073479080bf1e2a07741588f290a8a004478b82f5021601241838d4b01fe484c12883751e323c9420781030332087207fc0111e2e00bc07f4251839a3c841838d4b017e3c540ee82b11e52151417a810b23d605dc61581f1853638ca0e6cd6b031f02fc78a81dd05623ca42a282f5027318cc00640ff8102020c78f8f2b09d21a0c0d184a6801b209c006845680230ac479480bf1e2a018c17a807f03aa118c78e80ff1e4207346b5862d00223cc42a284d70f6220a45fe4011831e3c9401380ff0042073423180bf031a25f41588f290022259c326401180223ccc0c78f250ee6009c07f8f21027200840248d6b03e2037405f8f1503aa01fc03182f502161ea43e681930b120d220c7c0ff1e42118c78e80bf1e2a0dd40c740ff80223ccc2318f1d017e3c540ea807f05623ca417a810b0042009c02483071a9607c406e80ff0206041c7198f191e5a05dc2658f2310da200c798836f06ea34bc79241f180223ccc15881f11e5107360088f3305623ca40e681f189c609420e6c18d005e0064010802703e20ac479480bf1e2a01240c680111e663c8409c81cd08c63c741ba8f2509ba3cc42a28027004203746b581d505ea01fc031845d0f6221743d487cd021600bc291875f0b7e16242c58f2b0d06129a291c83d0d06148a26ec02700420374017801928c254dc69283c488bb02fc78a84631e3a07341ba8f251e4204e40088f33031a0ac4794802f003200840138049098e135c26880dd1e623caca30868303e354dc1e241cd9e4204e42318f1d05623ca405f8f150042009c024818f1e4a073426384cb13de03741bf8e3310de3c620e6cf21031e3c946b580111e6602fc78a81d500fe0ac479482f5021600840138049242615142a18f311e5e459c95b946118b64a2a0c7c1391ad6118c78e818f05623ca405f8f150042009c02484c709960374796810106fe38cca798f18827335ac0088f3308c63c7405f8f1503aa0ac479482f5021600bc02480db06260c347928f1f06ea07342d3819309ae13442c48f311e56129c36785d88023118c78e80bf1e2a07541588f2905ea18dc26c801102723c846b5863906ea117479241398022036c1588f2908c63c7431b80bf1e2a0754085804906020c1478f8f25045e350c1ba87bf0a86222431c8f311e5e1fa407687cd1e5a20b40c9401185623ca42318f1d0c6e02fc78a810b0042009c024801101be03b406e8f2d09c2137479888831e5500461588f2909b2118c78e8637017e3c540ea807f00c60bd43d787b123ba20a431c863d1e4207c409c8e330022001422b815d23a918f605f8f1508c63c7479182b11e5213640ea82f500fe018c3d791dd0c6e0a54a358f1a8c730ac479484d9017e3c540ea82f500fe118c78e863711290f761588f29017e3c540858021004e012406f80ed01ba3cb427084dd1e6240ac795418f85623ca405f8f1500fe075408582f52426150c79785451e62018c3d788190f521f3455783dd031e3c6420181a72501169e1588f29017e3c5403f81d502160bd490985431e5e151479880630f5e20643d487cd25ca4a6c0d38aaf08064a0478c446385623ca4791829315011176182830b1e423c7c6b589f487232e4c78e43859e4a4d3c78f431f817e)) (q (ReplayFast.packedGroup 6 0xd401d8f1b046e003c06180c100d238cc00680330846349a0b2c0ff017e3c5479281db00d238cc030800f01be0004006804923aa34b478c81f106fd04e60348e33007a0592000c0ff1e4a02fc78a800f0186003404080830002002c78f8f2b02723c6c11c8bad1e4e05943c987e7038225d478e4165801e037c0348e33001a012423e807506fe073209cc0831e5603fc792800f02723c6457089a4827301a4719807f1e2e020c7958009000202fc78a81db001e037c006804902ee101c986923d034e1e4c3cc87fb10261ee43ef8f3110fe35042d783de81ff02fc78a8f2503b6003c06f80c300d238cc006836f01fe3c7409c80810106002478f8f2b047e05947938bad1e3607c41bf8f1902ee05860b091e12479059600780691c660594790810708fa3cb20b2c13900120dbc05f8f1503b6003c0348e3308f60dfc78c817708a6058209cc36f00d238cc2448125801e037c0348e3300c23cb41bf81071e322abc79040ff817e3c5479281db001e037c0348e33299e02fc78a800f019201a471980bd82ee3c641bf847d00df3c9c9588d7080db003c06f8138801f09f4794800f00da13ac0cd8f3080db01bc796827d1e5201a41298e32801f01bc79680691c66003c23e8f26801f09f4794842304fa3ca422d806f1e5a003c13e8f29017a01b478e8d6b09da13947998f2b0dce020c22f862d01fe216c792406f801e09f4794806f017a01b478e82ef00d238cc6b5804909be059400f80dd061a3c7c0b789f50c5a120c092416f82ca09f4794806f09be012400f80dd062605ba0b2c27d1e5207440b28f2b1e6609f479484df009201bc13f816f269e3c7c336806d1e3a08bc05e82ef073a47f213fc1651e56020c13e8f2909be003c03780bd00da3c741778d6b009209fc4fa80ff070909fe13e8f2903a318b442440ff801e02f40368f1d05de35ac006804901fe22520b7cf2509be01240ef81d11e623c64962915f0be61e3c2eb416584fa2692007c27d1e52003c79984d51311003e007816f1e61003e05e806d1e3a0bbc6b580691c6602fc00781651e4a09f4794806f0092133426d84d31e5a3ccc795831323dd003e05f8f15098e09f4794806f017a01a47198049174e3ccc13f8f31099a134c7968f2b23de278c00786c1250a3c6213fcba71e6605be05f8f15017609f479480bd1ad601a495d8f2708f63cb40088999279905661b7800d009205640b740ff86ea03fa036c06d04a307c4796406d80da0c2478f83111e6602f46b580691c661b944ba8f1b055e19b46b6406d856207c4796806d0092137c00f80dc83e301a44ce40bd817a3c820e6cd2d1e3102f613f80bd003e012431886331e663ca4183920c817b01a471980bd00de349a05ec1f11e66007c034804904a2353c78e864b039a494406e8f1f017a0c1404091fd1e4a1fac0348e3309063c9c95d8ba7206e3cc2158cf2904fb01a4540425180d238cc0e68d2700d2351471941cd803e01a4719804901b611dc7948881039907c600f80691c66012405881cd89123cb2034ca5713720944799801f00d207347968101009207c426f80dd1e360e4437282eb1ad626ec78c8631045609ec8bf87eb0586200478f889106163c92128c01f00d207347968101009207c426f80dd1ad626ec78c830d06263c7c792840713721fd478d41f19e520734796926513f907361c8800d009203fc19e89bb1e32073c17780650dd235ac6b089910f5e1e1c4488f251e46276c14c8f331aaa3c6a0cdc1dd017e3c520c7cf2113f23c940c780871e69063e0c7838d06de35ac0068353262e205440c879723ee2bfc1c98f14831f05dc1c341659e2a076c4bb4125a2b23c9a091c60b0c5103fe0b48f1481db005463d40bd9c66349c05e8e32817f00340248168817b03b4796848325ee3c9a058c107137d004600a8010815b533c78e4011803e0124008830724c1004678c8e331e42003c263804901ba004478e80b1017a351c05f9327015a1b7205fc4c70092175a05ece3302ee0c6a058cf191c66004478e84c70092003c3b985d71c66012499392b7015b190c6934011801e05dc05880bb017a0034024886f29e60dbc7928f41080600442ed93271a824adc3ef862d066500463b984c70bad003e18883131e3a53cc792400d809236e40138021005e02fc78a82b11e52004478b8123024a003426384d909ae13442658f331e623cac796859b094e19fc38f876d22aa22f478c815f06220c1c1898f1d1e423c9429f94f31c6500360088f17017e3c5417a810b0042009c024818f1e62066c007800d1e6603fc27780dd015a3cb41bf926b02023c647908e3302ee1e02056c00f031e3cc40e6819b03e23c741588f29017e3c5417a80ad1e32073c09c40ad8562283c794400d85623ca40f88f1d0c6e063c798800f039a066c05f8f1505ea0084013800d039e3c644dd931b1a6638ca007c19b03e23c741588f29017e3c5417a80ad04a23ccc31b800f1e4a0c141858f211e3e0c748fe8f2d0fe220a49ee894b13e502b606d819b03e23c740c78f3105623ca405f8f15021602b40768d6b1e5a3c8418f8307060205947998f1f0f8218dc1fc4251833607c478e80bf1e2a0bd40858313061a3c9478f81db06ea495a0cdc1f11e3a063c79882b11e5202fc78a80490a863cbc0cd80ed1ad607347968f2101b617bc18f83070602) (q (ReplayFast.packedGroup 6 0x16bc4bf47d1a28e004a3c0c7210f01166638e87152a3616648c347cf8d460ef46b395368c332dfc30c822e8f9b1cfca6a828b28f51efe46f933c8f670ff41e147818eba1e0434f86a3004630fa3d8c39f1eb20f023d5c92905d11e3639f860929aa545ca844787aa92313a3c0cadb07a61d743518b4e8edf1a8c980476d89c601a2373d14b0b3d1abe097878d0a4d1a36350832d13fd1a1626e9135077d1a0622780570981199e3338d8f0d5a3652333c6a90d56362a320cd931b361a9c6cc427584ea3b7231ed05d201e05dc775463989c64c1231bc22b049f0b3c0728041049d18a600e914e8c33138c9ec9359020a01a22f9c68d0d0e0c3436e45eb94e61bf22dfc5eb2b8e29d42b18cf08b4f14d41f043dd87ba247c79c4591820608921bec15d06f914fe0ce92348a4740fc7fa81771d6d1376187828689b307ac20044d5875e0d9c38b875487c70fac1f1951a82471a4c09144cf81761c645f944c7a51e4afa231c339083111760f98773038a13bc0ce85d888a7073c105440d825a04cc57443f98e86171c368877487c7105420989d50eed0f8602d9319089d0f76046891f1fda0b3c7fe43b7885e116a1cec01b005a052a1c9c0c724110e4601680311a32113a1c6c36527290e1e45c8387025e04d4526438794f204b460443858a8a115a1c1c7430ef10dfe2699396838f016402a81c686931eb443a83be867b1a5c95743338762054a18fc11703490c7608b81e103490c6e217845e86170eb4a53430999a20f2461d42fd9456088482c42f58b5a4f842c842b18d221a5c1a042af91fe09f4331865d1af509f647f827d1b0909fe385914684fb187447f86ae84f3186405d42778d2e0adc173418f8282063a136c6b70eed094e28a897a84a30ca465942378d6a2e42117c69d066a1bf20fec6bb25ad07c6a02862683a3112429d41cd976201645d9419b84c2219a0c8c6a305d1063e136938082df00bc00e814882cb0594097813315b90596581812d1819058659c812d18a505668048fbd02e63b9209cc1ed2c29049619a8412821313ac07d40ff8f6624d207dc1f30bad02fe34b82b70d1902f65ad84410066186415e80bb89464bd2056c0fb015101be0f094a7022e5042036c6a104ca5352034c31327a501260a6891a802304341ba8784800f1334073858b03221f543e888370f46124c0038090801f0c1c3788340801b1b5436e84e90d1900162a28fd680071a5498a400180023c746a780691c663c840018d268003000400780c318de0942001c00105e23c941768f1f05e63ccc1778f1d13f24512000c00f018600040018cf706fd000e0008069001a003c08480031e5600144d24003817e3c5403484d509a6000a006c011000202ec05f8f15001e037c06380691c66012408381031aa23cb478c8f33099a00340bb8f311e3a3c8c69794cf1e49004600080bb017e3c5400780df00d238cc1b780111e3a07f4000836f00223c7403684f1001e030c0348cf7021101b605f8f15001e01a47198f2d06fe041c78c886f1e4100461b780051e5202ec05f8f15001e037c0348e3312ea3c6c0068f2d06fe041c78c817702c247dc0c793450f0e00444878f328023003c0068f2d020e3c841bf8f190dca22441dd8f24801b001479484cd099e3cc479986432589001605f8f15001e01a426584d909ae3cb41bf80039e660044798400180063c7405f8f15001e01a4719800502ee3c8c78c828b270200045708f28800301b400080031e3a0014006800f017e3c540348e3302ee3c640818f211e460e0c206876105163c6c1bf80df00c20ed49ad91450dd221c2036c00100063c74002800d001e02fc78a80691c6605dc78c81031e423c8c1c1840d05163c6c1bf939f01be01842f88f4104423ccc37386671e3e0edc238960523123ca2006c0691c6602fc78a800f02ee3c641bf81d51e2e0ee46b8800f017e3c540ee8f3103aa3c5c6dc92c5227618ea002c005001900f61168d28801b00040018f1d138e003c06f80691a4638ca001c0691c66000c78d822b001e037c000800d0f261f9c13c806d0fe600f47908d291e3e09ec05f8f15138e0eec13b81d51e2d01b60018f1b045600343c987e704f2000400780df00d238cc0308159138e1e9a006c0031e3601a4719803b017e3c5400780df019202f403a4003817e3c5400780c300d238cc006800302ee3c641bf847d1e4e01b48ee806f0102020c78f8ccb1e5501be0348e33001e02fc78a81771e320dfc23e8f2701be515c79892bb1ae101b600780bf1e2a01a4719800302ee3c641bf847d1e4e017403781031e42000406f827b04f218b40ac815d00da3ca44ed8a3128ca3cca037c0691c6611f4793800f018603040068229006611c42118f28800700044e38003000b003c05f8f15039e3c641bf81dd1e6201a4719847d1e4e283c95d8f28800700f479080bf1e2a003c06f80c900d238cc03087ab23aa000c3f5800504f611546ad403d8002271c05f8f15001e040c78c81cf020e3cb406f80c900d238cc03091d5007a01ba000c0bf1e2a003c06f80691c663c940ed80011e42040c78c8177015a354c000c00f01be01a47198061017e3c5479281db00021e9c3c980ff019204e479381651e3a0dd444a81250c5a11c42e98f2882cb03fc05f8f151e4a076c0348e3300c2003c06f80010f4e1e4c09c8f2702ca) (ReplayFast.packedGroup 6 0x32aca9888c10672087a571d54506722e2a384ccdd0e12172457149a980de23de2e188f680df0fac4d483ad00de54c24ccc0131601005600a899891fb005447e451b802a146a19ec01506790f8e00a83e290030054400494b802a252a12bc01504ad25d600a89748f0f00543c3476d802a1db23fac0150fe91efe00a87be8bd700542f547cf802a1f3a30cc0150c312e8600a9258898f00542634391802a0e425cfc0152891236600a88d883fb00540fe4b9b802a47ba214c01508512e6600a8bac816300540584069802a01a2582c01516092e4e00a8cfc9723005499045d5802a17525c5c01524b50fd600a83f4934300544d047d3802a1f4a191c0150645298e00a8a6296df00545ef4a35802a28d24eac01513a92d6e00a8bb692470054491484d802a2132435c01510d522ce00a88b2836b00540da483f802a20fa338c0150ce1057e00a815e8e0700543814b51802a2dba339c0150ce52d3e00a953696970054aa348dd802a237259cc0151a31216e00a885a964b00549a74b15802a3f9219bc015066d2c4600a931c960f00549b24aff802a4c9a577c01522cd2b8e00a9260867f005419f40dd802a0372019c01500652b8600a913695bf295c4724adb8b864dea384c0150e112b668a39241004521c635b85c3144e29d4917871510e20eec5f44ad78d3a0dca519c02d2c1d258600a8a330672258233dc67b0eb92b163919240955f00545f981a326f6128c34883bb098e1a2c8b38505013302642604449856e482c05f40bd802a02f42248b5a953b2e2c37f40bb81760eec5f940bb8d2a128c05d868b0c224ada548d37b0e3229fa540c19d17e529fe25180bb0776168a53cc015067a2f0c0194a758b861c64389859f0cfe289a539c73d0af6030a52bc015251d030e00a85c32812030c5134a4f8d8e2e42513c5c30ee9063e0c78a26875300541d4413982721a1a522c09b133923dea8d870b0e2a167c47b875c9463170c2fc4a27802a3afc9b682b50679283e363943c941307840dc821c940b110429b4843802a0504421485390a605a24ffc695270927de4fb836a93fb05dc0b88d9e93f7051429d49f987da15eca5849f78e3a14ea0c8c0a7032127d61a68a0493e705144f7c53b0e3a0da2218c21508610af615e83c493b7016cadb49c7957e309c5a549c5958a0f445a843e387d655141f149bf973a4a8c6f649b98d3e111c7fd4527ab72153a068c12f0a4d0086017802101a24224433496996222c2c2d98b2491fb021c4b448f391e63dd40798f6a91e7039407390c290b30144211885922c123c634f94d490b3032422d465f88d2216228dc71f067b146c28c803283eb040c2078340824717fc0f385f681871de42fc876d0bed025e5808697012e048c30880c311fa1adc1b94123812e2c0415b88e510e21b1c4dc409796020adc47988f10cbe02fc04b88bf06b6048c198889f0942095a091cb010cbe02fc47e833d02462b5a04bcb010cbe23944df81f5137602fc15b88f311e2100406e83bf07860d6c04b81a4937f1b2c35d89b9818623f232fc1f516020adc34b871b0c220efc45f80c3080223f418983250d16267425686f883eb2c0415b869711e623c41a981f5077e0fdc32f889f04ee03e406e89bb0c22030c47e81fd13721a2a4ddc0bf09d2239232fcb01056e0d4c1df83f703ea23c44dd80bf11ca13a49d2865f11fa0cf41328ad68cbf2c0447988f1066e197a4ddc60b0c222b5c56c86551192282a4dcc89f093a0cda061c0c315b1197e04f899c81872c0432980c2867b2c0419e865f1415048e580826504ee12c409140c3846a2b5a04bc32f133a025c44f80c30182129412b953703464e0a4d2c3d118811e5643f879512cd09361268edc933b0adc93b4999811227124cac5410ffd264606280d90a11262689c91411e9925fe0ae8ad092fb170ca1e497782ca289c09a8a50855b0ab40004975aa6e47024b3c03901d205f403a4667820e1422320c6670c8125862098a450831256e28089598dfa130407c86ee92ab0adc5cd494b8e3a145428b867326bd24e638b871b0c911bbe26086ef097919461db8650926b326c38c8b5e923f0cc4acc9349096e0ba248cc1791c99229e4538919160e04b460848df804e052246bc6631979095e12b8263006522f645e8adf025e04b460748bd94fe28a409a8a5282c3058455948b98a021bf244ac2fb05ee424a448ca9d14da080c513488f879231022a4c6631655144628885b30a911db6082876c8fa349043e845558aaa474a0e0c2fb038120b639a8eb88fa7151c46b46b98d221ae2011c61d0045035630e80d48f1f20b43c741d783ae1f4a446c4d129411fbe38687ee8c73041c31c400f820e003a1c5d07f0715222634d8c7e910713a45cf487f83522e8a438c69117310c760dc831c90df1a4c979486d8d2231f242ec07d185d216e0158ae2887f156421f483d87fa293a41ac0e513f50b2639a82c8905b52244aa4829803241221d2c17511190aa61d282a8904f17345774815884610b429d4813a2e64bdc260480392720a8a09cc59b0271200602c91bc8fff075462e47fb85de28923fac1eb269d1ace2cd9170811f03944fb808e83bf077c3b186b28fe7509c87047f18af617da3f7c7130e360c6a3c3c143027a23623c0c787187e1e043318c4e8f0f1e1c59b8c4c8f0f1b843c087868fb3)))) (q (q (ReplayFast.packedGroup 6 0xd5e33993808507031c14186ea84d74884009424b84ca1a8448f402184961d140108723003e11343058693135621bc8bd826b06ae1c7c09083fb073109ae391826a889b092c1fd844c8bc703241a0444d92ae1134125874513521ddc18694ec8ae3519496487748887110c687444d84960084a8986d300da11349a394ec889b092c0108745050a0bf4acd43238646274217ec6091439094e2238d0e84970bf4125895700421c8c433825306bf19941af41f184d207c217ec66505f90e86570853685fb19744ab83a1049600841e88b2f079e0f245e28cdf0d4209948dc8199089904f634f89b9190a04f417e45658a2e096a2aec87917890e8612580210e46094e30482531bc625ea125c6650042255c125872d00421d1c142947b0c121d344bd424b8cca0084125860b1952255c1d083cf0cba2f121d0c02110de182c407424b92ae201c010885310120e842b883cf07920f448ce824b19be2cbc5b18d5c8743255c40486d510a60d7468b8d211a3647cc67c913d0aba159444b8d090f6e1ca41d083d50b5234042f18ca5079a422c58145e3874e4cf40a681650bc5214e40489570cba2ab219ec33d0b3d20264ab80210e461d1c30482852a2651ec276835310a51d362118d0e8e5b219c1afc65d188d092e396874d112e44fc44c8873107604cc463835f086e092c31586270d421c6c5e9946f179509ae1a9842884b709ac12d803286bf1d3444c883b10122b9c1af4b75a72a249c31341f1803e189c0f88b2d8c1a183c2ca48538e8e26f4636885319592a6606c84ef217911162e285fa85fb1114391801f0c461c6438982fc94ef11dc2378e5c943b110ca84486784d2219a4d2c59321e9256e59081ff04062a62205c3d508164ddc3db444d803e18ac312844d1721235e00f88d692af2cdc01048d780662e4422194ac824b52ac00f8b7f045e1db409248898a0a13f406e482986764d22407c44312f5142e2858a1d19e5073632e8cd283370f244a640218cba198c01081cd26fe30f40cd93c690030f246254771879230620e6c1cd07ca1dc235fc65d1afd0cfe35286bf0d821edc19f80dd07aa54523fcc0c52b551ec6026853a8e570ad417146778eb61bf22f5c69b12b516560a389568b1f175c0f685a48a9f40240bb8ee48a0f1a6c2808681111113fe09f88d8873f007c34d8501246e17ac5db43978cc6327a17ec8010a75013e02e959280430e5c41489a50ac207342ca804f072e20a44d294cd112e223c2a78021050a1d1c1cf89390c92192c17e86770e3245cc27f86f50d3a167ca60439f8e8e1a943db83d50f610e5e0e6804f0792163c2b081cd009e0f242ca839700420a142a78507073e1a9417e84ff0d5f2e8c2fd439fa37e225c422913f0b1e1cac3a387b72a1a0f5446b839f0b3e16848b98f5916e9153e14285a90e521a9432584eb05f9141e8df88970b1e1d1c28389390c92192c33b871922e6167c46b4507a37e225c422913f0e56073400f86a50d7e1b043db950d173e0f5446b8507073e065c06e435580d6167a17ec2850e8e24e4324864b0e1a0eda0aacaab1a2a1abc596404f850a1d1c00f83a70676186440787f9009e0d5452185e904e50086142874b0a9e16144348021105221a44d2815514d90086447802105f929b63318c30934b198c60b488f8cc631121d1c3cd15a10bf61d182fc8a9f0a141e48869072e153c0aa858f8cc632ba2a7c663198d05568df8897108a44fc395858f105a16bc1ea86a51272055432543ef8cc634521cdc663155505562288cad02aa153a1cbc66319b50d560168355072e0fbc1cd487987a62cba42dc3c914d9073633181cc8e5f0f4459746758cea3032288c3c9183907360e6874b055d0e862d9872f227e2114a5f862f0a210736447866510f2007c59589a50e8e1c9c1a583a1039a2ecc42d82851761255e09f8032911f199466b8879079a2caa2abc3e50829142e2b2855714ed0e7e3a3850b0e321c744ab839f08a205542a648798e960abc627866519ae008444747b186a61ec2010c7470696007c01083a3050a21e2582c4ef160920a61d1882887df0fbc0b44c4f87ca0e9c8314c4d87a62ef2564cac915e130fe1e98bb897eb0f341e88bf4905345dc133819b0e4e0d4c00f8747050a0e6c41483a911b210bc4ab4bb186962ecc5d88115073515762d7855d0e512ec63398bb0987730f41e88b26985f2c7c1e88c309857151c1a69183075a462c0d08b6f0437086c2314c27869a460c1d68c0f84ce462ca538bfd822e052a5efc145061527d61308190831f06741a689f5031e07cc8e04bc38d6a4d8a45cc69b11712ede28085fe929720ac4a546cb828a20ac3654bad814e07125c7c15d171d1efe0ae85b30f151b2e4a585388d6f086483f87bf19b9139636486cb01b909b6364946309ca4c5209cc6b70d2209b491787170e2604e41e049a998ea1dda037c9a900dd2e9e5708538824f049c0e880329747032406c821c9717065419149ad842a083c8b28015033a0f0a460cc63209d094e38c82528ca31c6438e86508e13032c06b80d903d607945cf84b903891ae60f5954a873b0e741b5432b86560cec1f59545082e545435c820f171228d43bb46b987d6551420b9515041e28d446095df0ef61c4c27086b913590cae1f595450432105c19585830e1123061f595212a3501be1f583ad00de) (ReplayFast.packedGroup 6 0xcce19989d7166a2eec1e98bcc93af0ebc3ac8bbb075e1d4c38b836713a20da429a813f0e261c54a0d8547231608f40d283a9093e19e4962843493a73b9424190d88ce714c438f44d5875e1d5438b83690e2a135429b813f0a8e0964220867293a32eec61343338666339a404c73f2b810cce1a683331011270e5d09348870b410482390431fba10841c2431186221dda4d9cbf107a22bb23f2c69d011202143f282e48d73248c35c803293530ff454549a587a22ba2395c0310662095c34e872a931f0d3c1b4497b87960f245164977879230124bac20116e125860ff888e929b45c4035440d9f46103452f46b983321ae44ba4853929a214c5eb416592ee059453e49578b0e387236fc16b13da4a8c36f494d8792558a4a5c3c917b10c0e1818286927f0f24523491f81360372478c16d13da4a3460d48d7929627ea463c3cd079628521d1c3c9074522865af81f9165a33fa447caf7040e2c8a428c8511536270c663434f8e3a0d3a34cd4090d310e46014839090f7110c59c440b8e2e102a306c50113bd07d618281f48887183422148798a2a274a31bc2ef0c6d004603280108f0b01943c24867aa8a2d6a1bdc73b06f520f62a38b6e8b6f035c41e41d983b216da1c8c01b072121960778d1c800f076400340bda7ea02f242dd54517251e0e041878290a70f3c5ab485195e2288c1038b1e909b0f348478ad490871614502480f94360f4c517480990122ddc1e98af490130f2c1e68ac28f371a8c04f879a900f22fc7b4440b8e3a102c5f447ad8b8230aa3cac25904ce0d945d3474d84ce016c1b646738b2a19cc1b6434f869e16540e8883e8e8f057463993fc8e63303c8bb472f87fe234c1c144ff8e86145c1d6872723060da438f826709fd145e1d6871d0a2e14541d4472d865a0a9236bc3eb1351066e0cd922b12991b060ce91c08d33170c338c3f9287a1b4c5cf462b875a18aa335c16b251a145c29c462b8e860fe44b040c38e86030a30cc3eb070518066268b2a8bdb08042f6456d8d5235fa2aec7150e3255622aac85b14a114462888cb48aa7138c36d44d98b161e521f7c0ff13490ed65fa8ac8873b06841af85a30e3a234a1afc1a10b490d4603585a286570ed44014271854a0a8c36b830f082509ae138826704b209aa138c36706da050441f426b908620fc1b441df89b6077a12fc34d22ee092c26c918a84970d348bb9347077d07c61a7839c839b0fa49a6413d879e2852068c0d1039a1d2c157813d0042007c332865d192207c4350825f1952456c38d860d086e2ab49c38579227204a42ca88991fa2345a0f8c0d1039a199432e813d0e960abc134801f178a092c13581f10e960f2c1f78cde84d7004c125c665039a1974068855c839b034409e826b003e092c0e6869904d2213440b871b04e1073633180d10cba04f41358bb904960cac33581cc8657034409e826b0026092a135c0210d3a24fc1308331226a340a0e6c3cb0399092e09e824b0d361c9c225826922f6235c40b83510e321c4c1b5811727c9092e32e866301a230fc593413d81a2198c32e835f0cba1994331824b01a209ac6bd832b088e04f2195c0d10cba1994397826b849632842a9424b8aaa034433186650cba092c6bd8c471a2e1a841328ca90ada18ac3008437004232441a287311a2e50542868d3e8497155432e866301a2092c1358c3d06620646132819084d733ec32e866301a21d2c198937f16fe08bc19584e30f5a50ba125c0d104d6092c2aac65d0cc603442aa835f987a33b41af86990eb9155632e866501a2263c2a9c65d0cc6034459b89d684d719743318c3a81a3154c068825304d5102e2e1855484d709ac332840b0cc64f022aac3b90ef109ae20586650cc603441298bbd04d62f7c30c426b8816199433180d104a609ac5de41f18ce207c22a9c0d10cca198c160916d26010c5e18b89b28a932144772847721c1094e30482528817479c06843ef875a160c35b43e384d223c21cdc14d00010e5e8d48373896e2572068d34101a108169a6918b03d6081219fc6f525ee192a11ec0d707d208f2068c6630cca0cfc0688cd70aa60f2435193851881034606886650cc60cfc6888d390e860f8c1d68372867f034400f869b0f1d0346010801f01a2198c33281551b0e34e46888c8b067e0e5c66b83d7079221ec62085b31aae0f340c78b2a872f2eec1b9cc411c922a9a19fc0d10cc619945de93bf00421d2c06886630cca361c6458d111a7205542c18aa7227239244508c410aaa0eb461386b71ad109ae1e9854881a31d2c0688551073e55c20aac6630a150346331826b0d3a0084068815518d60fbc1b9839682ab09ac331833f1a7a0cc41cd89f502a90cfe331826b01a21a7419f86c106e60cc489c88a10aaa102a360c69d06e632ba19fc02118ee296c198833f2279102e45c8cc6867f22842aa88b919050346205833f237e2264450883b10ca034219fcbbb067d102e5dd839a81a308bc2788b7f0d82049434e801f08162ebc0fb8a630bda084c1078d2b152e034458f437393121a941b9426b8ad209aa314c62922c109ae33196070cc61d2c00f85830676271c009826b19ba46a41f383e915fd0e6e69e83ef111e39241cd4619879e3102226c10511f90e6633186651b0d0cfe60383d115fa0cfc1e48396867f1a7400f8b7f0c320cfc205820f175d)) (q (ReplayFast.packedGroup 6 0x1d5438a94a70a8e0ca21d4c72725ce0d3403794a722ee099c054823d0af6052c08b91c102a6035c4048429100508f61a694a722ee099c134806f047a0ea40a587f314be045c8e080d908b60aa44fa43a9a94e151c8bb8259047a099c5708329940a165211ec583069a45dc12c815300de1c9c11e8de504be0ca4141c2a305061a1211ed4a70a6a02a411e85ef043508f6a538535027e0d340a9806f0e4e08f431b875d07521044255867887531c9c06b924104bd08f6a53813f0a8e45dc12c8595069a054c0378727085610bc33c87490c8a104421482a2844f19943318aa68153151c52a822701520d3439840a980de089c11080a9069a529c12f83af018e1f4c11e80ff086908f6037834d04be45dc06387d30652096411e8685054502a6113806f069a45dca53825f04b2099c09f8595018e035c06d8ae1015210442848a050a6a127c25f423d847a1cfc2c2436981b6178a113c3a90afe1d641d4857f22ee099c1a683690296046c08b8bf3044e01bc11095710b9e4704062926307dd10d6463880e87530ea43489300875345dc12c82670752185c570806f0e4e0d3438f802f15c210d4252835f14f2175c27788a4886b00bc20880d701b2210c39f86dd114910a606b80c5068110460d291c0875f27b492483c0875b256c534436d89424bd21b1c6a70ad90d3eaad85a08697498c8b0804d06d90c2e18582d0849b0934801431d977e19845e8430b90b2113a16dc6fd0dee141427e8313252a23bc06e42d18212122c23f84851df108364c99005295d01be18583ad041a01bc0a091f908c64582106c31d075e529c037820d063a0ebc16d857f06960d8c9028bcf069e06f4168438f83e61c221a7c06f041a0c741d782db0afe481499e830520fe08640e281eb02be17eca0d92c50a910b6e41582da86970ebc8bb431d841a01bc1d6858520fe160c16dc61513e5095639387d0841b1c9c03783ad0d6e1f420e6c041059e49b43d282548213298c23d84831e1d01be1d689d100de1f4c19c80fd083101be4e891e722ee151c4e882db04b2073403782a304d21d341a7831d02121c9c28b83a90c2e108c1a5820d124a0d34a5384970a6a1a3c209841907761694474915f071e19943318600871f154c4c6847321c90d2e017872706960e3c21441cd8e9a022c21283a880df0ce4144825905b61d3418e810913a21c9c2f48547075200bc21181cd069a01bc3a48428839b1c9c32584e50cf6073216dd17702122744393826704b20b6c1518435041a2ecc1a58411027e022c339441185461a2404284108d132ecc09f834b0e4e19ce28b8a570e3e0e3e1c78412886b0b6c151825904ce04244e885470a2e0ea425086110e4e10d41a6863a85b70964133810913a20b6c04584a1075117a614485e885b70b6c20881088bd346e41f285759eb20e52208c69509850d3e130872c863b2f3c084d17713a2042418e834f0a8e0cec28b84110545155e3448eb689ff05cc80344118bd2084c19d8a4904b21c9c187834d0e06137424b86fa869f0c741f28a48863b151c4e8831d0ce60d3a18ec9d1063a14dc2a38516863b2eec4e889ef028e155c4eb8259063a0ccc106431d93a2096408489ef028e151c1d489d70a620d8c5dd84ff063a0a8c193857522e6104218ec259107a0d8c1448419078a1eb418e483d857e031c06b80db1079275e08485f50212106408384150a8e13ec0da483f95661984554455793a227bc5dd883f0aae0c5c434d173097d155e08485f50aad20fe16d921c821345dc4e891e70212275c13482ae866720fc208410990d21d5c19980d1021121a64eb8584907f45cc18b43a9907e296a199c86907510426201810906652a6e38a8434952f42840bd8ff495132a24318863321cd2a2684d862f214927464ff89d094fb22cc97a4689a13611c484f400d801a1a22531d11309123bea52fc05b089d287631f842e93a700c422d498fa18242fc2358ed090b3108c47447f3805e00740a5462b818e035c10f45758c26192c5998434841b0a8c26e8412837f03a4106410993a204241d681be88234d2c25f436786ca14ec40a87150e32117c14595088437274c244847b1dbd06fe2ba8bbb04361f4c9c281bf096a0d9c8b98849229e137c018802b0a2a184c31585372baa17d42f78419082a19e41938c6d057e10442a9c5530cc234ec6ac85b31b11154e6a48d650b66366a1b3c9930bea1064193806f0aa650b432082470c960a241b341bf84361f4c5dd854922e606fc211845b019e13ac30a85f68fa7498c8b0814706d906fe25f80850a2e14ec0a381bf08c602a2339c535294d18de3f98a1d28f1185629a8441131d15d630a83a9875215d42ad8a8887532a7c2b18d30869f145c29b8539088204fc1a783a88c2b0eb42c2861521c618dc773915721de11ec42c90da8c6f122424190ef25ee436a30ac47708de11a477390ef24ca436a26ac22b0c6e3262125c4b526010426084857b09a904261d781090eb108f6393823c82131f4c084423d8a8e0d34a5386150ce504265dd83af0212104c193824a82132eec1d787530a8e1c5438b871322ee529c8c5823d04b214d42ca831f093e167c08484348c2b1c6c309861514b716541b44a47a58a4f349ad49f593ea436a511c65b15452876a5284651dbd089e1b3836900b2089a4fdd4732b6527d6773846b21c5) (q (ReplayFast.packedGroup 6 0x29d456d8a7f24e903560ff8abc80ef15a403b40bd86c60f2c084407782a601dc1d8806f028e034405e8ceb1b36325c6ca86411b1e3d3430388af10e64eecad28140817b02f406a82690a8e4e0409d887a81ab05140a380d100ee0ec411e8145017a09a49c0834d028e01dc1d8815301aa016c22380d117fa0f041e283d5054e063c4b888af10e6559c1cc418f81a20f3459840d5817a09a44508153069a02f413481f10d0a02f413481f127020d340a3806f0e4e57548ad87190e261a849f28bfd009a03520a9c3e301790516037814701a201dc1d881450cb633820a2c06f00ee0ec40a380d119de319c53780bd04d24e041a6959b00da0514009955d0e02329c1c8853f196e0834661414580de051c0688077076202f40368b7b01a205120a3c255017905161e98af8828309841a6806f100e0c848f8413f83de0f0206ac29f2a5a03541df410995f20f4c5bd40d58ec24bfa05ec077076202f415740d381b60a1a05ec10900ee0ec4069807905320a4c05e80d5027e07241b582170e2e1c6c8b0801d2a1104fe03c804d203605148b089c10c96233c8fa84be81ab01e406a81c906d654d4108821709ca24e206ad1f9203605140a940bd80ee034c14c938100de01dc0698299052602f4026836122c2031c064876113821e6c32583bf13a60afa05ed38100f201341b09161018a47045fe831f022e02f2069d44f00de04fc06a80d32a6a4e0412c826710f21ae206ac13f13fe0352069c13f031e01dc1d881450282051c2c191f501a623a20c7c077076204fc0a2872702820d841b2814714be160c21391f500de229418584970a2d051e09f806f00ee051c21a88d70762151c0c78583040908362d9843e840b08348c28b64828f04fc46b814701ab01bc068807707620aa410240d3827e01dc1b0806f02120ec41d787010492034c08392ff110a0d02069c0d1044e034c06a88c11b0a336418c8bbe849303442a8820581aa2ac20a3c13f11ae152209fc147027e12d49c2413f828e27fc15d82050a76513c09f42058e2a1c6428a914f0aba138c323413f857604fc03b836106ca051c4ff810900de1c9c2a3825f0eba14c425583a1082226f4214829f050218ec2158594828f01bc4ff81090576051c130820504920dac38b871b0ada091caac89c115310926130806f0a6a1e6c135420585760c5c8b9814704c227dc168853100ee0d8403787270c760a7c190880705a64c420a3c9ff05760ccc0a3807700de0d349c082590516092495882048493036c2429468828f01dc1b28361028e04fc29a853311d2108c03787270a8e0d5c31d88d908b6092415c85e3053d0cce15d8077062e0d9c9c082bb13fe097c298814700ee0d941a68727062e18ec199829e87bb0f740b98982886b0d342a3861104c2227c47282b7065e22fc27240d381a615bc9d542bb821201dc1d8806f069a0aec9c0826104ce0a2c21a89ff231611048fa84fb040b42ec102444193da089c2c182a90882083445684590726113221ac07707620aec9c082670b060c2a15dc07707621fcc15d84350883160c220443580ee0aec1d884348adb108c95d86af08b5154e4ff80d08a9301dc1d88727069a10d42c1820d09be45cc1db863f0005145e14f800f0c9511068a7820c886b160c16843a18eba17bc255859e87330f3459a4363958e0f345bd410980ee0ec4157806f00ee0ec408482990e4e0d349c0804d22c203148e087d1022e03140d28bfd260216143fc918f095e19e2084c10900ee0ec41b18077076216141cc810886af151c2ca835687330d342a3807700de1c9c9808795289e49049c09433028e236412f8533088212bc2ca828104920ae414f8429068210443fc859e84bf01dc2a3879527020d34a19806f0e4e097c1408398821301dc1d8806f0e4e0d343e8810906ca098492082210b0e55c48c589ed115a10d2084c077076255c42c387270fa24e043f982bb041a453c08443998a6e463c38a841101b226f432843638b0a1b2a1a5d3cd10921bd2194c6790b250aee3f98a5e8507014493290ff22c109ae091821d0bfd097e0a383a084ab09a44d540778ad201da0a9c5830bfd03fe241848921f501de07f834d22ee0964a538077075e01bc12a870104d2054c39389ff2316097c29f8195018e036c1a582af255e11842ec85fb15b212d415d8b8704d609d4182828284d70f54310826a85771b545438a8f154a2a9c5558aa306c6449a135c6d50c7a1d8c4c78d8717820c6466d40ff84aa01dc0378809069a52a48bb94a702a64d74946870104d6034412f80c70552160c93180d501fe2aa2135c0770a8e09ac4529177069a4d7403b854704d6529ca548255101201bc3938a1d09420aa4352858305761d847a09263131a0ca41cc42bb8b060efc15d83c10372065436485d902be17f2250c19d0a3212942d2448581b626ba12ac25500ed118e24c927a8857184c54d864687df031c06486dc87530c1c1a043998732154a194c5530cca198c645898919ad0c0ea4e882e8543442c32f911308de443211ec3cd167902a61528303054101de054834b018a01bc03b823d069a529c5fe91c0847b02a41a5806f0ec201e406280c7069a45dca5391c1077e054c12c813f034a02f415f4227844e20fa054c0a900de0d348bb94a704b2099c11e83a90652052c08b91c10782234c0f285f88653) (ReplayFast.packedGroup 6 0x18c7b080e7043e069c0dc875d205a044c15890a3099a001c82f909d212619f416a80128563039c03e87452576426c265905f2126005485282ff24064e6208cc305081e01dc50486cf0eba00b408c82b10f360f123d2c2331d6d1e8e8508a9702ea3adc8fc8faa8f370b54a9641af8f3606bc27885568f3704fc81f81e302da3d64594814722d506be09f903f16523eac7b08f59205a06bc0f18169021611ec84c92bb22e6428c003909c8f2b04543674787a1422a5c0c08b291f551d363a286ea86a73de47fa413f8e8a04fc75b83531fea05c43a643539eb20d4a3a6c8931f550d4e09f8eb70e8a0d4c3a647758e8a1d36601923121463eac3a282332132011c81681a900f23d8407186dd213a148e84c9173093b11a484d4353827e3adc3a28892827f0d4c03881f70a461d3409f849c8eab01dc0a6449d80e207dc24e474d80e207dc7ac8522829f01dc0a7435380e207dc0be8fab0a460d4c946474988fa42623a2c745213e03243a4847b256242623a4c745213e1d1e237909a8e8b040475b874125ee1cc23a0ceb708ee426a398c48321311cb684c92bb21351276291817d09391cae1dd90928cf73d647fa449da57a3eaa226c8890981112625a801287f7110c12d887a87631cfc2c143af8cf622421d6c3af07590d2624e926f1e150646396835d07f601dc624872b06920fac3a081910d3a28041178b7f09c606d4226887486931d040c88b7f08921d040c883350692362c15b86bb10cd0d26224807703221d045d7833518922804334872b09c6488410783b106921c443984449832208bc3a0439585660b920c8c07718920644395427da6a20adc5b48449190e0db438b83c3140613a41fa915d072906463a0819104f905160d181448e832f1c1e7872c8e6352f4009472d80ee3122395c3d116611c262d788a910591c063d183cf16991b7620f837f128e0242367c535124d1b36330865b187914be5fb8a4d040e30ca1eec52f089d095e1ee815384ae054a365c01b18c11b26364847708de3a82364d06f09123a7222ecaef010a1172360c7cb25d11afe2c485ce83b3162c0ec46b990de08e217ac2f523d91ade1dd81c48d5f07cc59246a78e422b62347c3b302491a26308886d22e64852342c1c9038a045c60a43af96420ebc1008cc88cf7223c1008961199919e63c3853a838f3b8c774858b1d11028e0518b370472017402a860c81472ea404480a311122cdc0ca81c70471028e34d80a3166e08e2320c64108d2120c74e4239847201dc139436187d60d841b540bfa7061c6c05f467383ca079c6f643ef89320fbc48886dc874b22b44978673074a05fc7334673925e2464727465f954229641eb8a648ca31b042ec442f885e15c2322caeb150903fe07f8ef108f63bb2303c3b7174a181a320d06508ee3a6a31fc49924fd18f67cf8ea102e63f9a078c46108be032407846218c7226821f8c7410ea90d5e3a283f106ae50e20c8c32d0321051e1d3862119f6051a2a9c7150aa51886a5183e5074e313c9ec82ae8c2f458430ac2330f61181e27585fa84b309649ad46018ba21dd22f4c5ad1611051e391875d0d26051a2f1c6d51f0117063c0843710dd15961f189350aca326a2cbc2cb216516562d785748aef1fbc38286228aeb17942cb922c8adb07fc585450f9112277a1fbc8b309810bd64bc930a855b143c17a425780020ab41678fae806705bc40a400d86a64d44019938307ee095c006832f1489095e30b819914ae095c05082768ad30f44514455d82de21e20a1c14313b614ea2a9c7190e3a2152056c055015915268b9881309850fee65c8ce080670d4c1fd9350805300a4019454780b209ca29fd1ad0f01146e37984c08a2f266c2e080dc8147028c48044e581c64b3a263c199078912d634a914b150106b635193ef265e451c38883eb035a06c4a8d8b050eed12ae11780ed16fd0d861b0899c88b34c6449389dc804b00940da444d856e0092220c69504d633d221dc2b7100d10d647e83c08177128c05f84490e3202ea04bc3cd012d10ae02c92a9029110463488bc287e7198c35f402980521caa1b6c61706d90f8e28a8a0486471cec3a3423b89de26b2093c879024d0306060832283bf01dc11d404585fe077a008c04500210ec63618b50875f100c4ad40bb955e02ec54843998e6a1f621cac0870f9d0cce19983cf07a22aea1b5c2b7190e17821b3c697113e09dc4a9808501420d840da89bb0e36295c0cc938286c71c949b34361856e11241e18b6909d22e2a006c697056e239445f84e500190cf6459833c828f0d4c1f2896511a2051a1abc43b24620e52199cb4707a62b4a188c31115a904f619983d102790cce51683d3142d0c461e983d116910c2e2e480dc857708ac3f142a780ee2c02143c55f23950a0e519824085032e4428d426b8d9e1b3406e42678e76099a134c3f31515099e90b95b2817b21bc068407784ce02f41d8947f00ed099e46480bda89e02f49a0855313fe01bc0118ab0817b513c05e426185060a7a12fd2ff0ef5096654986d884ab5234a494249850e1374188423d83ca1de205ec55300de02f20cbc5cd032d08164b78f971d2a05cc7ef41f182e239ca0c7c9ab01a1054e1568fa4828f15d41e0402b8056113c4db413b827615da0a2c033094a131a0a0c5010af9035610380d482771c644cd41098b86))))) (q (q (q (ReplayFast.packedGroup 6 0xdc7d5810d06a6427421084d1000e1d144108825106245e424a815b0ffe22ac851902d212e021c57783bb2851011e02384671ec2028c0ed90988147011c2338f61213e11f405140478236074c01b8fab000e02e405785851ec213cc45b87a10f3e16ac3de80470fda426c7fa84df03d24b4a057c353213a0c7c84c80371f56046c2698591083e13cc4a38492808f011c1a9909d0236134c0e9808300ce02bc3d440b986a6427418f9099083e046c01b8fab205a162c43f87d5106e0dfa057c0e301d23d84051c0791d6d011e0518eb7008e1d140578629213502be08d8037029e151421440a3863e1cc2023c31f213204fc0238ff5006e3eac051810b021e51b481640a3808e3fd40519095052e41dc05c80af063e426408d81d306a6427401b8fab000e1d140779093112a0be41169097214a1e0c94a86390fbe021c04285db18f2082a077c0471fea028c84a82eb063e426404480ef214a0bfc84b81ef11021272077c353213a046c26980371f5602c431c81e90bb640b40d481d881471d1417882ed05e6425c84990a501124a52023c0b905d60d4c84e831f2132107c01b8fab008e046c26981d30106001c08687ed25661eec41881511d6e04dc7b082d3212a0bb40779093053a0b5c051920085a708a41a9909d052e41dc116909305a60afc334849481df0d4c84e874505e20bb417990972126429407784e30bb614220a8d1790f32054218fc4531fea046c18f813708f10c7e2a2831e88a70d4c84e811b09a6074c04180371f56001c9328eb7007203a4229902d03d248e4043874505d6037427190a505fe0be4395909688a73adc01b8fab06a6427426c811b8236428c229846d213d114e08d90a109163adc229811b08fe4282253d0a108fe426223cc4b71ec111b6850847908da1cb208dd0a30236426c25384692131129e85187450236426c11984771d6d119e01b8fab036606aa21bc58f0b9d046e275845b006e10dc43c811a886f13ac2f7845b258a2054a0d857c88531dd47fa44078b12129a1a9c523006e3eac2588f6122e612a40d581b3207e4a5c2ab411d823a3de20b4c74503c605a218fd2f7213503860709028835f0b3c17986e5011d06ae84f80e7006e3eac01f8007023240a475b41198232427c23d9098826f00dc7d5810d036600fc00387ed0f7645e48ef8701026d054601b89671f55053e2a2867a81df1d140448aef214600dc7d580070eda138c81f87f501de074c81681a90b16082c3ed887e82371d140d7811b2132427c23e8eb70b06506c078411ba132427c23c90a0806f054401b81ab023614dc0a7875482a30c7c84d81ab213200dc850814f08f2120484f8eb7009a01dc0a885370a2a453a0a5c14d029601648bb431f8356426401b8467214106ae01b90a10356426c1a984370356426c01b81bf88da42820d5c05b0e8a06fc0d582b1a5ee427a0dfd1611d6d06ae01b8487214100de2928593006e426402d853523ea1a7c2a440378c9e1d1415888931d6e164c7b0803701c2176c00384cd213e17d42f7903f2146074c335909d09a6107c0d5902d0d8206fc18f867d10650c7e201909d029e37fc2498589063e07ac84b8407212a1bcc21446c1800e1f7433ec79725d906ae0d586dc8cd745cc292464f9bfe451a2c9c745029e37fc8a393f88a4b1d1444985570a4a42640a784b71ec214d402d82b10bde428c2fa903f000e2ff40a584a9205a320484e81ab0b16287a292c745112650ac75b414f8a4a42640a784cd213d053e0a785919ec216166ff94fe8a4b053c0ed8f60835f1e94244909e829f0ac40a79099035e14942c2814f213237fc32745858bf64aec2ab4525835e069c0dc902d0a4a2ca47fa45258d823adc070879d273106be0a781ae88a7499484c4437a4ca427a0a7c14f01c2038c75b91f9207d053e1588745029e428421b8ff51126010c0d385db000e3adc23e909f0bea114a21bc14f2142010c15881a70bb6001c3a281152462428c4498eb708fa427c2fa903f03a64b3a0a7c4371bfe15442928ff509023adc0a7866b0aa614da292c043034e0ac42ed80070a4a06e42294525a05a010c0d385250121114e81f92cd08a5053e08a804d029d0ac62c282b10b7e42822c2c57f0563161485082b1213e1d1423c848721323adc29986168b0b0ac484f8535213213363a2847d11263ada265c93f14c111d600385cf0b26428a16fc0d103210ac615882df2136092c6ff85370e2a1c745d2435388ea3ada16fc2b1049642842339098856314d484c901b027f120c75b4007827e40fc1588eb70f0e04fc81f8745000e427c2fa82df043e37fc973899085bf04fc81f8007213e37fc16f42b1800e427c09f903f0e8a37fc15882d5a4c60b5416fc5f50fa10b562fa821f0442264416f858485634284003909f027e40fc3a2901b22c23eac00c817506a505a68b0801902d1001e00380791d6e1d2400381db9bfe4a7a003c47b2132001c06c92b10e8d06be84c81198e8a08ca003c1af1fea04fc81f87a308f642643a681af1fea3d8409f903f0e8a37fc1198eb702e63eac02d811903b608742c88a09034e17c481690a30226001c84e84251695076e6ff8745027e40fc23d90990e9a06bc7fa82331d6e05cc7d581190a6a076c99e875483b71d3409f903f035e3fd46ff874508f642641198eb702e63eac08c909703b6) (ReplayFast.packedGroup 6 0x1c841db81db137e01dc52e8fbf01be1d7c2ed914707f60afc18b830325964e9c01a804f092e0224049815782a6510c3308164812728e43308a3c8113162412b89130002024c3ce87cb103e215c044859d03de07742dc81570a8a064c7c841ef9f1a12247264089910e02242dd888d03ba3e2a0f4c04712fa1b4c084940902be272a0f1c103020e272a084c0470e42170c1c18673088a07ac4f085a281ef03dc6148b2681ef195c32d8b2a808f042407b89cb1462170c9bc84fb008e1c5438583a0808f011c36c8a2683b729cc3aa40f78b8639c407b41d9947e2d4c0998b8c81ef50242e180f703b247346f68b151171076607b81d903b6079403b88f701ee50243618313146a2c5407e832a83b301dc43885c303b2289a0edc07701ee21c42e1877903b31c541aa40f7a68203dc2e18ded055d06fe45e8663288503de0df81d9018e032410b80f703b6289c99786a311ee0a9a0edc8f700ee1b644ce8b0083b3079447b94090b86076403484e91dde08720ecc1e507fa078a0dfc8f72812170c08181d9037e079458a830503b6078e51387150a2d076e2e184e92292167a0dfc1030b861de43bd8715060e167c27481be83b30ea412f41d5881a2b320dfd4090b8623f4034927517d106f63548708836327ecaff41ab84d62b7a0d4d5db2b6506961e78a3e81f303e451f40298052253207cc3cf01f1051603b83d101c504ee1e480f980ee038a077c73f07d9038e07180ef14a203e43308a4a81f31a7c95740ad8d6a1a22052d2892546105a04fc38102d502661c384550cdd02560b88e7481133f4c2448e5a8057036406280d703ce23f46b1402980521a6c0158089033a12d4052408980561a6c9c280290132128c04a8ac5047202bc5b58088813300ac34d938500522cdc0578099013e1acc052c75d0e22462a04fc029166e00ac34d9385015e4c04044c69b0112090c25e40998d364e1403586e681131a6c12180ad098500ae014869b00561c8c56288172b32112c38c871b0e26183c04f899b0502068c7df85a5078e126c25481f3138500ae044802b012b1a6c251813b099e09e4345814503421aec0fe8889013100ae04480290d36025405280f904a2209c0b48889002e4fd401541698d36256207cc0290d3602240529385012a17ac35e8b010d361d7419d839d0e221bf41df83e7111102960ce90c4812b022434d938500d6166c86240898d36025425180890b361d74393806a81131a6c01480950946027c15c82450936022448280f9014a17145d088b881f31a6c2e688890dea1dcc1e040a580520254251869b120a027c24d82451115027e15f952d1bdd025634d875d01121a6c38787110e160d7c2cf8095013e130204ac70f0b3e0d7c38587110112025404fc501111206c488e40958e1e1bfc014869b0dde03e437e40298d3600a404a839d166e513c3f28331014a0ba4171809f0566005444486f8814b025434d875d0e1e1bfc59b944f0fca02ec1ce80291fb6029415982d70899029619887110fca1a6c17283bf013e2bbc37c84fd036a0344505409580521a6c2cd849b012a1d74388833111a60f041e28b25013e14140d240958052127c24d859b01161a6c016801906b6216c46983c5164a0cdc159809f05d2143c59b8094805350740b48fbf283a167c38785190352029401441a9873a1a6c260851b072a22220d2c69b05ca0ba44ef82b5173105a605d807700d5056e0f2862b1216200a0a8c07717cd053e35b82e4827f157c2d784f6826f01dc5ed4125917a0e6a090c33b1171047623d8e56823704bc0968bd8823301e4342410f85660f9c1e1410d8a064722085c053022e06f40a440ef9fb6038e52986632682292a05cc6090c464ac43e640af8062007413940a381420b9204ad1e70485019e05780a3193a1dac1d9806717061a3c3a980950e2632a468240af9a1602bc3318d04815f019c67d8b82814701dc4bb40959a0e194c684406780ee0d1a025cb07008f170c51383130ef100de85686332245001e0039099006e04fa003c007056200dc2448eb6806f0464023903f0e8a37fc16a800725ee129a003c047207e001c0f1804b006e3de408e812102da019c2fa855680cf011c81f874500ce089201bd0a1008e40fc00381e3006e37fc0b6855307e214e4154406786ae0d3c23a404b808e40fc0b48007a136011c81f87451fea1d0400385450a86428c8509283034e01e4023903f0e8a37fc7b082d50355001e3a080371f563fd40868353213a426c21084d100ce011c81f8083015e1eec418879f111a12542c48669000e428c2c5902d0096069c0dd8f61007e024407280950efe42541608229055654b4849404b808e40fc0f08ab90349001e84d8353213a10842688ff50146115c05787bb10621254334888d0b121f0440c879f0c5a1d04023903f0e8a079c0718015212603bc05c810b212e001c8168d730349001e17b84030c5a011c81f80371f56001c0ea933b07be3d843af804b28a6049436a410b89de1dcc43a40ef834e042c077902c8217069c023903f006e3eac04381bb13aa3d8484a803f01ca0242077c0071f91038e84d8353213a10842688ff501462a2422b40b9808e40fc0f3874504463cfc2f881bf213d02be1a9909d21363fd4051842109a2115c01b8fab021a001c3a2815b0ffe22ac851902d212e021c5778a888147)) (q (ReplayFast.packedGroup 6 0x198c0c842d7876604120f6c2d703da327c17186a7194d07b667d81ec85c703440f68663046a327a16dc29301250b5e03b89a517d9025612a86c9091211bc04a8e5880cb1a7c262400980120192022c00900890b5600488648023002400842b380121e1213ec0090ef909c600487a684df00243d7423f8012227211bc0090ff9088e48d807a843f240c280940b117208f45d0420f908a202c39d815d0a4e0c8a104c0b1134107e620180772c0507b603b958c83b715ec12e41b793ce51020d2c6c5064a1bda0c7c3c9136500961f58025149e09f20b1c4b7095207e42f9414f858e0b3c83d40f981f20b2c1678e0881f337c41638df2817b0fd463840bbaa0e00bc3c88388816f0e341b28a6a816705f405940b5a53a0aca059c1b3007e074c46683cb041102ae35c934681071c1c3b4408181020b74a51941b266a0cb403c808309ba08fc14682e0810703f43754081a946506c196827080ff1dec05885fa80fb035c1f48195175501ee03d872500ee038c8a381a480f701dc071856901f233ec554807b0cc22aca03dc13b14de01dc19a869d285e029c3d5820f095500961f58361056e17845b4809b078607b413540158ede05340538928801712ec0e281c9022e1b3a004c015004200543328009004a01dc03f400980fa22bc4068223002a009403d83d71e9a3d2c35280090c6202041bc89550796087a004c07d1132009400a9139103a203411186690156002c00480b7016602d4358887d10361ef43f5880504f60ddc2a0816302f216c42044081802a01f440686550c620de4171407b802a02f40128223080601ec5088077149e14a203dc223004a01ec34882370f1e020203fc3c9128501f603b807d00fe0d8c111407f829e063c427801500fe020c98f81b70176198c4e641b799f6063a05dc22300f602ea0c7c18f004a0f2c10f808300fe213c98f892b04460f4425a88ec831f24841e781da829f00941e481da80fb053c012c01501a201f401282d7002902f632e81b680fb0b6c00a82d500ee0b6c1378025002a20a45fc818f01a2008405e84110952456425b81b717ba01f20c7c18f00290b8e03b895e85b7199400a42d78cba1a445e181b685ab198c4f8426f92d633ec49b4025802a0094068422381a20052012c015004a198c4cb4025804a08d448e421f80ee24520edc077129d005610f81db002a087c1e489a2829f0f241e58914821f04cc03340818796250202ad383056e0d6c1e183ff0355009603b8948802b00540378222802b015400a890d07a24e144b9401580f6043c16d8015140e4d9c38689bb0d2e0adc012401585b6043c1ea80150432020c04083eb07d20f941f38a1313161cdc47d8a0d297a1a7419a8711029e1c0c04d85fb08ba1be2087c1db002a488419682d6802b09bc473810f002a09bc4ec807712e624b416a930113610b56099856b26d109be03b892d04ba4c042bf410f802a27a44e489b504ba154403f94a304de260439e951b0b52043a137c9eb294626044da825d0aa201fc2d9810f84de235200ac21f002901f6041807d1ef63d8a02ac0771259005602a8a0700ee0b544868015142601fc0418013033a2d8c087843113161cdc1718a0d297a0d443888de911a6139c2ea42e3833a284c03f808300fa020437086a911f60f540538a9d0786220c7a7405580ee25cc16a890d00f612840ce83cf127a0adc1b3938310ba01545a742db80ee25cc16bc3cf12790b561e881db80ee25ca00ac21f00ee0fac2cc82d5121a067437f8b8926da065c1e18777002a076c3418a9485ab0f444b94223925a4aba10fc72100ee24b43ae41218792088a082c33b0242041434d86fc820b4f641f483e726b2041410f838b1111005e00b88de81eb47e48b080f50389095612a863c85a7282c33183b485a3104c5e4841884bf25a42d7825e857306d41e042b5a5122e742fc42b3abba027c38f42b18e421cf421742aba2e6453c25f429d818e48ca032c0651869046e50c811b15ca04cc565428191d21c14168427985de20d2069c45f08c200c4069427380ee3062136c12f01c500ce019845a84cf01dc4e3425f8b562c720d4d4e703521634133423d8b9208f453d42578ce648420a5c1170372052a101c6731825035606a8a15145e080c51b40d581aa25d455b41f184aa122423d81f11cad094612884c920d9094683784d120e509167f18e9b02e63e6a11dc05d03bd08e634e8e30845b0f24025422996c2198c5b342258abe5242111c077181103ce7b880f301ca391a049c6090125082e27c859483fb21045be41f98d260d220f7c66901a1047e21383dc813f047c04f41e983f21592013c02705b5078e9348a7c83b7086411d4109a83a0cf2060c0c50181030e5c78707139d0226196868d04ca2ed2025c0c3186e0224619804b00da198461840c38096022461982371fb6034461c40898112195c618408999f6012e0258c370186196c619404b80961a4404492af1871030e45d80890ed630e205cc73f0d2609b405c40938e7e0bf43134089a68229b2025c0130621011e2e18047141e034402540059f9a00147c6404b809601dc04488f714150226025804701861a6404485130b050226023897d0da6170c1c1940917d207ac0af404b9192011c2e1943f12fa283c539940907f21b4c08480dd03c607a43a1804b07061db458880fd0816) (q (ReplayFast.packedGroup 6 0x54080808d08d2386432186ea814b14040524015802a1c8439280b1017a030407c85012ae211dc71340f9818202f407c848b04d503e697b80b0818302c439280150e42050205ec7210e4a0a0c05dc7210e4a0aa2058c015014b023433b4015814a023414f87230e4a02c405d8dad002a36cc121842308de36ba05dc015036a02c600a80b10176335405e40bb802a02c405d8214817b1e4471540bb8e461c9400a80a51c0a02ec3ad8423118a090c6898dcb1bf218b426a40b188e2121c23e87210e4a02c42c18e2281631c8439280b1016f1d6c05b40bb802a02347098da9011a11f4707875b08e2384405bc8c50a9102960ca808d014a36a400a84891c25029600a80b7014a1b943748e2d0c86005410a40a5816e00543918725036e11dc2448e251c4247d432188c500ba38b46e580a51bf102de00a87230e4a36cc37481b708de36b46d788c523ea190c6ce805d1b6e3694052c2f31069005600a808d0e421c8c14f82af050a0a9494e82270f221c9439380bb09c6190c13483e1016e0aa405281bf11360e5c93f40bb8e461c841578791002a0234386870b0eb6191c05e8cbb017615bc1748db5118a09aa05ec70d0eb615e40688db50d0e12a413540bb8f22005404687230e4232ec18e856f1bf636d470a82cf04d612dc6e640b79bae11dc6cf40af811a03e46e18dbd0586370200ac01500ba32fc057828b0e421c2c386864d0e460aba00ac269027202bc241847f017a36d405d80af0e461c843928727044e161c2fa80c1002a02da09cc0af0e461c843928dad091602f471180bb1bbe089c2c381770bea37aa05ec7230e1a1c2c39082af05161922057c0af1b56385c02e8cbf035502be6d587210e4a1204546408d8e421c940468139017a02bc27692b1057a36b209cc0bd04260a6c70d80af017a0a6c27692b1034902f605e80af011a1c8c386870b0e42193415786f1032236bc7128297035a04e20c8c0af0e461c8415786f1011a11bc0f18db2817b023405e40af811a02bc05ec291051e36aa057c0bd0e461c843ad80af06960aba057c0bd015e1c8c39082af11c20cc40c88663177102f6386870b0c92512c3ad870d22e61a1c0468291051236dc6d2854901a202348b98db10e461c8446294511b5a369c30f866d1b01023605e875b22e6152446284bd011a09fa05ec7250e42122c23b80b18b06389a057c7230e1a1c2c3928727058202c4057829704860a24a84845f04d102c605880bd045e099c97b827f1b5a1c8439282bd88fe0a0e2c18db484ff099c97b87210e4a0aa42c1826b8906388a133c22f04ce12dc134c2690a3e36ba134c46908ee36b2133cdc908ee3672117c2910536084c11784ad1b8908be385870d0c9a1c8c390875b055e1bc4470868705bd084e0838628817b084c05e81e38536386a05ec213016202f40f18db3042b11dc7124213816202f40d681e30e421c942c188e883c71d6c0f141ad8eb606b40f1d173118a12f20d6c29b08de386205ec7230e4a1d6c6e5847b1b8e15242608dc9084a11c422780511b3902c60d6808d05821d6c05e80b10a9204e20dbc483036b11ec6d941398e461c943ad8e2508f6122470f81391b5d02c6391870d0e161c8439281b50162387c241847f1b5e389c148857d0c9a183415741b58eb6152205ec477011a1c8c392875b08d211bc05e8e211b6604e6934839100a20fda05ec47308d2114404687230e1a1c2c39087250e4e041c0588dad1bea388c148857d112617d43268e011baa07246f5863303662b02058c10706023314386870b0e221c943ad839109520afc343813901621bc40078639036a084c4698415051e02f20d6c08d0e461c3438587210e4a1d6c0d692690a9206dc23b8391042a0a44028864d03c622cc15780d10982064437888e0842b369c1658da4835b02343ad81ad0a9211a40dbcdf7059638320d6cdf50596382a09cc0d90192036c386875b016204e20d5c4771c3103060d58483018106ae1228dad02fa37520d2c47b1c2d06563918721055d04e65cd8686818336844fe8da2817f0f240f640a180f2224c0e4409b94ee53aa02ac0d10e96009402a809b004a015403b82351601026e03b82d280ff0d6415e40558cc601fc06882b70d2e026c173899d065e098c05080bf01160152050c2b70d2e026c1738263133a0cbc04380c08137021404d80a100aa03060cc8195035501fe0688ac5004a01dcb03407d85060922012d341018201f403f80c1034a004c06092410e161a548ca807f004a0facaa281ad0272085413584410c0106b6a8f8778834b06b4060407f818201f406083eb043241fc91081390b8e01fa060c0250182099c0d283eb06d609fc2db86d6834b099c117833516fe1a740d280ed87d6219ca2081b701d9099e03b81978cc6271a060c66304ce065c1fc826907d61864aa280c10615065e1f58663004a099c3a18777070613bc19681b70ba104e65718416804b01dc9a0804707d6034409c82ed0d8e1964aa28663004a166455f81972b4209aa176c3eb0cc64d0401280770eee2e244e3402587d6551402380d102720092175c49924cd0b96782901f02ee41c2171c1e50bcd097e12f89690bd22c3a01bc0370c6218bc85342739cc639543b18e608103020465880770ee1020603b827318320ecc04083cf172d09ce13982e31a6a0f3c67d8b9685c7) (ReplayFast.packedGroup 6 0x162c818414f930611dc0a741a3834602ea117c8510cc20eba114c55b0e11030e2af85af07ae030a113c37b1161088e03b8bf6843f160c1d887528437079c894421589c244a2035c1f500d5084e2c485d8802b168400a42038b4600520fec5a5002907e624d801483eb128c00a41a1834200520f8c4a5002907be2e2801483c7173400a41df8b9600520d1c1a3002906760ce801483b324ec17540978792025a0d7c00f0405010602081ae837f02f412c41b7881e0b8a079c31501e5009e34d8026829f06dc0a78f6705863dba0a7c14f0b2d02de05b8248836f41ec7ae82c7210106d61ad84c6835b378400a409b87ae0e62010c0210135028601080a083570084111407b804201ea0ccc02105e9065e01088bc82c300840b0415f8042315a0abc0211679008e01080232682026a0a3c2c50029009628980148043006c9a0802500ee00840a3960682734e3400a411f8cf202c208ec199033a1162086c59f002903fe4718014804318740108024802309740ed821920fe029499e9205071e0464008830502bd026e00d809a81db04bca10855926e103764b1801481372efc03b8b58808f437486b858b205d00462fd857b001e026c10d831700ee1d3c8b992b909d610b498c811d0022038c464818b008e229c08d80dd01fe0f5c1d9840c81bb07cc1dc87c6813748c40178196808f0d3437f93190c0a070a008c25503e2122423d8e9a801f06ac023949b0af6003c00885f100ee026c08c831713524b1204dd49b002217c4005c07700160232023d49b0af6003c95a80110be2171c2e4804700ee03740d5809b00164aba04eca5f0d9e182c068409b813a12fc0e4810d26321a548b84011a6821cf4a8d873d043e51fc7388a9326b61cf43bc800f293615ec00d804700ee03b42d392b50bf608f40fa9297009e0a2c48780110722026c1fc8c950ce20afc4898b1102ad013e027829f023e04e2076d49b26b61cf43bc800f0af601dc0d685fb042e1604076867100f2291c18b41ad80360a9a076c0692ad212fa007c00f293615ec03b814d0bde2a4c39e87790bea0ffc9fb815e801f526c2fa800f011a12e40e4400f80ee526c00d873d0bde1de49ad800f152603b458041ab80361cf403b94371601003e1f5800e834b3a2c2c58ef680bb017493486a307ed0476248811d1cb9065e95c8316832b0f3403e400d814e0adc13b899d001a0db41318321169e10ea03ec07717de0f3c00d8b6c8023004403e4191802208ea0c7c0111749062e008860682cf00444f0415580224d9a0a0c011063504e600881de824b0044920411180221f42084c011076d03e6008863a81a3004428e40c180224f9205ec01125cd02ee00888dc816f004412040b180221c7a057c73b06f9028660f812d1619009633180248113004459d81de804b0044012807701a24d9cb0340258112006c05086630a160094057889910760f3c51c8b8513ca2e52050c06f0cc6006c04480250e96028400a8739079e08a451c85792272225c42282c91729028603786630036028422489c6815f46fc49940a580221d7410c800a814301bc00d80110eba144c0cb86ff04320674259408d80221d72044c66300de02243328c40811300446f280d080bf0044a5e40518022379200ad3410022017c0288cbd15b2005202fc011002a01bc8a38ad926821f5a02ac50d03fa2792028c011228e07e2018c01115b1006e0089146802b01dc00d83d10666005467d8c24802b006c1e88015185a4df419940158c3a005200dc33315a6063c00d8b1b01122c4c34786611631006e1998663162607bc11a8b16802b00543318b12802b0f443318c24802302ec008808d0eb61bdc39087250b06004400a87230e1a1c2c39082af0c920a4c70e4011803600440528015011a1c8c39087250eb61c9c14c807902320ba445e80a1024a373c6e982cf052600c4130831c803700440528015011a1c84392875b0e4e03f414c91f922c201e400d805105d200c40ec80af061a0afc34184c280631d6c04682e90e461c846e78dd31baa000430f82cf177d004601881f700221c9402a801500e21c8c39380210cc602c468a8aab188a323c099818b0f92228a008c6a5014a02c43db801500620a6407e91f922c201e400c803500a20a4c01081670cc6199432e80b7002237ec6fa805f08f637e2008c08d017a383c6ed8dd31bfa10e400840bd85e202f441a8dbe817b08ac64c87e90fc20b32058c7230e4a0552018c0b1006216a402a86a50e4602f4394866501a2198c1f986b51b0d02f62b08110816302c405240b78e461c9433280d10cc6197468886b51a1902c600a808d0e4a1c9c03c8299023202846e980011b9e0a4c6e8866504f100c60188725002a1c9c08c40a18e4a1c9c0a6403181421c9402a80150e461c9c2b980b1091a38bc71580b70bba388c033804b00a249a422788f900623764084813504bd02de39285730e461c9c71585dd00ce10f461740b18e4a15cc00a901b0e461c8439287270b0e06fc6ec40a18e4a01540528015011a1d6c39385fb0202224c14c829300f2028411982e926f2130c44180af1226374c6ea8dcf1ba2000430f82ba814b02943908725016238642398956816302943908725016e385c23f8956814b00543918725014a386c23d846f1c2e330470c40a5802a02949328e16814b1c840528723055e)))) (q (q (ReplayFast.packedGroup 6 0x18ca0d804280c7008c03b93192836117c01a4043804645cc2bd8007258a291c19490f0806b438403b824308d2013486c853500c61b3a003c0071dca00d48b98282806b008c01a90570086001c0ac817b011e15ec2f8814b02ae080a047c011006a415c021800702b205ec2bf8221093214c412281b9043607f2021c03520ae4a244c28022806b01dc0038ee5030605f42a790ef1f7a1e5408a8637246245cc7ac92bd02ae036407f931908b5001e0118077000e023c11e8fbd009a00d4021857b182a018e0a6811701e9010e011807700f23dd401a8007011e08f47de857f0a6a43640218531009a4b6c861889301be032406288772012018c82b947f0bae11a487890e108c200cc8b9873f023e069c12f90e902ae024426983b90f3a0b54869408f8046261460540358046001c82b90ef02f205fc8048fbd28764a32003c023130a008c07e80072512224c8b0823320123ef400e90d902ea43bc2bd846921c2087c22f400780f203f4003803522c1001e01180111eea308c80480631826079486981e721e2126407e893b11fa40c40e58221034e06bc0b08007051a0a4484290c311e60904936804105e2075c047879d21e642dc370827107de190c441888682c30044611900918260794869849901fa24ec47e903102264a5c86c816124c642120b0c3750566106c20e845b21c102ae06c80c901b61384055407fa57609a2009c01100fe004a0afc24b011504b60088025033a06b40fe825902be139c93c816081df01dc008830880070f3400880bd00062fec5ff8011004601f4071800f0096157c10084f90bda218c42f87c511920044011807d01c6003c025855f17ae057410784770311000e01180030af60e7c0118011000603bc2bd81e9079a1b345fd40038096065412e83cd0022156c2d78bfb09f204b411485e5037a2fdc35288610f02000c42781f484bb0044071828710be44fc41686a515ae2d020fac48f226207d2109c0111746079c109419580220652017d2b122e6116c00e842d22c600bc086425b8756008a0edc01109e906ae4648022827b00441e681ec8023004401140598e661cd4040401180b20974008857e825b13e42ba410f821e012a07bc5b30b5a2c2a02cc02307661dbc02c406f84861c14152405981ee016401182a700de0b5c4e2405981ee016422382a700de19848d940f780b2111c09e802305ae0974037876b00b214d4153809f035603dc09686cc83570f4c1e78adc834b06945538657155906963308a22827b01bc153813c82b7188401140ab9736097a02cc0230766069420c8023286e1c5419c80590c2a4b6a02cc023286e1c5429d8023064e50dc38b94a302b6241c1d9876b054e01bc0b786cb015210ac02c825b01564cca0d2c023286e1c5c15381db034a103c54183c0834b008c15381db0c561dac1d994a305a2200a0adc0230ed60ecca5182a703b60cb416e815b266900be8b9845b031e00bc0d5418f855206941578483031e3a42157d1110b1640d20d2c48908f60692154c2a9091211ec77e42a99e22120c88a42a78046076c08842a585063b8214bc2970507090c14142979dc2092c12140c3983a2fec62a80c317cd0a26a0d8022850b1c1442490cf08fa434a13ac2750a422a8213ac5b304e90a0e24490e084ff11a42418ee084ef157c2ac806684eb16b4542426b879229a2045c0230ea21cfc1404087810e022a134d17304bd099e0f9821284c700940fa843704c307d412fc0250219096606b91c28493143439a878881cb16a40a3402380ee008c07242458a6206e40ab810c838f11c427f8fba808f011c23e81c6848711dc2378ee48477086476f847121a90866232847d1dc107be0f7801483e3067400a41e19dba078423e847101b2433c2e990d083c3414476e827502fa47947db41ab83c2310a0ccce5d09163f520cbce5d08ee3f320bdd00921de05ec0bc8ee523f2415a0c7cf090b163c42045c08b03f9062e651801482872ea43d9407faa86067401281fd00fe050c0f8886a810b021448f416185b207120afc3c5078607cc4c34157847643a2082c19d0405039e08b8c4280f7577400a401180f6004403b80e580360662052c0e701ca3ed2010cf8b1c9a11c47c64011876601dc0108011011900860ed876b076601dc01080a1829a027e04f8fb90e0a3eec23b846f1ca649947de409f88f611a47de88491f750086010807b00ee065c1d9810500f601dc01081970ed60e1c32d81648107020c3c5407b811a01ec011c01b024a008a03dc07707660042010c0bd025200840af81db12ba086403c81c31eb206aa010c243074e008404f8f59254a05b4aa280c501b20ae2010c0210bf6076c094807b00ee055c29d87150e321c74012818f031609140b080a1014a0a6414986270c9a23fa122c5fb12ba12e4980418b8e2a546a0abc0210bf604a41b9815e814302842d98156814b0b940528e7d02e23a92052c12908d605f4122402180420e9c5ce40218252076c03d82490bde029429d87150e3a062c010825504b2091423e8ef484b305f40b88e7308ca39d2010c129014a14ec38c81db00ee0a6403c895d02c2189c3308020814b04a40ed807b049201dc052815e849314f42ff85f924ca31641d242438432057e0ed80770ede06620abc15f025a055a120cf7521860b3c842423da01205c482b423ba1e2) (q (ReplayFast.packedGroup 6 0x339206dc01114d102e60088cd2816b004466f40a580222f5a03fc01118c901d63a9802280e700445b94061802228ba022c01116f100ee0088c5e806f004463440358022336a00fc01119c5006600889a68013004466840058af6008a000c001004600440048fcd000a001c1d58e5d0332120c2bf8fcb00fe108c95d92b12a0e3f5c9ad80d9093200dc13a400988a200040cb40058012000600382931f5a0a647d4822b000a3ed4177807900020294167917f1fb2093c66787fb0c5a4f347e640098046004400780051f6a001c1d58e5d00c203ac0cb84831f961c1421192bb256218b4a838fd7090a3f647e186e500890016003829b0332008c0088007000a27e414d8e5d0172065c24191731f96108c958868101b603243da400580460044003828f1f5a0a547d480730f261f9ca6d8fd9003e08ac14d8e5d075600140b6816b173a4a940e5802d1fae3f0c6f6800905f60064269827b0e9e02e405a8fd30c5a19fc30d400580460044003828f1f5a0a547d480730f261f9ca6d8fd904560a6c1d58f8d03823f0c7a0800504aa040c00e40058046001c1d580730f261ee47c6828f1f5a0a547d4822b0fce07047e180750e9e0a6c72e803b1fae00d40028f9307760ee47d88d370c5a18cc1588fcc800b3e347eb81dd0f961ee408987ff04fa064c00285ab083620442b84035804600440ee8007051e3eb414a8fa9045601cc3c987e703823f0c3e583ab0bce09d40f580351f2501d6011801129363f5424280fb0bce3f5c0f589951f2501ce0118011003e001c14d8e5d052a3ea401d83ab090601d40cb8fcb2562036424c803782da095200fc011000e007c1478fad052a3ea4115829b1cba037c0748f9f006e126449d801d11fa3e347e18f9300e6407205cc1970046397400380e11f6a03ac3a7848322e63f2c7e9870505fa01b432180b9051623447ec8fa91f621b949cd401980223f540039289173a4a947cf80191fae17f47e185df0cbd0386011800701c21cfc07a829b1cba120c17e8fca81eb0a3c00340ed80220da2070c007053639740cb84830e0a3f2a05fc02305320b6a049c023051e0a54049408b802202fa03dc01108c5010600891c0806f004408181d8803b00449844019830606047cf401580ee012c0118007075600dc07180690ade01044788015204217fc2fb821700323f540b98f0f22c208cc00e92b905410066449808a802b0044011807b000e0eac01b8bd7008223c407180150bf6046412a93192572101436440158046001c1d5804100f600dc478813700d20f5407185f1002a038400c85b30199006609581310be207dc003902302e63c4494b8a43052641ac84890ab08720aca00ac5f103ee251498c81b92c36248c1e0801900b61c7438d8b75002a2f842d9843d20d503867eb80050b6645cc08240418046004403d8007075604dc5eb803701c605340208acb023602440ff8f9f0be22e8c017800480f7008c008800700f6038c01b83d7075601a403e815d0ade0f5404880e10b5217c47e78fe7159a046473c848302fa230a070c01102ba17ec81181f70b6603b456680cd833a062a048cb9d251217ea03dc0110046001c071803707ae0eac034807d02ba15bc15a902080d300440f683d717b1010600880e3029a023c2b78fd5025e046c1eb81d4806f00dc020406380460eac4f68b9d00f501060118011000e053403180e307561d7c02092a50ec2121497e8255053601e414c829322c208cc00e845b00d202447e584691f990246071812f12fe046a034cf8d1ffe3d0c7f98ff7202e04bc115843d039901060118007029a038c031856f07563f0c097811b15a20574808808313da05b4aee85b303dd00de011800701c6018c2b783ab01c200dc0208b9d0be24044830817702323bc2020c011004600dc00380e300c615bc07083ab0bf644149448217202201a487e91732202010438e810d0b66162c03e9033037206ec7e18173077a0f2c7788b450536498c1704041804601a487e80070e9e069c08484ed220e0104778817309063f0c87d93410b4d0106003829b00f2498c8638f770082421a034c46908ee43ec94b8ef0806f008c008800701c6018c2b780e10e9e0eac3af8761090a033404885fb173e0844034830f01ea04248e081fb006e06340ce8a41010103d600880230ebe001c1d5848501c61c741a183b912720054230803717c61efc0404091802212143b081f30be21abc04881b508650386011800707561d7c88185f702461d94048c011090a1942047c13d159d018e0118011000e038c1d58bd9180205744a8875f027a158c56780830b5216cc2fd81471ef2085c808848500d206dc8128fff0df61b9460640439802159c1cc40358226064a003c00721de00d423990e0806b00d402180f11dc9010e01a800721de120438290d8806b008c3ab80078022001c03b80351f7a010c031808f1746087c230809921c1023e04790d900c611a424190e11dca01e48b1801d0555023e03180351f7a4a5c7728039252e3b940d38007011e03847ba408f89760232031c04300ee018c10f808f0bf64b1487081190485023e02180351f7a01dc0478165043e196c1c3408f8046018c02180351f7a001c03b941b01324de496290e080c715fc021c0110512010c8708077000e038c031845504d5018e0088077000e132a01ac023006a) (ReplayFast.packedGroup 6 0x4c3a010c125004100ae23794e88043001c12d81750086069c089800f00b2086c0ac8199007e012495a9269252e06dc2f8802f0186024401588b92ab2008402b88d8804301dc010805d17a900ae003815902ea010c0898199007e086c0db85f1005e003c0d3828f0206192c326811518e21c64309802b0a0d0086003800f04b601dc45c86db0036324c0a682bf00aa011c0a98001004251f4244827280b3079408b4055829a23ac4898fc71f8a3ecc0008f8909b61b8c17981dd01e608da024c00702ea010c089821b036e17c401781a7062e0a4c90c80fd11b610d2021c01b007e01dc018403f8d3e00ea01cc0e312f600e201dc443041d00e61e78060806f0634156819c803f1b44275817e8017138c0bf400980fa07d40c9856c800f06ac36f8289001200dc13280bd001600e401d803f000e0a7400f403f801200dc13280bd01a6118407682a2800f090c0038219050608ba01dc03902e6002c2bf8009006e099405e80c70192200c230803f000e0a5c11d403982e6002c2bf80370012498c03c810100c900de00480370c4a1c4c03a4037801226ac00580770d42075a00fc03f1005007603b81bc801301dc14480bd0012020432d81cc8013002c00480bd003a0a2402c8077003e08b400f81730aa216bc01b820b08aa32345c0843d1096322c45a9352806f05cc2a880371af6322427c809a806f05cc2a88077087a00e41e4812a803f05cc2a8801f006e02d405c843d007100de2d7820b08aa00dc091401f8296047c00f803a806f10f4646401d801600740048067006e010c09880771295010e098807707ae022c02184f10472314201bc009003a002c033828902e601dc2a881db0242082c0e5403580ee076200ec077003a038c01a83c9021100d603b801d01c60a2432b8228803b05cc004875f0512002c03b80350306007423080370092169c8fc86368093001c0b9818308c21d7c03d81c7017a07ec024929708f623d2024c99f049a1d8c77540378016080434d932f00e900d6144803501e2012480d9265006e0154234905280ab00d4024901b00121d7c005926502721afc03c80551e7a3e1c80681b3039203da02ac0350092406c1448171013d00de803803720a90126144803501e2001c237847b02e6401c86a90550a6a00de0b88fba806b01dc0b980090ebe0a2448d85a7121200d4003863708fa4b1423093cd1dd23bac0f7876303c100d603b81731236169c4848289109209fa004c17b00120f2401a80090512002c03b8beb01c603bc03b8207184211540ae90071fc2060c2304035801204ec004828900ee2004004828901020f2405e8077001605cc5f181ff025605747f08211000d002603e800902f603ea00fc50d02e6154403b8603087a194c8c680eb236a20e2004c00902f600da004c0770512002c0ae800903da401c22a80f507a204440a3400980ee057400f800901c200d41a2860303520154098802508aa0434803403f820e046201cd3732319002e10f806f001e002c078846103de0a1476e400b82e6001403b800b00e2003c03785db007e028402480e301323b8486880390316087482a85bd026a04f2024c07702e60014005814d001e0124126818b0439028601f807100de002c0b98005001e01dc80390030132062c10e8048807f05cc0028077001601c403780a10016003c2ed900700f243447b9818b007e087482a81710366073c27240a1870e11541d1807c80e301dc0b9800500160282037c07702e60014005814d001e027c023c8a702360f5c0f581d504da04c2005c071008e05cc03785f5001605ca023c21f02e601c40028077008e06ec03a87130036343c0d2891b2c36151c05441a58c6e14040d241bb90924b142fd404782e617d400385f100e2085c0dd863722e6011c101421782e617d403888690c6d01c60b9821f01e201e400280770d0a17d410b800708f601c210fc173000a087a038c07108de08ba037c173000a087c0374121824204c2120c3c902a108f60f78266816b02d427c814a845f43541198ee08257012c27c8c46803b062c00e410da2e64b140864003800604aa0e0c00f0222044a018c0310381030e0ac8a5c802300440614229802209aa0eac01103a9088e008822e80470044111400d80220032007c00f0045025e0088096844300441d642098412008a10ec01125f9086e00892868423004412b8022841f1e3401140d580220352100c0110c7d02b6056802283ff004429741fb80220fba0dfc1bf004507d6008864483e7004421d41ef802212120f6ca47004507ae008840c83d3004442941e7802256320ecc0110aa9075e0088998839b004428841cb802219d20e0c0112c0d066e008819a837b004429441b780222e8a0d7c011075d06b63f88022834f00441c9419987da008a0cbc01115f506560088a2a83270044575418b80221d820c1c0110931060600894b682ff4d6c011417d80222c020bdd47f004505e6a4d802282ef50ec0114175a532008a0b9c759004505ae3a8802282c31d3c01141598e7e008a0abc73d0045052e0088cc8828f004457941378022232a03ec01100f904c600881ec8257004456641238022335a08fc011198d04660088340822f0044200411580220872089c011044104260088a66820b004450d40fb802229c207ac01117ed03ae0088bfa81c300445ff40df8022))) (q (ReplayFast.packedGroup 6 0x4f5a007c01b001d00560a883d701d5004e00080691821002e00d8077006201dc0028181001600740d58013002a007c3c080170ade006200fc00109e221bc34989ab007601242bb82810056016498c809c8033005c0f495b107ae22bc41d83cd27fe0f2c48b8b45156a0fec0ae80e50105005e00081e6802b0004002800b003a06ac00980170bb6005400f8781000200640f3401f800a21bc349860b0076058a00cc3cb167e2d1451d95b0802f000402585bf09f24ce4430885f107644fc1e58b3f16862d54ad885c10a59004e005801d0cb600fc07a400b8356002c1ae801b03d1003e0d581e8801700040028345079204c4005801900fa057439d850d0ab22f943e1880d108e06140c393fd015e152c2a681d301d20bec26b826f10320f7a005c00b107200041e4813127f601f2005c0010e6e0f24098834510162114005807d049205749fe80af0a1a2f942a583db07b208c42a687c30b6a18d40c2818701d208fa005c001079215bc09840098266022a002c00102f2003c2bf400180de002400580d900024ac429d400387920412000c00b01b2035c0008003000a015401788db0e5d00160018001015a0024002815900ee0664037801b0aba14ec34d802900aa05a431c833e8007002c0658009000a00040ac807700de000c2ae81d10a7602ec5a7819f0162009c80c40038ede004c021800102b2066400589910d92000c00283cf01a9004e00580c5001201bc119853a8017009443b800102b201bc004853b002e094c00d819123ce002c0218013005a007c81d846f207900b68f3800104a6009402b8013002e002c021904d08de412a00fd1e70002094c03780090a76056400d802500f201dc002855d03a202ec0168b4f0162184411980c7057e004c021801f0f421fdc5ae803d1ea1007e00b91e70002094c03780090a7605640128077000a15740e880bb005a2d3c05886110026010c005801f035605b409381a3080e09440cc912900b618b441187eb199e0e12012c0170002056412991e7001600140cc804300e9007e00b806f001214ec000825323ce002c02180c90466004c364401780de002429d800102b2094c00d81d102d601dc002855d23ce4ac406780c901da2d3c11980f9009d004e002800102b20664111400b80260026002800102b205ac03b81990a6a0024295804d00160c5c00f80e7002e44740b3825e802f007c021800102b205ac29a800500ee0024295804d0016190418b806f1676042c00b81990412249414f801b11a2053c06a401f800a000403b815902d60024295804d0a6a002c18b810b02de06644c8869b015a00a4261400b801201dc002816f22e6116c95c825f01b2039a001c0050002056403b819900050026000815900de00241ad80d10c221dbc0604009800205640b5808d00ee001436585350332010c02e8149009a014c0048033062e1904005829d0cce006c34a80d5057e053a005c08d00020564037805f0dda1a4412380c080130014000815900ee0524026816f03320364004914f0156002c2718247008100260008077000a05640b5816f0a6a066418b9173003e4ae40c78024800b00040ac80708003010c000800500a201bc12585368003000403380570011019e037901b24ca14ea004c1110012019c11040098002012403c800908c2010c039903d209a41bc7ab805b00d501ce000804900f20024230804308de3d4c81d904b0dd2016c13c904080d74114177822b049e2892033c65b017a06ba004c00100de032430b40018002002402c8067028221248b98705258a11841ad818f01b20444621406780ce002403583170a6a26e2033c07700cd01ae05e81110012010c00985350c82088432d81ae802701bc125853a801301bc0af8536800301cc12f816700f601cc12f89e30026010c18b83030d920a0429a800904421154258800100d609840df400180023c040598f7c80d70a04039825f13c6010c3648013032a03fc7ac83170a6a0254181819714420884022800908aa01ec03b802b0366098c03584b10bc501ee03981f904bd01ce009804300e613ac05581df09de1b24004819504421154022912309123c1a039c0730342175c962806f02ae06ac05b80bd0026021c021801b28aa022414f815b00eb088c364407380de07f44f1808d02ce12bc18b4013808601bc98081f10026067409681c50286078c0ef8084808701cc02180050221010e037804280e701bc03980438a6e010c29c4073800a044a001c84d000501c60cc8110808306ac020400b842a002a037c71502d614c403b89b900cf006c0184025804a45cc12f84eb22e610da028c0050bfd0116033804503561aac120807703560114352805080cf011435586a5035601dc03f805195ae07a2022c07700ce011435580eb0d5a01443c040678d4a1aac356804500ee0dbc3af878100ce2b5c34b809712da2da415b88e5036a1c6c52b81f3060a028a033c0bd0379011632b83cf0d5a1aac35283c9008a048c56b8072808b02f406f8235008901962b5810e800f02fc00340638126001a030c063000d01768b7800680b70a4c003405982c2001a02bc29b000d0156147800680930a64003404380b601dc02181b90a55010e299804303fa12bc98040438382092c0bb83e300b6010c02481ad0221012611e8b4a8087044c10981ac806300c40be402f82b2) (q (ReplayFast.packedGroup 4 0x1403b800d0ca6036c0108931023a2eb2005c0070275002600380348007001c03b80e300060514003c0770002001c004800a800f001c0058005001e06ac000801900960f5409480470026004400a801718420f5c03e40178096143400b80e10b5e13e411240178096081c00b81b1030649e4066401597d602945ed8207027e00dc3c083c3056e558a007c00f000a005462a801b0002001400a8c2106de001c0058047011a004c09480210392037421f85a906e100560008005000e0dbc0058047002604a400a83d700fa196c0118021041a037200cc00100ca09dc6004017840e06c406e40078002003c002800b0252006400b801d02ba001c0b28c55010616cc06e40078002006400b8005001604a400388a701c20f2c4988b54800f0004007801d02ba006400b800b0252020c2d980610cb603740478387025e075400386612885001e0008129000e01b403182050632244a00ec0010032005c0058129183a30040978ad10cb600747ac81c2803b020403e8661182e001c0368063040a0c645a24019800215bc2b18c00802f003c0108005002e006400dc65b18950066002800f0042005c00c80450a7e05540cd401980021cdc01081f70ece22bc458883b0f8a196c604808102ba0dec8c6846b0311005e62a8c47183a011422a815d044e) (ReplayFast.packedGroup 1 0x5e800119f6001c03b80388003001c03b803900020024003800b02121a8c00180a7026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35701 : (runProg 6 (evenMask 217) (s35701,get4 s35701 0) p35701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35701 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7244,(R u1 Z4 1)⟩,⟨Z771,Z4704,Z771,Z771⟩,⟨Z1604,(R Z5373 u107 107),Z1604,Z1604⟩,⟨Z2507,Z6418,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z7515,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z4867 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1833 36),Z5486,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2758,Z6765,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z367 71),Z4098,Z7782,(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5017,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2070 102),Z5765,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2940 57),Z6864,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z561,Z4343,Z561,Z561⟩,⟨Z1370,Z5269,Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u107 107),Z5858,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3321,Z7021,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7283,(R u65 Z25 65)⟩,⟨(R Z807 u76 76),(R Z4744 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5389 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6610,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3863,(R Z7593 u28 28),Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4888 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1903 102),Z5612,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2816 126),Z6788,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4215,Z7824,(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5037,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z5787,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4462,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1421,Z5285,Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),Z5962,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,Z7078,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7416,(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4783 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),Z5405,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2657,Z6720,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R Z3984 u76 76),(R Z7690 u28 28),(R u71 Z318 71)⟩,⟨Z1076,Z4932,Z1076,Z1076⟩,⟨(R (R u102 Z1974 102) u110 110),Z5629,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2858,Z6815,Z2858,Z2858⟩⟩,⟨⟨Z483,Z4251,Z483,Z483⟩,⟨Z1232,Z5195,Z1232,Z1232⟩,⟨Z2196,(R Z5810 u107 107),Z2196,Z2196⟩,⟨(R u121 Z3048 121),Z6910,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4606 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5302,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2429,Z6054,Z2429,Z2429⟩,⟨Z3428,(R Z7136 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,Z7456,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4829 u76 76) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5437,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6745,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4032 u76 76),(R Z7749 u28 28),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z4951,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,(R Z6841 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z514,Z4292,Z514,Z514⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨(R u36 Z2250 36),Z5832,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3230,(R Z6961 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z733 71),Z4654,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1578,Z5321,Z1578,Z1578⟩,⟨Z2463,Z6206,Z2463,Z2463⟩,⟨Z3489,(R Z7192 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R Z7252 u28 28),(R u1 Z12 1)⟩,⟨Z779,Z4716,Z779,Z779⟩,⟨(R (R Z1631 u28 28) u64 64),Z5377,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6450,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,Z7539,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z4874 u76 76) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5494,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2767 u125 125),(R Z6769 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z386,Z4112,Z7791,Z386⟩,⟨(R u71 Z1167 71),(R Z5021 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),Z5771,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6869,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z571 u28 28),Z4352,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1377,Z5273,Z1377,Z1377⟩,⟨Z2295,Z5862,Z2295,Z2295⟩,⟨Z3327,Z7044,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7300,(R u65 Z29 65)⟩,⟨Z811,(R Z4749 u76 76),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5393,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6650,Z2611,Z2611⟩⟩,⟨⟨Z294,Z3875,Z7614,Z294⟩,⟨Z1027,(R Z4892 u76 76),Z1027,Z1027⟩,⟨(R u102 Z1951 102),Z5616,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2827,Z6795,Z2827,Z2827⟩⟩,⟨⟨Z440,Z4222,Z7834,Z440⟩,⟨(R u84 Z1215 84),Z5043,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2160 u58 58),(R Z5794 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨Z653,(R Z4554 u107 107),Z653,Z653⟩,⟨Z1427,Z5290,Z1427,Z1427⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7427,(R u1 Z45 1)⟩,⟨Z859,(R Z4792 u76 76),Z859,Z859⟩,⟨(R u102 Z1756 102),Z5410,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2661 u116 116),Z6727,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3998 u76 76),Z7713,(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),Z4936,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1981 7),Z5633,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z6822,Z2863,Z2863⟩⟩,⟨⟨(R Z487 u76 76),Z4263,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1256 u29 29),Z5201,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2210,(R Z5814 u107 107),Z2210,Z2210⟩,⟨(R Z3069 u107 107),Z6925,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4623,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5306,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2437,Z6074,Z2437,Z2437⟩,⟨Z3439,Z7145,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z7464,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R Z4833 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5442,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨Z2719,Z6750,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z339 7),(R Z4046 u76 76),(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z4981,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5649,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2897 52),(R Z6845 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4298,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1337 u94 94),Z5221,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),Z6976,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1582 93),Z5325,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6270,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3500,Z7198,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z7260,(R u1 Z17 1)⟩,⟨Z788,Z4727,Z788,Z788⟩,⟨Z1649,Z5381,Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z6506,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3840,Z7558,(R Z269 u38 38)⟩,⟨(R u84 Z1002 84),(R Z4878 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5500,Z1885,Z1885⟩,⟨(R u126 Z2800 126),Z6774,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4118,Z7803,(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),Z5029,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6875,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨Z1386,(R Z5277 u107 107),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z5867,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7061,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R Z7357 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R Z4774 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5397,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2620 52),Z6706,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z7634,(R u7 Z306 7)⟩,⟨(R Z1049 u29 29),(R Z4900 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1957 102),(R Z5620 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2848,Z6805,Z2848,Z2848⟩⟩,⟨⟨Z455,Z4235,Z455,Z455⟩,⟨(R u84 Z1221 84),Z5049,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2166,(R Z5800 u107 107),Z2166,Z2166⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4583,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u84 Z1435 84),Z5294,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2412,Z6006,Z2412,Z2412⟩,⟨Z3390,Z7113,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7444 u28 28),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),(R Z4796 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨Z2665,Z6737,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4018 u76 76),(R Z7734 u28 28),(R u71 Z327 71)⟩,⟨Z1103,(R Z4943 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5637,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,(R Z6829 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z491,Z4276,Z491,Z491⟩,⟨(R u121 Z1271 121),Z5205,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,⟨(R (R Z3118 u116 116) u128 128),Z6934,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5310,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2449 u107 107),Z6118,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3446,Z7155,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7471,Z141⟩,⟨Z910,(R Z4837 u76 76),Z910,Z910⟩,⟨(R u36 Z1825 36),Z5471,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4058,(R Z7760 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z4985,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5754 u107 107),Z2030,Z2030⟩,⟨Z2914,Z6851,Z2914,Z2914⟩⟩,⟨⟨Z547,Z4306,Z547,Z547⟩,⟨Z1352,Z5240,Z1352,Z1352⟩,⟨Z2258,Z5846,Z2258,Z2258⟩,⟨Z3256,Z6987,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z749 71),Z4683,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1586,Z5344,Z1586,Z1586⟩,⟨Z2487,Z6354,Z2487,Z2487⟩,⟨Z3506,(R Z7205 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7269,(R u65 Z21 65)⟩,⟨Z800,(R Z4736 u76 76),Z800,Z800⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5385 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6542 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3859,(R Z7589 u28 28),(R u102 Z286 102)⟩,⟨(R u84 Z1010 84),(R Z4884 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1898 102),(R Z5608 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2809 126),Z6784,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4196,Z7818,(R u65 Z421 65)⟩,⟨Z1197,Z5033,Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z5782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4450,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1390,(R Z5281 u107 107),Z1390,Z1390⟩,⟨Z2334,Z5871,Z2334,Z2334⟩,⟨Z3355,(R Z7072 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,Z7392,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4778 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1714 36),Z5401,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2651,Z6716,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),(R Z3939 u107 107),(R Z7648 u28 28),(R u7 Z312 7)⟩,⟨(R u93 Z1060 93),Z4927,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1966 102),(R Z5624 u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2854,Z6810,Z2854,Z2854⟩⟩,⟨⟨Z462,Z4244,Z462,Z462⟩,⟨(R u84 Z1225 84),Z5054,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),(R Z5804 u107 107),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,(R Z4600 u107 107),Z679,Z679⟩,⟨(R u93 Z1485 93),Z5298,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2424,Z6030,Z2424,Z2424⟩,⟨Z3422,(R Z7129 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R Z7449 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z4806 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1803,Z5433,Z1803,Z1803⟩,⟨(R u52 Z2671 52),Z6741,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4026 u76 76),(R Z7743 u28 28),(R u71 Z331 71)⟩,⟨Z1112,Z4947,Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,Z6835,Z2874,Z2874⟩⟩,⟨⟨Z499,Z4286,Z499,Z499⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5212,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2246,Z5826,Z2246,Z2246⟩,⟨(R (R Z3123 u116 116) u128 128),Z6942,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4643,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,Z5317,Z1571,Z1571⟩,⟨(R Z2453 u107 107),Z6154,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3469,Z7166,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3808,Z7503,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z938 u20 20),(R Z4863 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1829 36),(R Z5477 u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2748,Z6759,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z363 71),Z4072,(R Z7767 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z4989,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),(R Z5758 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2928 u128 128),Z6858,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z553,Z4318,Z553,Z553⟩,⟨(R Z1363 u28 28),Z5244,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2262 36),Z5851,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7009,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z764,Z4696,Z764,Z764⟩,⟨(R u93 Z1591 93),Z5348,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6382,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3522,Z7223,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7248 u28 28),(R u1 Z5 1)⟩,⟨Z774,Z4707,Z774,Z774⟩,⟨Z1606,Z5374,Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6422,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7516,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4868 u76 76) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5488,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2761,Z6766,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z368 71),Z4103,Z7787,(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5018,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2071 102),Z5766,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2941 57),Z6865,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z564,Z4348,Z564,Z564⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5859,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,Z7284,(R u65 Z26 65)⟩,⟨Z808,(R Z4745 u76 76),Z808,Z808⟩,⟨(R u65 Z1689 65),Z5390,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6614,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3864,(R Z7594 u28 28),(R u102 Z291 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4889 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5613,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6789,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4218 u107 107),Z7826,(R u65 Z430 65)⟩,⟨Z1210,Z5039,Z1210,Z1210⟩,⟨Z2151,Z5788,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4463,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1422 84),Z5286,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5970,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,Z7079,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7417,(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4784 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1744 102),Z5406,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2658,Z6724,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R Z3986 u76 76),(R Z7692 u28 28),(R u71 Z319 71)⟩,⟨Z1077,Z4933,Z1077,Z1077⟩,⟨(R (R u102 Z1975 102) u110 110),Z5630,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2859,Z6817,Z2859,Z2859⟩⟩,⟨⟨Z484,Z4255,Z484,Z484⟩,⟨Z1235,Z5198,Z1235,Z1235⟩,⟨Z2198,(R Z5811 u107 107),Z2198,Z2198⟩,⟨(R u121 Z3055 121),Z6912,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4610 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5303,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2430,Z6058,Z2430,Z2430⟩,⟨Z3433,Z7140,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,Z7458,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z4830 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z5439,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6747,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4038 u76 76),(R Z7750 u28 28),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z4953,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),Z5646,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2884 52),(R Z6842 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z515,Z4294,Z515,Z515⟩,⟨Z1322,Z5218,Z1322,Z1322⟩,⟨(R u36 Z2251 36),Z5833,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3231,Z6965,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z736 71),Z4655,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u29 29),Z5322,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2472,Z6246,Z2472,Z2472⟩,⟨Z3491,Z7194,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R Z7253 u28 28),(R u1 Z13 1)⟩,⟨Z780,Z4718,Z780,Z780⟩,⟨Z1637,Z5378,Z1637,Z1637⟩,⟨(R u121 Z2538 121),Z6462,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,Z7541,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4875 u76 76) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5496,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R Z2769 u125 125),Z6771,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z387,Z4114,Z7798,Z387⟩,⟨(R u71 Z1169 71),(R Z5022 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6870,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4363,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1378,Z5274,Z1378,Z1378⟩,⟨Z2310,Z5864,Z2310,Z2310⟩,⟨Z3333,Z7046,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,Z7303,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4750 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5394,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z6674,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3880,Z7624,(R u7 Z302 7)⟩,⟨Z1030,(R Z4893 u76 76),Z1030,Z1030⟩,⟨(R u102 Z1953 102),(R Z5617 u107 107),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2830,Z6799,Z2830,Z2830⟩⟩,⟨⟨Z444,Z4223,Z7843,Z444⟩,⟨Z1217,Z5044,Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5796 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z654,Z4562,Z654,Z654⟩,⟨(R u84 Z1429 84),Z5291,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,(R Z5990 u28 28),Z2402,Z2402⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7437,(R u65 Z62 65)⟩,⟨Z864,(R Z4793 u76 76),Z864,Z864⟩,⟨(R u102 Z1757 102),Z5411,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2662 u116 116),Z6730,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4000 u76 76),Z7714,(R u71 Z324 71)⟩,⟨Z1082,Z4937,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5634,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z6823,Z2864,Z2864⟩⟩,⟨⟨(R Z488 u76 76),Z4264,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1265 121),Z5202,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z5815 u107 107),Z2212,Z2212⟩,⟨Z3071,Z6928,Z3071,Z3071⟩⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5307,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2441,Z6082,Z2441,Z2441⟩,⟨Z3441,Z7147,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z7465,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z4834 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1822 36),Z5467,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z340 7),Z4054,(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨Z1129,(R Z4982 u107 107),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z5650,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6847 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4303,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1339 u94 94),Z5237,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,Z5841,Z2255,Z2255⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6982 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4671,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1583 93),Z5326,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2479 u64 64),Z6318,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3501,Z7199,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,Z7261,(R u1 Z18 1)⟩,⟨Z794,Z4731,Z794,Z794⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5382 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6514,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3841,(R Z7568 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z1004 84),(R Z4881 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1893 u38 38),Z5504,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2803 126),Z6780,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4190,Z7808,(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5030,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),Z6878,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4439,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1387,(R Z5278 u107 107),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z5868,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7063,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7365,(R u65 Z34 65)⟩,⟨(R u1 Z827 1),(R (R Z4775 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5398,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2623 52),Z6713,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3884,Z7636,(R u7 Z308 7)⟩,⟨(R u93 Z1051 93),(R Z4901 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1960 102),(R Z5621 u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z456,Z4236,Z456,Z456⟩,⟨Z1222,Z5051,Z1222,Z1222⟩,⟨Z2171,(R Z5801 u107 107),Z2171,Z2171⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,(R Z4594 u107 107),Z663,Z663⟩,⟨(R u84 Z1438 84),Z5295,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,Z6010,Z2413,Z2413⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R Z7445 u28 28),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),(R Z4797 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1770 36),Z5415,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u52 Z2667 52),(R Z6738 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4022 u76 76),(R Z7736 u28 28),(R u71 Z328 71)⟩,⟨Z1105,Z4944,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,Z6832,Z2869,Z2869⟩⟩,⟨⟨(R Z492 u76 76),(R Z4278 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5206,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2243,Z5822,Z2243,Z2243⟩,⟨(R (R Z3119 u116 116) u128 128),Z6939,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4634,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5311,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2450 u107 107),Z6126,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3447,Z7158,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3803,Z7474,(R u36 Z159 36)⟩,⟨Z915,(R (R Z4859 u76 76) u107 107),Z915,Z915⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5472,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6756,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4060,(R Z7762 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2035 36),(R Z5755 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2920,Z6853,Z2920,Z2920⟩⟩,⟨⟨Z548,Z4307,Z548,Z548⟩,⟨Z1353,Z5241,Z1353,Z1353⟩,⟨(R u36 Z2259 36),Z5848,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3257,(R Z6994 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z751 71),Z4684,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1588,Z5345,Z1588,Z1588⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨Z3517,Z7210,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7273,(R u65 Z22 65)⟩,⟨Z804,(R Z4738 u76 76),Z804,Z804⟩,⟨Z1659,(R Z5386 u107 107),Z1659,Z1659⟩,⟨Z2556,(R Z6550 u28 28),Z2556,Z2556⟩⟩,⟨⟨Z287,Z3860,(R Z7590 u28 28),Z287⟩,⟨(R u84 Z1013 84),(R Z4885 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1899 102),Z5609,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6785,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4202,Z7819,(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5034,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z5783,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,Z4451,Z632,Z632⟩,⟨Z1391,(R Z5282 u107 107),Z1391,Z1391⟩,⟨Z2336,Z5872,Z2336,Z2336⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7404,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4780 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5402,Z1720,Z1720⟩,⟨Z2652,Z6717,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3955,(R Z7649 u28 28),(R u7 Z315 7)⟩,⟨(R u93 Z1064 93),Z4929,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1969 102),Z5625,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z6811,Z2855,Z2855⟩⟩,⟨⟨Z472,Z4246,Z472,Z472⟩,⟨(R u84 Z1226 84),Z5055,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),(R Z5805 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z680,(R Z4602 u107 107),Z680,Z680⟩,⟨(R u93 Z1487 93),Z5299,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2425,Z6038,Z2425,Z2425⟩,⟨Z3424,(R Z7130 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R Z4807 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5434 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6742,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4028 u76 76),(R Z7744 u28 28),(R u71 Z332 71)⟩,⟨Z1114,Z4948,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2875,Z6838,Z2875,Z2875⟩⟩,⟨⟨Z500,Z4288,Z500,Z500⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5213 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2247 36),Z5827,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3204 126),Z6950,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,(R Z5318 u107 107),Z1572,Z1572⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3470,Z7184,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z194,Z3809,Z7505,Z194⟩,⟨(R Z940 u20 20),(R Z4864 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5478 u107 107),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2749,Z6760,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z364 71),Z4082,Z7771,(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z4990,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2058 102),(R Z5759 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6859,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z555,(R Z4334 u107 107),Z555,Z555⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z5854,Z2280,Z2280⟩,⟨(R (R Z3261 u125 125) u128 128),Z7016,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z765,Z4699,Z765,Z765⟩,⟨(R u93 Z1592 93),Z5349,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6386,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3524,Z7224,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3551,(R Z7249 u28 28),(R u1 Z6 1)⟩,⟨Z776,Z4714,Z776,Z776⟩,⟨(R u30 Z1609 30),Z5375,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2512 57),Z6430,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,(R Z7526 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4869 u76 76) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5491,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2764,Z6767,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),Z4106,Z7788,(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5019,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2072 102),Z5768,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4350,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1373,Z5271,Z1373,Z1373⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5860,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3325,Z7042,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,Z7286,(R u65 Z27 65)⟩,⟨(R Z809 u76 76),(R Z4746 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1692 65),Z5391,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6634,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3866,(R Z7596 u28 28),(R u102 Z292 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4890 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1914,Z5614,Z1914,Z1914⟩,⟨Z2825,Z6790,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z4220 u107 107),Z7827,(R u65 Z431 65)⟩,⟨Z1212,Z5041,Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5789 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨Z1424,Z5288,Z1424,Z1424⟩,⟨(R (R Z2346 u110 110) u125 125),Z5974,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7418,(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4786 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5407,Z1746,Z1746⟩,⟨Z2659,Z6725,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),(R Z3988 u76 76),Z7698,(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),Z4934,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5631,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2860,Z6818,Z2860,Z2860⟩⟩,⟨⟨Z485,Z4256,Z485,Z485⟩,⟨(R u57 Z1239 57),(R Z5199 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5812 u107 107),Z2207,Z2207⟩,⟨(R u121 Z3057 121),Z6919,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4614 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5304,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2431,(R Z6062 u28 28),Z2431,Z2431⟩,⟨Z3434,Z7142,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z4831 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1819 36),Z5440,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6748,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4042 u76 76),(R Z7751 u28 28),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z4956,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z5647,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u52 Z2885 52),(R Z6843 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z519,Z4295,Z519,Z519⟩,⟨Z1328,Z5219,Z1328,Z1328⟩,⟨Z2252,Z5835,Z2252,Z2252⟩,⟨(R (R Z3232 u61 61) u64 64),Z6973,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4662,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1580 93),Z5323,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6258,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,Z7195,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R Z7254 u28 28),(R u1 Z14 1)⟩,⟨Z783,Z4723,Z783,Z783⟩,⟨Z1638,Z5379,Z1638,Z1638⟩,⟨(R u121 Z2541 121),Z6466,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3835,Z7547,Z247⟩,⟨(R u84 Z999 84),(R Z4876 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1840 36),Z5497,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R Z2770 u125 125),Z6772,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4115,Z7799,(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5027 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R Z4434 u107 107),Z599,Z599⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨Z2313,Z5865,Z2313,Z2313⟩,⟨Z3337,Z7048,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7322 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4768 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5395,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6686,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7626,(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),(R Z4895 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1954 102),(R Z5618 u107 107),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2836,Z6800,Z2836,Z2836⟩⟩,⟨⟨Z452,Z4231,Z7847,Z452⟩,⟨(R u84 Z1219 84),Z5046,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5798 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4571,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u84 Z1431 84),Z5292,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨Z3386,Z7102,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7439,(R u65 Z63 65)⟩,⟨Z882,(R Z4794 u76 76),Z882,Z882⟩,⟨Z1758,Z5412,Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z6731,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4010 u76 76),Z7731,(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),Z4939,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1986 7),Z5635,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,Z6826,Z2865,Z2865⟩⟩,⟨⟨(R Z489 u76 76),Z4274,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5203,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2213,Z5817,Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6929,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4627,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5308,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z6086,Z2443,Z2443⟩,⟨Z3443,Z7153,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,Z7468,(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R Z4835 u76 76),Z907,Z907⟩,⟨(R u36 Z1823 36),Z5469,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,Z6752,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z4055,(R Z7756 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z4983,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5651,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2907,Z6848,Z2907,Z2907⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4304,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1340 u94 94),(R Z5238 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2256 36),Z5842,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3254,Z6983,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z5342,Z1584,Z1584⟩,⟨(R (R Z2480 u46 46) u64 64),Z6334,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,Z7203,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,Z7265,(R u65 Z19 65)⟩,⟨Z798,(R Z4734 u76 76),Z798,Z798⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5383 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6518,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3854,(R Z7578 u28 28),(R Z272 u38 38)⟩,⟨(R u84 Z1007 84),(R Z4882 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1894 u38 38),Z5505,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6782,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,Z7809,(R u65 Z415 65)⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5778,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4446,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1388,(R Z5279 u107 107),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z5869,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7064,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z7372,Z35⟩,⟨(R u1 Z828 1),(R Z4776 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5399,Z1706,Z1706⟩,⟨Z2629,Z6714,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z309 7),Z3885,(R Z7645 u28 28),(R u7 Z309 7)⟩,⟨(R u93 Z1054 93),Z4921,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1962 102),(R Z5622 u107 107),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2852,Z6807,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1223,Z5052,Z1223,Z1223⟩,⟨Z2177,(R Z5802 u107 107),Z2177,Z2177⟩,⟨(R u57 Z3030 57),Z6901,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4595 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1443 u76 76),Z5296,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2418,Z6014,Z2418,Z2418⟩,⟨Z3415,Z7123,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨Z889,(R Z4798 u76 76),Z889,Z889⟩,⟨(R u36 Z1773 36),Z5416,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 Z2668 52),Z6739,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4023 u76 76),(R Z7741 u28 28),(R u71 Z329 71)⟩,⟨Z1106,Z4945,Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5639,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2872,Z6833,Z2872,Z2872⟩⟩,⟨⟨Z493,Z4281,Z493,Z493⟩,⟨(R u121 Z1276 121),Z5207,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),Z5824,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3120 u128 128),Z6940,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4638,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨Z2451,Z6138,Z2451,Z2451⟩,⟨Z3449,Z7163,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3805,Z7483,(R Z162 u20 20)⟩,⟨Z928,(R Z4861 u76 76),Z928,Z928⟩,⟨(R u36 Z1827 36),(R Z5474 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6757,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4062,(R Z7763 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4987,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2036 36),(R Z5756 u107 107),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6856,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z550,Z4308,Z550,Z550⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨(R u36 Z2260 36),Z5849,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6996 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z754,Z4688,Z754,Z754⟩,⟨Z1589,Z5346,Z1589,Z1589⟩,⟨Z2498,Z6370,Z2498,Z2498⟩,⟨Z3519,(R Z7217 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7274,(R u65 Z23 65)⟩,⟨(R Z805 u76 76),(R (R Z4742 u76 76) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5387 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6554 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u102 Z288 102),Z3861,(R Z7591 u28 28),(R u102 Z288 102)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4886 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1900 102),Z5610,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2813 126),Z6786,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4203,Z7820,(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5035,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),Z5784,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4452,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1392,(R Z5283 u107 107),Z1392,Z1392⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨Z3372,Z7075,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7406,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4781 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1726 36),Z5403,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2655,Z6718,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z3974 u76 76),Z7668,(R u7 Z316 7)⟩,⟨(R u93 Z1067 93),Z4930,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5626,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2856,Z6812,Z2856,Z2856⟩⟩,⟨⟨Z473,Z4247,Z473,Z473⟩,⟨(R u84 Z1227 84),Z5056,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),(R Z5806 u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3045 121),(R Z6907 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z683,(R Z4603 u107 107),Z683,Z683⟩,⟨(R u93 Z1490 93),Z5300,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2426,Z6046,Z2426,Z2426⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R Z7452 u28 28),(R u65 Z71 65)⟩,⟨Z895,(R Z4811 u76 76),Z895,Z895⟩,⟨(R Z1814 u100 100),Z5435,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6743,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4030 u76 76),(R Z7745 u28 28),(R u71 Z333 71)⟩,⟨Z1115,Z4949,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5643,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2876,(R Z6839 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨Z1288,Z5214,Z1288,Z1288⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6952,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4646,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),Z5319,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2459,(R Z6194 u28 28),Z2459,Z2459⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z7506,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z4865 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1831 36),(R Z5479 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2755,Z6761,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),(R Z4086 u107 107),Z7777,(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5015,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z2059 102),Z5761,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6860,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z557,Z4338,Z557,Z557⟩,⟨(R Z1365 u28 28),Z5246,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5855,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩,⟨⟨Z769,Z4700,Z769,Z769⟩,⟨(R u93 Z1594 93),Z5350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2505 u128 128),Z6406,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3545,Z7227,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R Z7250 u28 28),(R u1 Z7 1)⟩,⟨Z777,Z4715,Z777,Z777⟩,⟨Z1614,Z5376,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6446,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7534,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R Z4870 u76 76) u107 107),Z969,Z969⟩,⟨(R u36 Z1836 36),Z5493,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2766 u125 125),Z6768,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4110,Z7790,(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5020,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z5769,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z6868,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4351,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1375,Z5272,Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u100 100),Z5861,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7287,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z4748 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1694 65),Z5392,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6638,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u102 Z293 102),Z3868,Z7613,(R u102 Z293 102)⟩,⟨Z1023,(R Z4891 u76 76),Z1023,Z1023⟩,⟨Z1923,Z5615,Z1923,Z1923⟩,⟨Z2826,Z6794,Z2826,Z2826⟩⟩,⟨⟨Z436,Z4221,Z7831,Z436⟩,⟨(R u84 Z1213 84),Z5042,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5790 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z652,Z4465,Z652,Z652⟩,⟨(R u84 Z1425 84),Z5289,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),Z5982,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7084,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7420,(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R (R Z4790 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1755 102),Z5409,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2660 u116 116),Z6726,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u76 76),Z7700,(R u71 Z321 71)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨Z2862,(R Z6819 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z486,Z4262,Z486,Z486⟩,⟨(R u57 Z1250 57),Z5200,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2208,(R Z5813 u107 107),Z2208,Z2208⟩,⟨(R u121 Z3059 121),Z6920,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4616 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5305,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2435,Z6070,Z2435,Z2435⟩,⟨Z3437,Z7144,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,Z7463,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z4832 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1820 36),Z5441,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6749,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4043 u76 76),(R Z7753 u28 28),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4963,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),Z5648,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z6844 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z540 u76 76),Z4296,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1336 u94 94),Z5220,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2253 36),Z5836,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6975,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4666,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1581 93),Z5324,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6266,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,Z7197,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R Z7256 u28 28),(R u1 Z15 1)⟩,⟨Z787,Z4724,Z787,Z787⟩,⟨Z1640,Z5380,Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,Z3837,Z7549,Z268⟩,⟨(R u84 Z1001 84),(R Z4877 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z6773,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4116,Z7800,(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5028 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6874,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4437,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z5866,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7049,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7354 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R Z4771 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5396,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2619 52),Z6690,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,Z7627,(R u7 Z305 7)⟩,⟨Z1046,(R Z4899 u76 76),Z1046,Z1046⟩,⟨(R u102 Z1956 102),(R Z5619 u107 107),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2839,Z6803,Z2839,Z2839⟩⟩,⟨⟨Z453,Z4232,Z7850,Z453⟩,⟨(R u84 Z1220 84),Z5048,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,(R Z5799 u107 107),Z2164,Z2164⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4574,Z657,Z657⟩,⟨Z1433,Z5293,Z1433,Z1433⟩,⟨Z2407,Z6002,Z2407,Z2407⟩,⟨Z3388,Z7107,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7440,(R u65 Z64 65)⟩,⟨(R Z885 u20 20),(R Z4795 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z5413,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2664 u116 116),Z6733,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4014 u76 76) u107 107),(R Z7733 u28 28),(R u71 Z326 71)⟩,⟨Z1088,Z4942,Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2866,Z6828,Z2866,Z2866⟩⟩,⟨⟨(R Z490 u76 76),Z4275,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),Z5204,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,Z5819,Z2214,Z2214⟩,⟨Z3107,Z6931,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5309,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2448 u107 107),Z6114,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3445,Z7154,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3795,Z7469,(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R Z4836 u76 76),Z908,Z908⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5470,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2738,Z6753,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z4056,(R Z7759 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5652,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2908,Z6849,Z2908,Z2908⟩⟩,⟨⟨(R Z545 u107 107),Z4305,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨(R u36 Z2257 36),Z5844,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3255,Z6985,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z748 71),Z4676,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R Z5343 u107 107),Z1585,Z1585⟩,⟨Z2485,Z6338,Z2485,Z2485⟩,⟨Z3505,Z7204,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,Z7267,(R u65 Z20 65)⟩,⟨Z799,(R Z4735 u76 76),Z799,Z799⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5384 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6538 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z285,Z3858,(R Z7588 u28 28),Z285⟩,⟨(R u84 Z1008 84),(R Z4883 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z5506,Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z6783 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4192,Z7812,(R u65 Z418 65)⟩,⟨Z1184,Z5032,Z1184,Z1184⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z629,Z4447,Z629,Z629⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨(R Z2321 u61 61),Z5870,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7378,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4777 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5400,Z1712,Z1712⟩,⟨Z2632,Z6715,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),(R Z3895 u76 76),(R Z7647 u28 28),(R u7 Z310 7)⟩,⟨(R u93 Z1058 93),Z4924,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1963 102),(R Z5623 u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2853,(R Z6808 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z461,Z4243,Z461,Z461⟩,⟨Z1224,Z5053,Z1224,Z1224⟩,⟨(R Z2183 u110 110),(R Z5803 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3031 57),Z6903,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4598 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1484 93),Z5297,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2423,Z6026,Z2423,Z2423⟩,⟨Z3417,(R Z7128 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R Z7448 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z4803 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1791,Z5417,Z1791,Z1791⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6740,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4024 u76 76),(R Z7742 u28 28),(R u71 Z330 71)⟩,⟨Z1108,Z4946,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2873,Z6834,Z2873,Z2873⟩⟩,⟨⟨Z497,Z4283,Z497,Z497⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨(R Z3121 u116 116),Z6941,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4642,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,Z5314,Z1560,Z1560⟩,⟨(R Z2452 u107 107),Z6142,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3458,Z7164,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3806,(R Z7491 u28 28),(R u84 Z179 84)⟩,⟨Z935,(R Z4862 u76 76),Z935,Z935⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5475 u107 107),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6758,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4070,(R Z7765 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z4988,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R Z5757 u107 107),Z2038,Z2038⟩,⟨(R (R Z2926 u116 116) u128 128),Z6857,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z551,Z4310,Z551,Z551⟩,⟨(R Z1362 u28 28),Z5243,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2261,Z5850,Z2261,Z2261⟩,⟨(R (R Z3259 u125 125) u128 128),Z7004,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4695,Z758,Z758⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6374,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3521,Z7222,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7275,(R u65 Z24 65)⟩,⟨(R Z806 u76 76),(R Z4743 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5388 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2576 52),Z6602,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u102 Z289 102),Z3862,(R Z7592 u28 28),(R u102 Z289 102)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4887 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1902 102),Z5611,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6787,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4204,Z7823,(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z5036,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 Z637 93),Z4458,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1393,(R Z5284 u107 107),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),Z5958,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,Z7077,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R Z7413 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4782 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z5404,Z1732,Z1732⟩,⟨Z2656,Z6719,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),(R Z7689 u28 28),(R u7 Z317 7)⟩,⟨Z1072,Z4931,Z1072,Z1072⟩,⟨(R (R u102 Z1972 102) u110 110),Z5628,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2857,Z6814,Z2857,Z2857⟩⟩,⟨⟨Z476,Z4248,Z476,Z476⟩,⟨Z1228,Z5193,Z1228,Z1228⟩,⟨Z2194,(R Z5808 u107 107),Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z689,(R Z4604 u107 107),Z689,Z689⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5301,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2427,Z6050,Z2427,Z2427⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7454,Z88⟩,⟨Z897,(R Z4828 u76 76),Z897,Z897⟩,⟨(R (R Z1815 u100 100) u107 107),Z5436,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u52 Z2677 52),Z6744,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z334,(R Z4031 u76 76),(R Z7747 u28 28),Z334⟩,⟨Z1121,Z4950,Z1121,Z1121⟩,⟨(R u71 Z2010 71),Z5644,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2877,(R Z6840 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z509,Z4291,Z509,Z509⟩,⟨(R (R Z1312 u28 28) u58 58),Z5215,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,Z5830,Z2249,Z2249⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),Z4650,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u29 29),Z5320,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,⟨Z3472,Z7191,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,Z7513,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z4866 u76 76),Z943,Z943⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5482,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2757,Z6763,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4094,Z7778,(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5016,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,Z5762,Z2064,Z2064⟩,⟨(R u57 Z2939 57),Z6863,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z559,Z4342,Z559,Z559⟩,⟨(R Z1366 u28 28),(R Z5268 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5856,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨Z770,Z4703,Z770,Z770⟩,⟨(R u93 Z1595 93),Z5351,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6410 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3546,Z7243,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35701 ok35701)
