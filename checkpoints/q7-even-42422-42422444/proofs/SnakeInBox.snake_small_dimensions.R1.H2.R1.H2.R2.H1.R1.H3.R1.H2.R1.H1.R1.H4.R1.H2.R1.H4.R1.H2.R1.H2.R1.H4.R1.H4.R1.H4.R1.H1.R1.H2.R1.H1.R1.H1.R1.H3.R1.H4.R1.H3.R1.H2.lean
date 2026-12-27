import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s24441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8053899271) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 981884782378696758) (lf 53330676293661) (lf 53330676293661)) (lf 6912925767) (lf 3187075)) (node (node (lf 1155085) (lf 981868289167409176) (lf 1155085) (lf 1155085)) (node (lf 1368201) (lf 963886876543598676) (lf 1368201) (lf 1368201)) (lf 62128917192783) (lf 3522875)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 6051198665889813790732) (lf 864788446912544912) (lf 864788446912544912)) (lf 123709622493337) (lf 3375481)) (node (node (lf 88520954912905) (lf 7084387492795500675124) (lf 88520954912905) (lf 88520954912905)) (node (lf 104466155389082) (lf 8781587010278994346006) (lf 104466155389082) (lf 104466155389082)) (lf 1613989) (lf 954862086109429812))) (node (node (node (lf 1335431) (lf 6715389545532692463640) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 963872582892437562) (lf 123708011454609) (lf 123708011454609)) (lf 12175202411205714526218) (lf 3293455)) (node (node (lf 385035) (lf 774704905331245084) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 117655261200470) (lf 26941055131685) (lf 26941055131685)) (lf 6107619411) (lf 3195211)) (node (node (lf 99516339658901) (lf 7527109346167288709164) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074917) (lf 7305631306099873546252) (lf 4094074917) (lf 4094074917)) (lf 999919527894007962) (lf 3359103)) (node (node (lf 6862900449933387776138) (lf 918833286875807796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 7453340380972290916390) (lf 4228341815) (lf 4228341815)) (lf 7584211023) (lf 981884783385329718))) (node (node (node (lf 10000343173) (lf 810731502655930392) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 954868680964603968) (lf 11476983971) (lf 11476983971)) (lf 12249124496039062568972) (lf 3522845)) (node (node (lf 1695903) (lf 7084387479601361141788) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 5682227753418909384712) (lf 3288719403) (lf 3288719403)) (lf 117112149942421) (lf 3424599)) (node (node (lf 47830836387863) (lf 8043699245025388494892) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7674593213570546450452) (lf 105015642742935) (lf 105015642742935)) (lf 6510338135) (lf 1008889888475185176)) (node (node (lf 88521223397525) (lf 981883682330198068) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592289) (lf 972891882009526342) (lf 4362592289) (lf 4362592289)) (lf 974931) (lf 981890280943468608))) (node (node (node (lf 1368199) (lf 8265006119719660945432) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 8265105227498765598796) (lf 11611185285) (lf 11611185285)) (lf 6375989319) (lf 3211569)) (node (node (lf 10805715081) (lf 954848890426392604) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 7674566185375712411656) (lf 16040452267) (lf 16040452267)) (lf 119311441649815) (lf 3228003)) (node (node (lf 7896026202252887867526) (lf 981879284820557868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120705077) (lf 8781370837496880168982) (lf 8120705077) (lf 8120705077)) (lf 53332689952801) (lf 954857688062918700)) (node (node (lf 6375596055) (lf 864791190858891318) (lf 6375596055) (lf 6375596055)) (lf 13624713411) (lf 8121147447) (lf 116556286296075)))) (node (node (node (node (lf 155659) (lf 9060679792) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 100063612108854) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 113263053914246) (lf 3482023)) (node (node (lf 95118293049477) (lf 83570937610264) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 1008922871609426004) (lf 1450121) (lf 1450121)) (lf 7584096337) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 8264952087519248678956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7010429357724455305228) (lf 12282405043) (lf 12282405043)) (lf 119311374647448) (lf 3473785)) (node (node (lf 972865490711134356) (lf 837768494790950964) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 972881983451938842) (lf 4094124077) (lf 4094124077)) (lf 13208400242012121219110) (lf 981883680853491723))) (node (node (node (lf 1335443) (lf 7895981166252251250712) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 1008908579166224442) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698520779) (lf 3211543)) (node (node (lf 647215) (lf 7084360458003596869660) (lf 647215) (lf 647215)) (node (lf 59926403915789) (lf 1008926170815397978) (lf 59926403915789) (lf 59926403915789)) (lf 14295916691) (lf 3457357)) (node (node (lf 117110136316053) (lf 837764095536480300) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 972886380558991372) (lf 99517816152213) (lf 99517816152213)) (lf 1794205) (lf 3506559)) (node (node (lf 8043618172539877081226) (lf 8043735278220454035508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 8781587019075087368230) (lf 106115691405471) (lf 106115691405471)) (lf 16040706222) (lf 100063074762763))) (node (node (node (lf 11074117765) (lf 7084369463003828371480) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 963875880219361344) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 3162407)) (node (node (lf 1140957193) (lf 837755300651417628) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 5682263782215928414216) (lf 3154468903) (lf 3154468903)) (lf 14295802005) (lf 3440987)) (node (node (lf 84023517546404981246148614) (lf 7896161321232462676012) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 7305793440084505690132) (lf 855784546461073558) (lf 855784546461073558)) (lf 105784551419033653416149022) (lf 83570936971275)) (node (node (lf 10805813389) (lf 1008905280631341108) (lf 10805813389) (lf 10805813389)) (node (lf 11806208975238779502624) (lf 999917878491463760) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 13651122103079349665842) (lf 105562176798784))) (node (node (node (lf 9731907717) (lf 8265060162915189489688) (lf 9731907717) (lf 9731907717)) (node (lf 10847144907794593103878) (lf 8265123241897275113548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14027448519) (lf 3375413)) (node (node (lf 14027071633) (lf 963856090218020892) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 972881982243979272) (lf 1450033) (lf 1450033)) (lf 122609976533143) (lf 3285391)) (node (node (lf 1677910037) (lf 94565517017132) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058732671000) (lf 972868789043773462) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 193520556703776) (lf 1008900883591462956)) (node (node (lf 12819112095) (lf 918834387595395126) (lf 12819112095) (lf 12819112095)) (lf 14161633475) (lf 7986798679) (lf 117656804786262)))) (node (node (node (node (lf 548883) (lf 6715317487938654404632) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 7896125300132025040954) (lf 123708011454623) (lf 123708011454623)) (lf 5436399685) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 6862963500321660567580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994466657705893576714) (lf 116556286443604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 123159329751244) (lf 3227975)) (node (node (lf 46731190542357) (lf 6863008545114027376684) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550856883) (lf 7674512144379207122956) (lf 12550856883) (lf 12550856883)) (lf 52232909840411) (lf 3219847)) (node (node (lf 1269787) (lf 8043645206227906461748) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 972891879459389472) (lf 4362575901) (lf 4362575901)) (lf 1949866) (lf 98963563118603))) (node (node (node (lf 1089541) (lf 774702706844860440) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 7896125303430559924288) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 3326231)) (node (node (lf 1302673) (lf 8264952078723155656732) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 123152819339360) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14698569875) (lf 3375445)) (node (node (lf 6641530511650192507012) (lf 7822284272944942678060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148048020) (lf 5903633724897170210836) (lf 12148048020) (lf 12148048020)) (lf 1745101) (lf 774702707851493400)) (node (node (lf 15944730714125) (lf 954862085102796852) (lf 15944730714125) (lf 15944730714125)) (node (lf 7084410014100092207262) (lf 999917876343980080) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1657386792662171728) (lf 954865384644313146))) (node (node (node (lf 13221798021) (lf 819738702581776408) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 1008911877164236864) (lf 12148056227) (lf 12148056227)) (lf 1695823) (lf 3309863)) (node (node (lf 3288473609) (lf 864776898415689756) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 7674512142180183867400) (lf 7449468967) (lf 7449468967)) (lf 52232641372183) (lf 3277151)) (node (node (lf 118207768879251) (lf 954857687056285740) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 8191246162823429537812) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 122610245099679) (lf 864776899422322716)) (node (node (lf 2214846491) (lf 7822257256844736544822) (lf 2214846491) (lf 2214846491)) (lf 12953567392) (lf 16510501042) (lf 105561169854475))) (node (node (node (lf 106507) (lf 954846690732048408) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 1008918474770874444) (lf 12282290339) (lf 12282290339)) (lf 14966972619) (lf 3178809)) (node (node (lf 1543675923) (lf 1008892085283848220) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 972886380290555912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8191327264458147414166) (lf 3457393)) (node (node (lf 2214797333) (lf 7527091336166825705524) (lf 2214797333) (lf 2214797333)) (node (lf 11584834534455804051482) (lf 7231979443291280621590) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025113761) (lf 819754091852234759)) (node (node (lf 14966579355) (lf 954863184077553718) (lf 14966579355) (lf 14966579355)) (lf 5704884293) (lf 892989) (lf 119855828107354)))) (node (node (node (node (lf 1204357) (lf 702645111598841880) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 8265096210403906191418) (lf 123708011454621) (lf 123708011454621)) (lf 180325276237892) (lf 3162383)) (node (node (lf 253969) (lf 7895981168451274506268) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 981902374564741206) (lf 12550774955) (lf 12550774955)) (lf 123159329734800) (lf 3408201)) (node (node (lf 99516071190675) (lf 8264961094718503436332) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 7305586270103599759372) (lf 12550824083) (lf 12550824083)) (lf 1558295504352788506) (lf 3441021)) (node (node (lf 102814874558611) (lf 864790092555223092) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 972886382169604132) (lf 1564735) (lf 1564735)) (lf 7584194605) (lf 864791193073483830))) (node (node (node (lf 4630585349) (lf 7527082313574408159256) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 918839885153534016) (lf 6644097059) (lf 6644097059)) (lf 44535388872717) (lf 3326235)) (node (node (lf 1302663) (lf 6863008536317934354460) (lf 1302663) (lf 1302663)) (node (lf 96768634470540) (lf 666609718516678668) (lf 96768634470540) (lf 96768634470540)) (lf 1531287650685304852) (lf 3490133)) (node (node (lf 7822230220957683957892) (lf 864785693971841068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691307031) (lf 7305604288900155785236) (lf 3691307031) (lf 3691307031)) (lf 1826911) (lf 864774700399067160)) (node (node (lf 10478020867438799962132) (lf 963869283820683316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 864796144030826654) (lf 972891881472655422) (lf 864796144030826654) (lf 864796144030826654)) (lf 1657386792527724592) (lf 102262634921995))) (node (node (node (lf 319495) (lf 7527136356769936703512) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 7896161338824648720460) (lf 12148056197) (lf 12148056197)) (lf 7449747535) (lf 3309867)) (node (node (lf 5436219409) (lf 918820093944234012) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 7305586267904576503816) (lf 12819243183) (lf 12819243183)) (lf 119311441748119) (lf 3408225)) (node (node (lf 118209782145171) (lf 963864885774172204) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362526745) (lf 7305604289999667413014) (lf 4362526745) (lf 4362526745)) (lf 1008928926708908190) (lf 85770967646236)) (node (node (lf 2080595991) (lf 7822284278442500816950) (lf 2080595991) (lf 2080595991)) (lf 4765294659) (lf 2023543) (lf 1008922873824018516))) (node (node (node (lf 1155211) (lf 8265105198911463276568) (lf 1155211) (lf 1155211)) (node (lf 11208532105) (lf 8043744303011894837332) (lf 11208532105) (lf 11208532105)) (lf 16040845519) (lf 3359035)) (node (node (lf 10403094675) (lf 85769960947740) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 999917873659625480) (lf 12953460909) (lf 12953460909)) (lf 9076798001593970114710) (lf 3391859)) (node (node (lf 119307280507029) (lf 8264961099116549947444) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276699) (lf 7674737329858134196246) (lf 105015911276699) (lf 105015911276699)) (lf 1013431976446263456) (lf 864790093561856052)) (node (node (lf 1318945) (lf 963870383869182006) (lf 1318945) (lf 1318945)) (lf 14295867589) (lf 210014640652350) (lf 123154362925152))))) (node (node (node (node (node (lf 155653) (lf 9060679782) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1008906379606097974) (lf 53330676293657) (lf 53330676293657)) (lf 98531217821735768159698950) (lf 3252619)) (node (node (lf 42334217805837) (lf 981868289704280088) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 8265123246295321624660) (lf 11879620745) (lf 11879620745)) (lf 6510223437) (lf 3162431)) (node (node (lf 14161207443) (lf 7822230229749414133804) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 6124985642184786214924) (lf 3691421747) (lf 3691421747)) (lf 123159866687700) (lf 3408249)) (node (node (lf 119307817394325) (lf 8264979113515059462196) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816283967642) (lf 999917874599149590) (lf 102816283967642) (lf 102816283967642)) (lf 1605796) (lf 954862082686615563))) (node (node (node (lf 1597575) (lf 7084324427007554584600) (lf 1597575) (lf 1597575)) (node (lf 7084274890716363292816) (lf 8265123232001670463546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12175256455500754599946) (lf 3326223)) (node (node (lf 647179) (lf 774704905868115996) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 117655798071382) (lf 24741897609229) (lf 24741897609229)) (lf 14430150867) (lf 3244363)) (node (node (lf 117108525703317) (lf 7822257251347178405932) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074901) (lf 7674584201973245181964) (lf 4094074901) (lf 4094074901)) (lf 1843419) (lf 3383707)) (node (node (lf 8043492070650799079562) (lf 918833287546896436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 972881984257245222) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7449927759) (lf 1008906381149601846))) (node (node (node (lf 11074084997) (lf 810731503327019032) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 954868681635692608) (lf 12013854883) (lf 12013854883)) (lf 12249124497688531337228) (lf 3178785)) (node (node (lf 1695919) (lf 7822257242551085383708) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 5903588682303826657288) (lf 3288719399) (lf 3288719399)) (lf 14564368581) (lf 3490135)) (node (node (lf 47832447000599) (lf 8265060173910305767468) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 8781397857995132813332) (lf 135802505322663) (lf 135802505322663)) (lf 6376087639) (lf 83571944243224)) (node (node (lf 88521223397517) (lf 981883682867068980) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 8191291226307494019142) (lf 35738356162593) (lf 35738356162593)) (lf 974899) (lf 1008911876090232839))) (node (node (node (lf 1630343) (lf 864774698184474648) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 963882477289128012) (lf 12148056197) (lf 12148056197)) (lf 7449731143) (lf 3244337)) (node (node (lf 11879456905) (lf 954848890963263516) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 972865489569316872) (lf 12819226791) (lf 12819226791)) (lf 135804250415255) (lf 3424615)) (node (node (lf 7896026205551489900678) (lf 1008900881376870444) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120606745) (lf 7305649325995941199894) (lf 8120606745) (lf 8120606745)) (lf 193520556818512) (lf 954857684640038923)) (node (node (lf 6375858207) (lf 864791191529979958) (lf 6375858207) (lf 6375858207)) (lf 14161584323) (lf 974951) (lf 116557561659476)))) (node (node (node (node (lf 286731) (lf 8053981195) (lf 286731) (lf 286731)) (node (lf 87046201075363972785569808) (lf 7822284280641524072506) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 117661100425350) (lf 3514795)) (node (node (lf 112711552835717) (lf 83570937692184) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 1008922872280514644) (lf 96768164659336) (lf 96768164659336)) (lf 6510223377) (lf 3547567)) (node (node (lf 1220629) (lf 810742497772208172) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 7231790286609372577804) (lf 12550840499) (lf 12550840499)) (lf 123159866687640) (lf 3506553)) (node (node (lf 972861642219094152) (lf 7527136372163099492404) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 999917874867585050) (lf 4094124061) (lf 4094124061)) (lf 13208400242012120989734) (lf 1008905281637974068))) (node (node (node (lf 1597587) (lf 8264916047727113371672) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 102262635282490) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14698537163) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 7527082315773431414812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90673421238059478307651620) (lf 1008926171352268890) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14698602707) (lf 3490125)) (node (node (lf 99516339626117) (lf 837764096207568940) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148162724) (lf 972891878117212172) (lf 12148162724) (lf 12148162724)) (lf 1843413) (lf 98965106622475)) (node (node (lf 1286173) (lf 8265096207105371308084) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 999917875672891430) (lf 106115691372719) (lf 106115691372719)) (lf 62129856946257) (lf 100064618807350))) (node (node (node (lf 13221601413) (lf 7527091320773662916632) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 963875880890449984) (lf 11611185315) (lf 11611185315)) (lf 114912724033677) (lf 3211559)) (node (node (lf 3288473613) (lf 7896071240443822080028) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 5903624711100845686792) (lf 4228243499) (lf 4228243499)) (lf 972894631594852500) (lf 3490139)) (node (node (lf 84023517546408279848181766) (lf 8265096202707324796972) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161190) (lf 7674728321559367811092) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025195735) (lf 810733703893778460)) (node (node (lf 10537312397) (lf 98963563528244) (lf 10537312397) (lf 10537312397)) (lf 106115691323553) (lf 2023635) (lf 105562176880704))) (node (node (node (lf 10268778629) (lf 918817894384107544) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 981896876469731404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14966989007) (lf 3391797)) (node (node (lf 14027202705) (lf 8265123215508996046876) (lf 14027202705) (lf 14027202705)) (node (lf 62125695688749) (lf 8191210127429340741640) (lf 62125695688749) (lf 62125695688749)) (lf 135804653068439) (lf 3375473)) (node (node (lf 18143619768329) (lf 94566053888044) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 8191102048734865047574) (lf 1531963) (lf 1531963)) (lf 15101321377) (lf 1008900880973791243)) (node (node (lf 14966595743) (lf 7896161326730020814902) (lf 14966595743) (lf 14966595743)) (lf 945866985711370435) (lf 16577650871) (lf 117656804851798)))) (node (node (node (node (lf 548899) (lf 7084252369413516525592) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 8043699252721969889338) (lf 106113677893785) (lf 106113677893785)) (lf 4765294601) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 7084324429206577840156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994520702000933650442) (lf 116556286525524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1008921229322190992) (lf 3260743)) (node (node (lf 46732801155093) (lf 7527091331768779194412) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 972858892767887372) (lf 12282388643) (lf 12282388643)) (lf 1558297154224275530) (lf 3375485)) (node (node (lf 50031738724379) (lf 8265006135112823734324) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 8191291205416773091360) (lf 4094074925) (lf 4094074925)) (lf 1654954) (lf 98965107179572))) (node (node (node (lf 872488965) (lf 6715425574329711493144) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 8265060184905422045248) (lf 2885984291) (lf 2885984291)) (lf 44535388921925) (lf 3195163)) (node (node (lf 1433745) (lf 810733701679185948) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 123153356210272) (lf 97318390292645) (lf 97318390292645)) (lf 8043744303020015894674) (lf 3391829)) (node (node (lf 7822122132367603810436) (lf 8043645201829859950636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 7305586274501646270484) (lf 1499191) (lf 1499191)) (lf 1745053) (lf 810731499300257799)) (node (node (lf 18143888187405) (lf 8043744285419708792884) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327662) (lf 7674737351848366751806) (lf 864796144299327662) (lf 864796144299327662)) (lf 1657386792662171696) (lf 963872583899070522))) (node (node (node (lf 1105927) (lf 819738703118647320) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 1008911877701107776) (lf 12148121765) (lf 12148121765)) (lf 5436465227) (lf 3326247)) (node (node (lf 5435957257) (lf 7896125283639350624284) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 972858892499451912) (lf 7449600047) (lf 7449600047)) (lf 12618104422856248672326) (lf 3318163)) (node (node (lf 100615985504407) (lf 8043744281021662281772) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362526773) (lf 972891878654083092) (lf 4362526773) (lf 4362526773)) (lf 1008928926708973774) (lf 954848891969896476)) (node (node (lf 2214846487) (lf 8264979114614571089974) (lf 2214846487) (lf 2214846487)) (lf 106115624206496) (lf 991349) (lf 112157031759883))) (node (node (node (lf 221195) (lf 954846691403137048) (lf 221195) (lf 221195)) (node (lf 12282355879) (lf 112157703061580) (lf 12282355879) (lf 12282355879)) (lf 16040714443) (lf 3211577)) (node (node (lf 1812127763) (lf 1008892085954936860) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 8191246156226359771144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 9076798002144061571222) (lf 3482023)) (node (node (lf 1677893641) (lf 7822239241346715402292) (lf 1677893641) (lf 1677893641)) (node (lf 11584834534455803985946) (lf 7305766419586253045782) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101272225) (lf 819754097288069172)) (node (node (lf 12819095703) (lf 954863184614424630) (lf 12819095703) (lf 12819095703)) (lf 5704818693) (lf 208914994790460) (lf 119854821228555)))) (node (node (node (node (lf 1335429) (lf 702645112269930520) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 954865383100809274) (lf 106113677861009) (lf 106113677861009)) (lf 180325276221448) (lf 3211535)) (node (node (lf 385041) (lf 8043555121041219354652) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 1008923971121053782) (lf 12550758563) (lf 12550758563)) (lf 1728595) (lf 3424585)) (node (node (lf 117108257235091) (lf 819749697698054188) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 972859992279531532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14967070923) (lf 3473789)) (node (node (lf 120407060603027) (lf 7822338320538517733428) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 972891879727824932) (lf 35738356244535) (lf 35738356244535)) (lf 7315497005) (lf 864791188308672523))) (node (node (node (lf 2483134469) (lf 7822230218754297856024) (lf 2483134469) (lf 2483134469)) (node (lf 6644129827) (lf 7896161332227578953792) (lf 6644129827) (lf 6644129827)) (lf 12249124497688531386436) (lf 3375389)) (node (node (lf 1433735) (lf 8043600157037493141532) (lf 1433735) (lf 1433735)) (node (lf 95119165653132) (lf 936825696159399948) (lf 95119165653132) (lf 95119165653132)) (lf 12544308434414017740820) (lf 3539285)) (node (node (lf 7822230220957885309060) (lf 864785694508711980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 972862191839690772) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034775) (lf 954846692946640920)) (node (node (lf 10478020867438799962124) (lf 963869284357554228) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 860289795624386718) (lf 8191291221909447508030) (lf 860289795624386718) (lf 860289795624386718)) (lf 974965) (lf 918839886160166976))) (node (node (node (lf 581639) (lf 7822284261949826400280) (lf 581639) (lf 581639)) (node (lf 1482917) (lf 8265096220299510841420) (lf 1482917) (lf 1482917)) (lf 5302214727) (lf 3391789)) (node (node (lf 9731940489) (lf 8043735265026314502172) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 7674521149379438624776) (lf 16040468655) (lf 16040468655)) (lf 122610110881991) (lf 3440993)) (node (node (lf 118209782210711) (lf 963864886311043116) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120705079) (lf 7305631311597431685142) (lf 8120705079) (lf 8120705079)) (lf 1008928926440472734) (lf 85769960259595)) (node (node (lf 4228112411) (lf 7896071254737473241142) (lf 4228112411) (lf 4228112411)) (lf 5033730115) (lf 991351) (lf 116555078336523))) (node (node (node (lf 1269899) (lf 963853891194765336) (lf 1269899) (lf 1269899)) (node (lf 1368229) (lf 8265105231896812109908) (lf 1368229) (lf 1368229)) (lf 1712209) (lf 3391803)) (node (node (lf 12013707411) (lf 6715425585324827770924) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 5534689831825006821388) (lf 11879686289) (lf 11879686289)) (lf 123709622509781) (lf 3424627)) (node (node (lf 88520954929289) (lf 819754095073476660) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 972886381230080022) (lf 105015911211163) (lf 105015911211163)) (lf 6913024067) (lf 864790088797028363)) (node (node (lf 18143888220177) (lf 8265123229802647207990) (lf 18143888220177) (lf 18143888220177)) (lf 13758931077) (lf 210014640521278) (lf 123153356161031))))) (node (node (node (node (node (lf 286725) (lf 8053899275) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 1008906380142968886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 118211393151171) (lf 3293443)) (node (node (lf 80999653353768227677749252) (lf 1008889886931681304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 981901273845153876) (lf 1450149) (lf 1450149)) (lf 7583965261) (lf 3309887)) (node (node (lf 12013756563) (lf 7896017206044386557996) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 6272559594774731063308) (lf 3959857203) (lf 3959857203)) (lf 1008925627905638552) (lf 3424633)) (node (node (lf 119307817394313) (lf 837768493582991412) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362575931) (lf 7305631313796454940698) (lf 4362575931) (lf 4362575931)) (lf 56631493189671) (lf 963869285364187188))) (node (node (node (lf 1204363) (lf 7527046284777389129752) (lf 1204363) (lf 1204363)) (node (lf 8264866511433774596240) (lf 981886980865081402) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13893214411) (lf 3178773)) (node (node (lf 385055) (lf 6715425576528734748700) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 117655798153302) (lf 26941055082509) (lf 26941055082509)) (lf 14698586323) (lf 3342667)) (node (node (lf 99516071190661) (lf 7896044227642150830124) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 972868788372684812) (lf 3557072917) (lf 3557072917)) (lf 1794261) (lf 3408255)) (node (node (lf 8043618172539944263818) (lf 918833288083767348) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 7674737338654227218470) (lf 106115691405495) (lf 106115691405495)) (lf 7449927727) (lf 100064618659894))) (node (node (node (lf 13221568645) (lf 810731503863889944) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 954868682172563520) (lf 12013887651) (lf 12013887651)) (lf 114912724082885) (lf 3244321)) (node (node (lf 7600842271574581133446) (lf 837755299443458076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 972854494452875272) (lf 4228259887) (lf 4228259887)) (lf 14564368533) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 918828888829296684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 972874286467776532) (lf 135802505322647) (lf 135802505322647)) (lf 6376054863) (lf 83571944325144)) (node (node (lf 88521223348365) (lf 1008905279423381556) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575921) (lf 8781587036667273412678) (lf 4362575921) (lf 4362575921)) (lf 811091) (lf 1008911878707740736))) (node (node (node (lf 1122313) (lf 864774698855563288) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 963882477960216652) (lf 1368103) (lf 1368103)) (lf 7449862223) (lf 3260721)) (node (node (lf 14026940553) (lf 8265105201110486532124) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 972867688592605192) (lf 16040452263) (lf 16040452263)) (lf 122609976631495) (lf 3457383)) (node (node (lf 7896026205551422750854) (lf 1008900882047959084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120705049) (lf 7305658333195195957270) (lf 8120705049) (lf 8120705049)) (lf 193520556818464) (lf 963864887317676076)) (node (node (lf 10805829787) (lf 864791192066850870) (lf 10805829787) (lf 10805829787)) (lf 13624729795) (lf 974935) (lf 981902375571374166)))) (node (node (node (node (lf 548875) (lf 6346382606463792283672) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 864793391090106426) (lf 106113677910173) (lf 106113677910173)) (lf 117661570228358) (lf 3178761)) (node (node (lf 112711552966797) (lf 6641602571436743295004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 1008922872817385556) (lf 1400875) (lf 1400875)) (lf 7583965201) (lf 3162439)) (node (node (lf 46732801122323) (lf 810742498443296812) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 7305577262904345001996) (lf 12148170915) (lf 12148170915)) (lf 123159866671256) (lf 3539321)) (node (node (lf 972865490711134344) (lf 7822284277342989189172) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575925) (lf 7674701306558673305632) (lf 4362575925) (lf 4362575925)) (lf 16040681643) (lf 98965107032116))) (node (node (node (lf 1597603) (lf 774702705636900888) (lf 1597603) (lf 1597603)) (node (lf 8265006124671490523280) (lf 102262635364410) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14698504387) (lf 3277079)) (node (node (lf 1187979) (lf 7822230220953321111580) (lf 1187979) (lf 1187979)) (node (lf 90673421238059478307651596) (lf 119854821326938) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14430134467) (lf 3178833)) (node (node (lf 117110136348821) (lf 837764096744439852) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148162708) (lf 8191291194421656813580) (lf 12148162708) (lf 12148162708)) (lf 1843405) (lf 123154362793995)) (node (node (lf 18143888236565) (lf 954862083894837300) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 999917875941326890) (lf 106115691372703) (lf 106115691372703)) (lf 62129856716849) (lf 100063611633675))) (node (node (node (lf 11074183301) (lf 7896026202248525037592) (lf 11074183301) (lf 11074183301)) (node (lf 1351843) (lf 963875881427320896) (lf 1351843) (lf 1351843)) (lf 13758931085) (lf 3227943)) (node (node (lf 5435957261) (lf 8265006121918684200988) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 7231790284410349322248) (lf 7449468971) (lf 7449468971)) (lf 1761367) (lf 3539291)) (node (node (lf 84023517546408279781031942) (lf 954857685848326188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 7674737328758622568468) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025162959) (lf 810733698323546123)) (node (node (lf 720662262378037388) (lf 98964100399156) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115624206496) (lf 2023603) (lf 105561169854471))) (node (node (node (lf 10268844169) (lf 918817894920978456) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 981896877006602316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16040730831) (lf 3424565)) (node (node (lf 7674638256168252833928) (lf 981870487519576092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 972885280778911752) (lf 62126769446957) (lf 62126769446957)) (lf 135804116066455) (lf 3408241)) (node (node (lf 2214797335) (lf 94566053969964) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 7305676347593705472022) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179345) (lf 94567060668460)) (node (node (lf 10671579287) (lf 8043735279319965663286) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 16577642678) (lf 117655797940235)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895909108658213191704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 918836586081779770) (lf 123705863938201) (lf 123705863938201)) (lf 5436399625) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 7527046286976412385308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468587) (lf 981902373356781654) (lf 11745468587) (lf 11745468587)) (lf 114912791199888) (lf 3293511)) (node (node (lf 46732801187861) (lf 7822239236948668891180) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 8191020978444014092300) (lf 12282388627) (lf 12282388627)) (lf 1558297154224275482) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 864790091347263540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 999917875270238240) (lf 4094074909) (lf 4094074909)) (lf 15973564586) (lf 98964099989515))) (node (node (node (lf 1409359877) (lf 6862999526919656341528) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 918839883945574464) (lf 2886000675) (lf 2886000675)) (lf 44535388921869) (lf 3244315)) (node (node (lf 1695889) (lf 810733702350274588) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 123153356292192) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 3424597)) (node (node (lf 7822230220957885309074) (lf 8265006130714777223212) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228309031) (lf 7674521155976508391444) (lf 4228309031) (lf 4228309031)) (lf 1679517) (lf 810731504870522904)) (node (node (lf 33537319477269) (lf 8265105214304626065460) (lf 33537319477269) (lf 33537319477269)) (node (lf 864796144299327646) (lf 972886383914434622) (lf 864796144299327646) (lf 864796144299327646)) (lf 13577312605488510795824) (lf 1008908580172857402))) (node (node (node (lf 73735) (lf 837753101091291160) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 105561170165824) (lf 11611185285) (lf 11611185285)) (lf 5436465223) (lf 3162411)) (node (node (lf 3288604689) (lf 8043699236229295472668) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 5903633718300100444168) (lf 11879702699) (lf 11879702699)) (lf 12618104422856248672278) (lf 3342687)) (node (node (lf 118208171548823) (lf 8265105209906579554348) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421721) (lf 999917874464931860) (lf 3691421721) (lf 3691421721)) (lf 8265145767599913156766) (lf 963856091224653852)) (node (node (lf 4228128799) (lf 837769594302578742) (lf 4228128799) (lf 4228128799)) (lf 12953452704) (lf 958549) (lf 112159246712908))) (node (node (node (lf 352267) (lf 954846691940007960) (lf 352267) (lf 352267)) (node (lf 819750800901554310) (lf 112158239932492) (lf 819750800901554310) (lf 819750800901554310)) (lf 14966972615) (lf 3227961)) (node (node (lf 5570224147) (lf 1008892086491807772) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 972891877848776712) (lf 11879702701) (lf 11879702701)) (lf 9076770979996205891734) (lf 3506545)) (node (node (lf 2214797321) (lf 7896026217641687826484) (lf 2214797321) (lf 2214797321)) (node (lf 11584825526706189451290) (lf 7453340372176197894166) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15101206689) (lf 819754091852234763)) (node (node (lf 14966579351) (lf 8043744286519220420662) (lf 14966579351) (lf 14966579351)) (lf 13758931139) (lf 7449862207) (lf 123154362843232)))) (node (node (node (node (lf 1597573) (lf 702645112806801432) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 954865383637680186) (lf 123705863905425) (lf 123705863905425)) (lf 1663051) (lf 3244303)) (node (node (lf 647185) (lf 8264916049926136627228) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 1008923971792142422) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5839167571) (lf 3457353)) (node (node (lf 99516339626131) (lf 819749698234925100) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 6272586616372495335436) (lf 1482805) (lf 1482805)) (lf 14698504347) (lf 3506557)) (node (node (lf 120409073885339) (lf 8043699249423435006004) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592315) (lf 7231979452087373643814) (lf 4362592315) (lf 4362592315)) (lf 1957999) (lf 954863185621057590))) (node (node (node (lf 4630618117) (lf 8043591147639215128600) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 8043735284817523802176) (lf 11208532131) (lf 11208532131)) (lf 12248998395249496195084) (lf 3391773)) (node (node (lf 1695879) (lf 819740901605031964) (lf 1695879) (lf 1695879)) (node (lf 96768634421388) (lf 118761215402064) (lf 96768634421388) (lf 96768634421388)) (lf 1531287650685190164) (lf 3359063)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 7305631310497920057364) (lf 105015642841255) (lf 105015642841255)) (lf 6510338139) (lf 963853892201398296)) (node (node (lf 10478020865789331144716) (lf 8265123228703135580212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 972886384317087812) (lf 1581121) (lf 1581121)) (lf 958563) (lf 954868683179196480))) (node (node (node (lf 1122439) (lf 7896071238244798824472) (lf 1122439) (lf 1122439)) (node (lf 1351813) (lf 954875278705459276) (lf 1351813) (lf 1351813)) (lf 6375989323) (lf 3457325)) (node (node (lf 10805715085) (lf 8265096193911231774748) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 972859992011096072) (lf 11745452199) (lf 11745452199)) (lf 135804653084887) (lf 3490145)) (node (node (lf 6715326495144419672198) (lf 981879283612598316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120623129) (lf 7674566193072293806102) (lf 8120623129) (lf 8120623129)) (lf 1004422578034032798) (lf 819749699241558060)) (node (node (lf 6375596059) (lf 8043645207327418089526) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 8121147495) (lf 116557293158484))) (node (node (node (lf 1400971) (lf 8265123213309972791320) (lf 1400971) (lf 1400971)) (node (lf 11879637129) (lf 963886875335639124) (lf 11879637129) (lf 11879637129)) (lf 6510223439) (lf 3440955)) (node (node (lf 14161191059) (lf 6862999537914772619308) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 5682263784414951669772) (lf 106114751766673) (lf 106114751766673)) (lf 119311441764505) (lf 3506547)) (node (node (lf 119307817394327) (lf 819754095744565300) (lf 119307817394327) (lf 119307817394327)) (node (lf 104466155454634) (lf 8191246163922941165590) (lf 104466155454634) (lf 104466155454634)) (lf 6913024035) (lf 918833289090400308)) (node (node (lf 35736342732825) (lf 981884781170737206) (lf 35736342732825) (lf 35736342732825)) (lf 14295801989) (lf 210014103650366) (lf 123154362990688))))) (node (node (node (node (node (lf 548869) (lf 8053981191) (lf 548869) (lf 548869)) (node (lf 87046201075363972919820312) (lf 100063612026934) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 963883583311200390) (lf 3318163)) (node (node (lf 81000833945388945089052676) (lf 1008889887468552216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351817) (lf 981901275053113428) (lf 1351817) (lf 1351817)) (lf 62128917192781) (lf 3350935)) (node (node (lf 14161240211) (lf 8043591158634331406380) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 6493920523659648335884) (lf 3959873587) (lf 3959873587)) (lf 1008925627905638552) (lf 3449251)) (node (node (lf 720660063086346376) (lf 837768494254080052) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094124085) (lf 7010510430214329516058) (lf 4094124085) (lf 4094124085)) (lf 61029808136231) (lf 981883683873701940))) (node (node (node (lf 1597579) (lf 7822194189957278826520) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624773784) (lf 981886981401952314) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 13758980291) (lf 3162391)) (node (node (lf 647199) (lf 6862999529118679597084) (lf 647199) (lf 647199)) (node (lf 33538124849165) (lf 1008926170144309338) (lf 33538124849165) (lf 33538124849165)) (lf 14295916739) (lf 3391821)) (node (node (lf 117108257235077) (lf 8264979109117012951084) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 7674737324360576057356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1794253) (lf 3441023)) (node (node (lf 8043618171440365453450) (lf 7896161325630509187124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 8191246172719034187814) (lf 106115691405487) (lf 106115691405487)) (lf 13503521126143398363182) (lf 100064618741814))) (node (node (node (lf 10000375941) (lf 6863008534118911098904) (lf 10000375941) (lf 10000375941)) (node (lf 801734203301724323) (lf 8043744292016778559552) (lf 801734203301724323) (lf 801734203301724323)) (lf 13758980293) (lf 3277089)) (node (node (lf 1187857) (lf 837755300114546716) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 5534689829625983565832) (lf 7449485359) (lf 7449485359)) (lf 119311307415701) (lf 3391835)) (node (node (lf 84023517438318590189256710) (lf 918828890037256236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 972881983049285652) (lf 135801968320663) (lf 135801968320663)) (lf 6376054815) (lf 83571944390680)) (node (node (lf 10805813397) (lf 1008905280094470196) (lf 10805813397) (lf 10805813397)) (node (lf 4362477601) (lf 999917877820375110) (lf 4362477601) (lf 4362477601)) (lf 679987) (lf 1008911876090232843))) (node (node (node (lf 9739988966106397196292) (lf 864774699392434200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 963882478497087564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14027448523) (lf 3309873)) (node (node (lf 11879587985) (lf 963856089681149980) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 7010510420318724866056) (lf 16040583343) (lf 16040583343)) (lf 135804653068487) (lf 3244399)) (node (node (lf 1253401) (lf 1008900882584829996) (lf 1253401) (lf 1253401)) (node (lf 1405158271735988248) (lf 7453232285785140805654) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 1585320401457250336) (lf 981879282806915083)) (node (node (lf 10805829783) (lf 918834387058524214) (lf 10805829783) (lf 10805829783)) (lf 14161600707) (lf 974903) (lf 1008923973335646294)))) (node (node (node (node (lf 286739) (lf 6641530511643681980440) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 7822338323837052616762) (lf 106113677910169) (lf 106113677910169)) (lf 963883583311200390) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 6715389547731715719196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 116555749572692) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 101553901350691461298487312) (lf 3211591)) (node (node (lf 29139004497941) (lf 810742498980167724) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 7453151215494289850380) (lf 12148170899) (lf 12148170899)) (lf 1794139) (lf 3187075)) (node (node (lf 972865490711117960) (lf 7896071253637961613364) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362575917) (lf 8191246169420499304480) (lf 4362575917) (lf 4362575917)) (lf 1949898) (lf 98965107114036))) (node (node (node (lf 7158066364012550996100) (lf 774702706307989528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 7822338327135587500096) (lf 1335331) (lf 1335331)) (lf 8043708269824413548682) (lf 3293463)) (node (node (lf 1187975) (lf 8043591149838238384156) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 119854821408858) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14430134419) (lf 3342673)) (node (node (lf 117110136283269) (lf 7527136367765052981292) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517749035156) (lf 999917873928060940) (lf 99517749035156) (lf 99517749035156)) (lf 1843357) (lf 702645113813434392)) (node (node (lf 18143888236557) (lf 954862084565925940) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 972891880533131312) (lf 105015911309487) (lf 105015911309487)) (lf 62129722499121) (lf 864793392096739386))) (node (node (node (lf 13221666949) (lf 8043600154838469885976) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 981890279936835648) (lf 11611185315) (lf 11611185315)) (lf 936861435992506508) (lf 3260711)) (node (node (lf 2214731785) (lf 864776897878818844) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 7305577260705321746440) (lf 4228243495) (lf 4228243495)) (lf 47834326425623) (lf 3162463)) (node (node (lf 100615582834835) (lf 954857686519414828) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 972886381095862292) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122610245099727) (lf 819740903148535836)) (node (node (lf 1302559) (lf 98964100481076) (lf 1302559) (lf 1302559)) (lf 12953567408) (lf 1728691) (lf 105562176946240))) (node (node (node (lf 684626317392527492) (lf 8043735262827291246616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 1008918474234003532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13893198023) (lf 3522869)) (node (node (lf 1204243) (lf 981870488727535644) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 8191237149027105013768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9076798002144061571270) (lf 3441009)) (node (node (lf 1677910025) (lf 7084369478396991160372) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455804051498) (lf 7305703369191469744150) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025179297) (lf 94566053412875)) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (lf 5704818755) (lf 206716307161204) (lf 119853613269003)))) (node (node (node (node (lf 1106053) (lf 8043483061248158040088) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 918836586618650682) (lf 106113677893777) (lf 106113677893777)) (lf 5436383241) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11611234467) (lf 981902374027870294) (lf 11611234467) (lf 11611234467)) (lf 123159329751184) (lf 3342663)) (node (node (lf 83418980732527781374738436) (lf 8043600165833586163756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 8781316788803793485836) (lf 12550824099) (lf 12550824099)) (lf 1558297154224209946) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 864790092018352180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094009373) (lf 972881984123027492) (lf 4094009373) (lf 4094009373)) (lf 7584194637) (lf 837769595309211702))) (node (node (node (lf 2483101701) (lf 7084360455804573614104) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 918839884616663104) (lf 3422871587) (lf 3422871587)) (lf 59928551710789) (lf 3277083)) (node (node (lf 1695883) (lf 810733702887145500) (lf 1695883) (lf 1695883)) (node (lf 96768634470564) (lf 8053981286) (lf 96768634470564) (lf 96768634470564)) (lf 1531287650685304900) (lf 3473749)) (node (node (lf 7822230218758660702340) (lf 864785693300752428) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309015) (lf 972859992816402452) (lf 4228309015) (lf 4228309015)) (lf 1008926177527169180) (lf 819738704125280280)) (node (node (lf 33537050976269) (lf 963869283149594676) (lf 33537050976269) (lf 33537050976269)) (node (lf 864796144299262110) (lf 8191246185913173721150) (lf 864796144299262110) (lf 864796144299262110)) (lf 1657386792661942320) (lf 102263642062906))) (node (node (node (lf 188423) (lf 837753101628162072) (lf 188423) (lf 188423)) (node (lf 1417381) (lf 105561170247744) (lf 1417381) (lf 1417381)) (lf 6376005711) (lf 3195179)) (node (node (lf 5436088337) (lf 8265060165114212745244) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 7010438362724686807048) (lf 11879702695) (lf 11879702695)) (lf 12618104419007622332438) (lf 3375457)) (node (node (lf 118209782161559) (lf 963864885103083564) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623157) (lf 7010456384819777716246) (lf 8120623157) (lf 8120623157)) (lf 1008928926708973726) (lf 1008892087498440732)) (node (node (lf 6375612447) (lf 7527136373262611120182) (lf 6375612447) (lf 6375612447)) (lf 1597507) (lf 958517) (lf 112158239719435))) (node (node (node (lf 614411) (lf 8043744270026546003992) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 112158240014412) (lf 11879637157) (lf 11879637157)) (lf 16040714439) (lf 3309881)) (node (node (lf 10134659219) (lf 85769960865820) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 8781587002582412951560) (lf 12953460911) (lf 12953460911)) (lf 9076798002144061472918) (lf 3359091)) (node (node (lf 88520954929301) (lf 8043600170231632674868) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 972881983183503382) (lf 105015911276715) (lf 105015911276715)) (lf 123709622460577) (lf 837768495797583924)) (node (node (lf 14966841503) (lf 963870382661222454) (lf 14966841503) (lf 14966841503)) (lf 14295802051) (lf 210014640652382) (lf 123152148201483)))) (node (node (node (node (lf 1204359) (lf 6641602569237720039448) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 963872582355566650) (lf 123708011454617) (lf 123708011454617)) (lf 99739700883462732043010058) (lf 3260687)) (node (node (lf 253963) (lf 774704904660156444) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 1008923972329013334) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3162443)) (node (node (lf 117110136283283) (lf 7084387488397454164012) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187605) (lf 7305604284502109274124) (lf 3557187605) (lf 3557187605)) (lf 122610245001371) (lf 3539325)) (node (node (lf 120409073868947) (lf 8265060178308352278580) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592311) (lf 7305766428382346068006) (lf 4362592311) (lf 4362592311)) (lf 7584211047) (lf 963870384875814966))) (node (node (node (lf 9463472261) (lf 8264952076524132401176) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 8265096213702441074752) (lf 11476967587) (lf 11476967587)) (lf 12249124497688531386380) (lf 3490077)) (node (node (lf 1433759) (lf 819740902141902876) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 5460866824533992112136) (lf 1433647) (lf 1433647)) (lf 119311307530437) (lf 3408215)) (node (node (lf 30238650343447) (lf 7896125292435443646508) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 972865490374623252) (lf 100617327796375) (lf 100617327796375)) (lf 53332690034719) (lf 981868290710913048)) (node (node (lf 10478020867438799912972) (lf 981883681659109428) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592305) (lf 972891881875308612) (lf 4362592305) (lf 4362592305)) (lf 974947) (lf 963875882433953856))) (node (node (node (lf 1237127) (lf 8043645190834743672856) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 954875279242330188) (lf 12148121765) (lf 12148121765)) (lf 7449731147) (lf 3178801)) (node (node (lf 11879456909) (lf 954848889755303964) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 5903651732698609958920) (lf 12819226795) (lf 12819226795)) (lf 122610110881943) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 981879284283686956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362510361) (lf 972865490508840982) (lf 4362510361) (lf 4362510361)) (lf 1843297) (lf 918828887084204043)) (node (node (lf 4228112407) (lf 8265006136212335362102) (lf 4228112407) (lf 4228112407)) (lf 13356277955) (lf 8121147479) (lf 116557293224020))) (node (node (node (lf 1663115) (lf 981868288496320536) (lf 1663115) (lf 1663115)) (node (lf 1450151) (lf 963886876006727764) (lf 1450151) (lf 1450151)) (lf 7583965263) (lf 3506491)) (node (node (lf 10403111059) (lf 7084360466799689891884) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 5903624713299868942348) (lf 12953460881) (lf 12953460881)) (lf 123709622509721) (lf 3252619)) (node (node (lf 119307280507017) (lf 819754096281436212) (lf 119307280507017) (lf 119307280507017)) (node (lf 104466155454618) (lf 972891878788300822) (lf 104466155454618) (lf 104466155454618)) (lf 1594330349826490402) (lf 918833285130780683)) (node (node (lf 53328528777241) (lf 981884781841825846) (lf 53328528777241) (lf 53328528777241)) (lf 954875284410613892) (lf 3162371) (lf 123153356161035))))))
set_option maxRecDepth 524288 in
private def p24441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fe370857e802b181400a45ff8bfe0052356c0cf00aa1ab265dc36d03b60b2c1d14c5180b23142635c0f300ae31aa614c07d18512fc60318bf0885f01fc217409780f2025a049c079012509d60308274853b01f414e4be580fa2f92204c0630811057602f815c82c7017c0b1416580be0592048c0790121023e03c808e812b01e404a416180be05820afc05f02bd2f7603d8bdc834701ec0d141a180f606820d3c07b034d102e031840a881b018c206440787ca101a645c04518012f560308bd498bf00fc06d806e8cab195414846ad997a019a0bbc1e700be05dc62f465d8de61972330c0d11915195e02f81e702f6057230cc6610cad123e0ed8059067632ea055c0ab08ae158430c870f0c861ab410482ed091d33ee00f802b081133e62bb849699ef07ac2b7822499eb15bc113440f80c6103a342c6d30d0933160688cc499e70ce43284b67866a0cdc5b349538a82254a352c6870d4933c603d81f119c524ce483896106c224ca677c1e7018933b623c8cd099d7053c0844ce9808a2fd2669c05919a5339e070806e8157036422b80aa8c3f187c0554ce581d611a40624ce381d6338623580c499bf01546364cdd8ade13d266dc07519213366266855c990b32141044cd787ba108a638cc71015531461648c508e2303ac66a468f8d1e1a8638886a099ab01f416a80c499a70cd41374c73815631cc0a34cd180c20b5c0624ccd83b601cc6664ccf86761942666c0f319970cec64846238c4602aa664c2a105dd32d60b58cb4998f18640554c5398a609a2662c16f0ca11be638b86f90b91330602a8cc09987183c3314cc1806e019a62ec16b019e0b0c328c0550c2e1b4c3288267001e001462e461780aa184c317861698e331c413646598da6196265fc05f03ea137c0af46978d0e1a5a30dc61b015532f664a8204997703cc0a24cb9894214ec28a428f80ea0a3a65bc7250cf71c5c33d4cb580aa033c0e98205028a321663a8644856b01e406f82b5190932ce0fc83d0996317cc38187170e2932be1cc83d08c17182c35c4cad89321592655c7250d8f1c5c36347058e0e1c12310c621015532a636186df0e511ace38b86b2982f048419646558caa305c1774ca78bca15042fd4ca583de0eea651c30707420dc2389c7130be51c863918721187532864b0854312b5327e23680c4993b11e42ac4c9b8e1e195264cc56d09e9325e11a858704dd193637f864c992b1914307c6ff0c1d322e02c8c8a992705ac1024c9180ae02ac639814c8cf31c8c33c4c8f81d215dc1154c8d81820eea645c03500cd2f9e2e485f317ce1bda644c5fb190f17cc5f387208e331c642f94c858092023a641c7110cad31c6638864c990308641ea4c7b80b231ea63fc257056d187630e80aa8d231bfc3484c7d8ca21b4c34a4c7b846a09a2315c3dd09a2100a301c16f18d9060602081808c03015c068816f0156186430e86010c061834315861780ce000c0a24085810a0bbc30b86618e22198263cc07f08ce031263bcc730155199e33380aa98eb1bfc3154c738c5631c637f861c8ccf187c60981448c0f181c33346278e1e189a637c057006e033c0b58c6d80ce312e0558c4b0c1918de374863698b30fb42c1464998b21922635c1d9028901be02e806e98d30f1c1774c678e1e1922319c7110c651a36387868c98cb03546314c578156315c3104c63840a31860558c4b0c85069603d81a498bf03dc0ae462d8c5a1ba43274c5d828a019c62dc62718b31c3c3064c5784ce3156303865098a7194405586070c41314611a8266989f0bbc626c0ab0cbe312e3878618989302c405983ba8de316cc304c6090de1311e2ed85f917c32f842f743b584b60caa0d4c07b03510ece1da80bf0765308e2448c228487090c2e8460b8c161c2a622c06d0319310e0ff85649883055c1a74c3f8bba17ba61ec193037130ee2ed85fa8cd71c5c3354c398bd210042694c3186120cb22b3c5f30ace30c438a4c378bce17ea61ac30b065930ce2b186b318631c5c36c4bc58b3e10045e246fb8df6172235ac7070d6930be35886c58e461b12616c4d318571ac435ec7230d7919b6383866c98530b7c14e4c278bee16c4612c7210e461baa611c5ef1843158c24cc7050e0e1b6a248c491016a126260fc5d5093a12da60ec01900560ffa60dc4e909ca042227bc3e509ed30663248c178e1e197a341c70f0d05305605a80c10449060602e80e1030201ba349c69318271ba43164c1186160caa607c1eb0ab1303605b80bd005d101e031846f080d302e23c80c4981307ac2aa4c0788a6123a602c53d0acd300e07081e702f60892600c0e100ba06140374bff83061432367c70f0d9d08b605780b90451089e11680b1044d2ff616d85a889ef01fc237842e89e313dc2e584f097f72fe42784bf380fe0f845f94bf988d2155e03183df0811154e2ab80c10aa52fde0f5857108d615625fac05d01ca01ba5f9c44508ce10ba5f8c469080d2fbe25684af0b9e2fb6195825184c609440174beb8a262fa62f986c517cf1c8c3894be584820a725f1c5f30cba1bcc38d4be18e022f7e391872097bb041c0d144a9894e12a40174bdb8b320bb42dc4bd9860e0e6c5ebc38506dd2f5612082dd04e92f4e29d84a10a252f462418bca979f165c21d42ab85da166415545ef8ba617ba5e6c485091229c25e5c4010831) (q (ReplayFast.packedGroup 6 0x44c3a948218222043c3c048119042020c4084dfd894637ee2f585d09bf307a46ce4df7872e166c0418df58dc21aa42214df38bd613ba6f8c53d0a2537be38e86e49bdb012c04b4dcf879e0ba42d9407980f201f46e74deb843e0f426f4c4850b61379e24380ca802b19dc00a4de59b3e15926f1c21f07a937865ef85f88b93172435c84b69bbf04a46b44ddd8b3a17e26edc5f30c8206f26ecc49f097130ae61584b89baf19bc35d4dd58dc218242d84dd38de21b82643cc870bf1374637086090b69373e12982ba9b9b165c37e4dcb8a7a14526e4c21307a1371e03f8dc580fa164a6e1c60b0971353e6a787189b831fdc25b40938096024a122c2450ba136fe5e9853b0d8e1b642b24dbd80ea0b04310468f88b60f74201868f084536ee2b7855a9b73117c1ee8587080536de0798c729b6b01dc22e869e9b670b3c0f1861c9b6304941984daf83de0dec0d04dad8bc617e26d5c0e703d203126d4c4770819369e16a82b3047e0a72390c7210e01368e02f8da2886b10d42198b0a9b4b18243844cab995614526d1c06309e1368607480dd16212d0e16182c71685367e36a86fc9b3b01f416f80c49b3703c40798afc839315ac0e4822898e7015c6394d9980a200ba30cc2c105de18641474291858208cc15082909b2f16b41794d9583da03fc0b24d9389b611d42064d7988de35e263bc1d318ee052a6c8c1ef06f60b7c1d84d8f874a0c441be4d8d85b20eea6c5cbdf0bed32ce1cc8cb29b13087c6bf4b69866e2da26c3c49d0971360e24e8d829b0b1b543944d83994e12e435a87269b03084c6bfc2f907a904ee07c81a0826b04ec00c81349af7150424e8c1f1af6158a6bec25f065535ee2f2841109a535e61f284089aef17543704d758dc218242dc4d5980961124402c3e107fd1fde35c86fc887b10f440247ef8a7a15923edc49d0fa71acc25b443d9ae21c0c36387f71ae21c0c3638d590fb610f43f783f10fa51fbe03b8d710e061b1c0398d590fb634f429387ee9aab097c198443d80ee35c438186c700e635643ed8d3d0fde10f46aa4d738b3a17da21ecd710e061a9c03b8071090610f26acc07300ee355c6ac4d718bb617ba6b7c1571adb17ac27c4d6b8bd60d32265c4a3099535a612d83309acf2f8c1574d658a7230ea6b1c3f90b05351e2f5815706991fde6a387f69ac30a641c1421984320f426afc6b30a82357636c85629ab717ac0ab84fd09e5356629287ee9aaf14f428b4d558a4e1f4a6a9c49f1aa31b246a7c6b50971353616f83b69a97121c2cb843e9a9304540de4d4780e601dc291852b0fde34f43ed4d4585321642658ccb10bdd350e14c837c9a830c141ba4ba180ee01c45d04d3f85f20f3a5d0c487087d2dd60fc83d2837708040dd4b6796ea2d9c19c8ba09a7b127c28c4ca585be0dec6524d3b80b21a543488c550c3a002c1344d3980ee117c34f4d378096024269ac1eb01d23382349c05709a218ac349814c9a670b141e183a29a630b141e186210d0a0e8a01fc03f01212dd65b38b749a5f07b407f81a09807148c6014d2d866e0512695c10506160682694c15d02ca137c0c74c5780e6016416781db18ad0f9e1f385d09a4f0cec247862d04cd34965e783fe9a470f2c0f483b69a4311dc2044d1f86120caa68ec475081d346e0fa815c9a330ce40a24d178672314265ec2c9046a01d402c861d0c42193432c8cbc9a2b0cd46284cef80be33ba689c36d03b606521d4c3a90189344616c81f719c5302e0fb8c0a9a1f04cc09d80fb0655343607b81649a17057c015840e9a1300640374d0788f23332605c2e71815341619c8c6b0c5a09b2681c36b0775340619c8c6a88730c141b740878872021a67fc4e9081d33f6234849299cf0f7c672c4db081d335e268814c999b0b9c2d44cc787be103a65ec26705260ccc1b583b0992f11dc2ab4c7198a218b46354c6f86d60ef41d8465580ea0a84119865498bb05cc0334c538086339a5e7c3e30ba11c8e0338c5b18d51c7e64385f681971bf4042c6d50ac500ee065803b054a021238ec6ab0df91c6e021806e8e2f1934628435182d631aa1a4c3490b9a0d42055c0d9015519561608654810b01c4042471580b2314a387c05918e11c1e0e98c6e8dff01dc66b46fb859e333237bc05b192d18ae22e862a8de7018c67246e983a63172033c05500cd0656039819484cf0164133429180ea0a420cbc073032d108603b84208807016c201426b80b209aa137c05904dd09a602c826884db0164136414d80ae05320a3c057028d052602b81488297015c0a5414580ae051220fc077083d021e03880868dcb121c5e743278bae0c9a25ec5d5097912ee2ea84ba8973175425c429380ea0a4a211c077084512de2ea84b685570e3c15546e38e0e1bea36fc7070dc51b0638386c08d371c1c34d46dd8e2e1bda353c7170d4d196e38b865a8c7b1c5c31e457f8dfe15fa33ac6ff0ce91a7e3878cc68bff1c3c2ff468b8e1e1a7a344c68b0d111a0634586808cdf1a2c33746418d16190236ac6df0db91b2e36f86ca8d871b7c36146b98dbe1ae2355c6df0d5518fe36f863e8da71bcc37246a98de61aa234ec6f30d39181639186048d0f1a1c36a46af8d0e1aba33bc6d30ced1b4637486d08c8f1ba432345f38e3e17ca37ec71d0be51bde38a85f28dc31c6c2f945c98dfa1722302c6f70b91) (ReplayFast.packedGroup 6 0x178c2cf85411b153c9629e8c889e4719042f94f21872624da78fc39312693c761c988a29e370e341c9893a9def3bdc5294f198a8614f454f4a019402293a78bc36510813c564ca838f12153c4e484838f132521261b0835706c62122788c4830ac53c3e1888dfc9963174c6584f0d86aa27a20ddc08303753c2e1a9891c92df0d744b74c21984235c2784c49d15313bee77d888d071e22a2449c38d072a0e4c4494f07893e370218fc31f17cd3c162688b149e0715042fb4f018bba25ea6bdc6d50d861ae46bd4dc18baa3702736c5d51cda1bf275fcebf064d3bfe2f5815709e539b635c8e6c9dfb08040fe883e87d30fa42e844418106110277dc397072223fa498c38d072624c277cc311074a0dfa6b3c0831acd3bae02480909daf0d844cd4ec99d9226c47758a449d933b5c7644ee986c23ba277bc35314093bd61a989e89de735b46f981570a193bc61cc83ce9ddf1fdc25e4eed8a823792775c35313e53ba61a988be94030d4c5004ee784022e52430c36310c13b962a185129d4317942a18c888933159424c85ee9cf739ec7508ee38f9e0d5c3cc4ee18ba6175c3c94edf83de0eda76ec6c71ab93b6e1c6838714193b66015801d026d216e1b0836310b53b5e1b0835713b13b561b1836110c9217e1b1885e93bb0d5c4ee4ed385f20af2768c4ad005d3b3e12b85829d9b0d6c4ca4ecb8bce0e7c2fc4ec9931a0d6c4b94ebb9d76264a763c35b12ed3b162cf8c469d870d340f680ff034529061b08a409d8309242c14ebf8b8e12e275ec24918b13aee1ad89789d730e541c688d09d6f22dc1c889989aa7354c7564eb58912367a759c5e30b3e17da758c53d0a8229e2757c377079d3ab624f8df09d5700bc18c8ea9895e1742617cdf1185e12da753c54315353a9636286d69d4719b43644e679cce06326a0c3871a813a861b08e9f86a61eaa73cce790ef13a7635c870b1ae13a6e1fd8e9984c2160a74bc8f9022a2a4a74ac5d30baa26c26d6c59f1b5931de02b8c769d271b743818d709cbf397c4c0838b11513a46748877907221d2a748c395071a1d42747c203101d3a3608a8201167d3a2e1008a569d13265c4be835b139d3a1e0f282289d0b0454741c7df06ae1e7265bc3a1194632dc2fc4e8187320f4a73fc845106e0d6c41948c1870e0e541c688c09cfb17541ca81151bb539ee3bc87931cf30d6c3b94e5f87220e144534d2983ea34a2615c5df1855383e1628e0e9b2f03646cb4db380b236ca634c0d518d11a4e0f086929a4f0b3c6934cc585863312706c5df1cbd30f61c58c3c819b07747064087819a021a0e4c1eb039136ae16c8daa9b7707ac6dd4d2d83be34b25d0c59717411bde22d86fe859b0b3437b462b80b618aa1edc45307b539660f88e589c8b07c47224e3d8a5638f273bc39f186d39d61c38e7497cb0b745f24e7580e601d46a04ce788ea339a739c4870ac539c617483d2855b2f8c1564e6f86220d2a736c1131b0d31761a487aa8c930ce40b780f1006a31740a280a5013209b4324806698bb00d43178c1318aa1844136809b18b939ae2e7834e9cd30c2c1bf4e6782c634340c74e658462099a731c1f70ab1381611a8e04809b013409c4c2b893a30ac72f4e6186ca0d8441a4e5f893a135a5f0c395072e243a569cb3115ba05a456940db84620b3c133403f81b600fa20fc5db17c217da1edc3db0866107a72ec2cf066a1c3a72dc175019e019a72cc4710a3e156272bc4270b1d395611e82749ca70a6415b4e5195a605bc59b4e4f808a01ba70ac5871c29070e0e180909c9b127c25b4e4b893613e23e9c703093e1f4a70cc2311c31367e6cf85689c9315b4723c50f0aa9391628f81a29c87074c06a8c729c830ccc6c84e3f8f0a10043c644b38966174271ec05f00c613c405e80b90a4a156271dc1e1028f13440a34e2d8046005c2958e2c9c73007c00b81390a0204c271bc33b0dd138d62cf839f1b5938ce2e785cd09f138c606882c30d3e31cc306800300cd38be11a871498f70b2463d4e2d8a5a0ffa715c011080536de38182398d6612f211bc239046e1812667c75904021f3a5c2c6a10c952d261678cce96432bfc0e98afa963f2c7c5c281b116412c7e0d981ad163d2b7e31381449597176c2fb4ac98852163a561c1d91b6d2b065608acb157e06bc5644ac195822b0c0d88ade958306cc0d68ac0959f38ac3d14acd80c62b3420a841716912b36031805d159e10445664e2380be01747114e2b89121e9a714c06300be0174579816f16f9389e0c6818b024208b2712c0bd0172018c02f855b1c4a156257cc05d15f1389625584f49c472cc47118171158f05b45634e2380be2cc402e8ad595aa05a45654b3182ea05cc0b78b309c4309bc316814c9043018c030805f16fa0ce45d340858bf60214394473b90421cea70fc74308021cf270ec25f0b052d76030805f06120d3a570c05f00ba2d7456d816d15c12d760ba816f16b9386e24e8c390ac61af436b4d3383aa34ca70cc2c30e2933ce0b78cf29c2f08c470ac2d104d130366068408902720744098361101d384e06080b502fa08aa224c4491c230f842174c6383aa0f046314e0f877e0bca706c511032d382e0ec80f30299382602b81e10c41381e25685d09c0b0b241374e0383be0532700c3fd009a160a6ffc36113711cee397873b022a1cd2410c8210e96))) (q (ReplayFast.packedGroup 6 0x1e8e3808bdf1d651da62e683b48eaf17ac5ae47418a721c82396c25b0515014e02987f482871674623405380a61e8c030805f06920e643fe8ec50ff1014e396805302861d043fe85df00c20174145835706b61e2c3e28fa305f21d5c3fc87690fb30e5c7a8472d8ffa0d5c12d878a80a71ff4029874106ba0d8c3d1878b0cdf0c241da40538ffa018402f80530cde1e2c1ab87a306920e645b287fd188e161c3fa466f8cde1cb40c18d688e5b19bc266805f00ba19860c381290a0506c62f787fc80a719bc3fe805f00ba014c1ab835b0f161f140d8818702161f620d8c0b9015e018c02f801f002e060c1098b33186a0cc43ab81a104a62d6404781b11631014e031805f00ba2b640b38b65099a1ff439680bd0172018402987a306922d6c0c38b3318621e2c1b087c50796156c5b78b7d01a20b0c33085450a8e312a5adc06100be1e8c1a481670cde1ff4031810b03062d6c5b183610f161f660948c2b0fb12d8e031805f00ba2b6406787a316ca133439680bd0172014c3e283a50ab62df40eb854504121914321860f0c9a1a7c6608c5105862d8c5b68da716dd19be05c80af00be017433787411ca22b740ba8b5f038e0892337c7fd0bbe017c02e818b021619bc3ec87b5893a370a337c05f00ba062c085818d0ffa04a4091878b045a1d5c1ca8f450ffa018402f805d06920e941e587b505160c1412483270cde1c346b84b6580be018c0308b6508021fd26e1cdc30bdd3f8614682b69df70ba41e74eb79d723ada6cbc2c71b2d331619c8cc49127224c77d41c981ba0722055c1d70155199e02b86669a6307546984fdf866a036a7eec5871b7231f41364fdb8c9e1844033800504d12b0e0398ac2993f013c1ff40e981d2327a7ecc38b0db93f5e10085648e431c846b84c378a7a30da0acc15909ea3ee42794ea99f623aa2752c5cb0b9a04224b7c9df1d752126752884912dd3f5613882469f2b176c7ca4fd3893e12ea011c01700460ffa7e8c1f7076d2a6678c8a9915553f3e1888c409f9b17ac7034fcb935639344de42638a82032a128c26304a13f261c288fc9f8f170c2fd471d89061c7421d4b8180fe2e027e2c39d06e13f0e7d88dfb895637ea7e0c2d505b616427dfc2d50539021e0f6815e807b00f40434e519ca205cc0b48adc97030f84017492787260e1c4934b61970215845b04439870e10e27c3c0b11f0d3a562eb8e949f2b17947ca4e259c4a368a7dcc475081124962a089249f570c246fd4f83885a163a784cf831e122a1a128c2511f6e3ee27d0cfa11f553ef61ef8fb69f770d3c08185d09f7304741964ea98bd63aa27dbc30d061e00ba7d8c3131f613ed603080bb1f393ece0a881869f333e642c84fb1862a00ba7d7c46b092538c602c8e309f5b080c7584fab941a0e844f24eb1890615a254cc541153121e675888789f5317ac25783150ba13e9e250854318713e960ab83489f4704841984bd78b9e0d2a541c50d1ade140a53dc485179521f61ce8bd690f329ec2a18a8290ef21dc43e854310f1282e02783ff026e0c245e749d994160e844ec4fa1873e0e744ea415b82b635b207dc0fb01fa17426afc4891abd3e662c9847304ae3e627cfc39d1b593e5e2418f969f3b017c05c83b706913e6e2cb8cb09f332ff415b4f8d8a5214d47c64f9787e22efa7c6c2990b22164c239842f07c23b3a1d4c3a707513c7e7c58a429cff3e3451e49a79e3e269a68dc4f51a3613ba4b7ce7f06ca25ba7cac5e315453e4e05980b107713e461ef840a952f127c24e8a969f1f0e647384f8d86c226a27c5c361135d291e24f849d148d3e261af89b09f0b3e143c94f87816a15727c2ce9f0f9d3e0e24f84a115013e061b287789eff0d7c4434f7d86ca20fa7bdcca909a914562e385149ef30d744214f7786ca207a78fc36114753a964248ea49e173c2c49d46e38606179c3714ef59dea28e2620c5eb18813bde29e88829d8f3bdc4e449dd8bc21dca4c8c99106c23b1a4c8c9dd13213bd677a89a4940328044e14de1947e0d844d546eb9bc21baa368c61f0da21522655c5e50942150c65585fa9e273c7c7894a618a8629827bac53d0a822a5a4a9c53d12a521de29e854110ed3dce35e87129ee30f9c2074f6f89e613d423a85589edb121421d4dd185da0e3c6e84f6b86160ed26e9c2ed1ba539be5f48e6e9abf357c60f4f69986639327b3c21303113d962a08eb29ec71b5437a4f6187e237027afc2ed0b6517f636e87250bf93d761f88c1e9eb73cc46d28c3e9eb3044c6ec4f5786a6293276ec53d1dba37c2737c49f0a2937261d28e6f069217ac6e4815e8037006c01683fe9eab17046e04dcb893e372a7a9c3f50b053c6e78d8999071e243a7a8c59919613d3e12685829e9b179c2fc4e7f909239fa7a5cf3b06f93d261ab87369e8f017c02e818a9e8b0d5c3d14f438ba61b72752c84512fe0d644cc45178ac63a9428b49b38a8214f44d9438186fe0e0403e8f3a9e8301ec03e83809e7f12146fa4f3b862e0c6401748499e760ef4424835306be214a79dc8491e76279279ec48917b53cee1aa88669e3f0e3478f4f398f563cde1aa87469e6b0d5c4ff4f33874a39ba798c59f0b61277e77b835706c2277a797c477081d3cb61ab891a9e57150420f4bc5890a2f12772c4a11dc930be24f8c2e9e53121c041843e9e4f0e941e84d8b8e26) (q (ReplayFast.packedGroup 6 0x14c0108541022e018402f8b58822f1504390402180a60d5c2ef85410042308c3d340218a822d72001c0c900061e14030805f0a060d5c3cf83490732008439040c98fd603240b3850b000503d62448ae081e70d543d540c9800602f405c855b00a6018402f80c9021603cc07a87ab06920e646c184c50fbd03d62f2810b00ba208407a87df098e1614042841508222bba07ac5851b0503ce3e2805281931d1c05e80b90ab6014c030805f00ba061c0fc87c50aca1b5c5ef8ca70732161462e4003817a02e42ad805300be0174001818b019239443a340c980be01740c5806300c239443f38af9178e2eac5c18b5516321922019c5971bdd008629287f4800702f405c855b00a6007c00b8003027204dc010854115f2017c5c180611756059c02e818d067207040e28b8b165e032401987228043007c00b8003026e04e43c2805f00ba1fac1b084dd0f7d000e01a85250fea000c3c287eb0fca042c030805f00ba0d841ab83630f7e1e7c39e83491e66048c0c683990f661d540fc8c3b187a18f439240038a4a1fd405e80b90ab600d4057806100be017400f8af900061fc40108747024606343ac81a3045203cc5d58b8b0672064c3d58f330f6d03ce02f8b82804305bc5c1400395f2179405c806300c2017c00f8017178e2eac5c18b19099e2bdc00181ab0262068c0b38b8b18d618bc62a8d0504d6026c0028722800717940308bab00be2e0c0318bc7099e2bdc58c80f515f23b8405d80b9003e005c010800302621d3c0d18167171607640798c6b0c5218bc3198c55032a38141b58bad198a0a747ce82f91761000e2f280611756017c5c18063178e133c57b8af90246045c0b581d306c232d400186ac822f179402980611756017c5c18063178e133c57b8af9172a07040e28b8b165e032408b83630e7d045e2f28dbf0aca116c36b8bdf046e315c2fd40f595f21794030805f0f261e1c2508bab17062bdc3b980f50e96048c59940f58f0e014c05c801f0356068c5c581930eee3be41168ee70ef100d661584cd01ea2e7c60787f90a061e8c07a8b9f181e30ac05e84cd0172156c3e7805300c6017c02e8035171e080c6678ba90e8d00d625a8061181e018c05e8c2b099a02e42ad87a3174e017c5be805d15e603d45cf87f9015e08ac114818302ce06ac5a88f85006a03c408b83490a5218941cc87f10c4e340465547a3973e1e8c61547f9817a133405c855b00a61f3c03180610ffa2f1c5d587df0ff21ca436a8fd70a661d62615cb9f1855303e5cf8c0f185703d43e787930fd617ac74f4c0f8a82014a5cfc0f5181e1de45cf8053185615043df4c2b8bd63b8a607c361173e014c07a8e790bd615043c24b9f81ea018402f8b9f06c20d6c5b14b9f80c2017c3bc835716c21e625adc3631f011e2e20e858e81eb03d45ad878b0bda2d765ae8b9e9753048c0c34b9f80c2017c1a44b6f832632e25b6c35706c61cda5b5c305070e0dc25adc0f50fea2d6c3c5805306c61f9c5b585250a052dae02f805d003e005c0c5818d0426149409c4b6586ae1e825b1c77316c30d245aec3990e412d6e02980f50f0a150405e80b90ab61e2c030805f0e422d661cc858506921dca599c16f0e692c662c3841e95ef161461d83391ef51e2e3c5879295b30cdc5cf47fd80c601845d58bc70ff235ec39447f98bb217dc2c388028feb014c2a0853d0fc91f9e2a0873c8f1703d43c547c58a821faa3c5c0bd0172156c02987eb0f161e8e20088028f1715047148541077a018c030805f10422df45d387ab06920da41cc83a50ce2329c3db862718ce1c946358c510cf635022c2c06100be0cdc19a8b6a81eb02f402f805d0bd603d42c287930f560d543a384fd031a368c2928c0e8b0b03d42f5858500a6017c02e835706c61e943c587368b0b014c02f805d0f1a16143c5c4fd1b4614e40c681f9195a30fa2c2c77306ba1cd207ac05f00ba007c00b80f50b0a1e2c39a81371ca11e2e02f805d0df3007c00b87c48b0b03d42c286f90bd6017c02e878b031a3d223c5c5eb00be017400f80170f463d2237cc3630b0b03d42f587ab0b0a3d1c79b458580be017400f8017027204dc26ec213031903d62f585d900a602f405d80af00c2137407a88030b0a20242d484970b3e12245d445858f261eac1aa87470fbe018c02f801f002e0ce419a858516fa14f43f885290eb204e408a8b328b0b1f7c3c987ab06063b8402f805d003e005c2c285870bf21c9439486b30df21b5424f87f10f16061c29481388f1707e410985690eb210440d8c115097903d62f580f50ee6014c3c6805f00ba007c00b835d0e6a30fc38586d5036204e40c381f9076b1594758853d0efa149c3c341b180a61e3461f870117be0d7439a80bd017602bc02f82130f1e16a424b859f1d8a3acc19b8b6081eb014c2f583bd017a02ec057805f00ba0d5c1b187a50f3a1cdc61f87030e021c2c3598bdf0daa06c40d58213030e1e9c2d48acf092e042c2cf8eb316c22bdc2b484b901ea32d20d8c79d00be017400f801702721d3c0c3811503f212f42b483ed1599014e3fe80530fce06c43c583b50bd63d121dac7fd076a06c43c585cf00c2017c1a78f448f8b06343d1c18b042604e21dac7fd0ff21fd402987e700c6017c27c85390f4630fa0d8c7f90ffa1fd42ee80530fce018c02f8769076a173c27c85390362) (ReplayFast.packedGroup 6 0x104c20a8b0b16222d0e22284908d1b03ac5af8b108d1707e4032818f01da1a2c58684e115b91a2e0fc806501da2c1c1e3805500ee059c063845b07ba104c5858f490c1a18443468c670d16191c20184cd1ee62c245a18d9515fa324c0e88b15041214ec2114b4386660d047828b03168609b27b9c1d5058a1a7a7a4c167018e33047784f458b1a2c1279bc0750596187232ac27b0ca9054e5898cab157e11440ab8153162211545868cc716bf105c585415388a2055c0a98add161a11845af8b148e230b0c1648b070e222c12782c46d199936665e78d98806301846608067160200c411e8039005e2f3c585411799162c2c0c28d93161a038467b811708222c4208bc535022d330e02d845300ee035c7298b13162a0a245838e9d1dce18743268cc29de316045804ee7839e074c0e88afb15fa05fc26f80ff02bd3b7e589817f197d3aa61a08b029d3f399474cc2871601330e6c98b0d050e2c041408cc316062c5c7ef8d071611394e03b841116160a245838e9d1b7e2bfc06b845500b6075c2b086210d3e31543218e991ca602d47274e9d858637ba74cc289160e0a1c1408cc316022c0c58b8fdf199a2c2273cc2c308aa016c06c80b508f211cc58a8b0f00ee36fc57f81d70ac21a7c32184111616393c729c1671c5f0f1c1044e2b99562bea63ecdbf1b412fd60b28afa838311840e08b148a0b163458741499b7e2c42021c59d0a0a31f457d8289160e010c0b38def058e118c2c3833904da193c3298c130d2e38ac0a4404380862fd46618b10808703847278b0b0a0a010c5808def0d2b0f642c3869518aa385a63ecb170a0a03840bd8e4f161636fc588828717ea2c0400c82890502195c5838b0316860ccc1ec8c7d1cc91416266850515f6079c0bd815f00322fd45888cc31c530a245834def85022c0a282c4cd01c213445898b15030a15bc67b85330a09373e070805d19de031457d81eb1e0936fe20a8411157e2c4c6458b0a9987330c66b4d918b1a2c5a178c2a105e1356e6ad8abf077a0f1c5838d9115fa01cc38a823105062c026c8c2d91b062c141bd8ede9b0701d47174d5b80b205d46ad8d83171601d403983bd06662c146c88afc990b073c0eb81d3162a321457d4d8382ea3f6c3238cf3040a2bec0d58b8b066a2c246ad807500e62c1457e80ff1b5d356e34f87150c1a001472d4d5180ea01dc5828b0f08ce36725c5c26d0e1e319c0008b8a99c310541438abe8383116c22a8b0f162201fc0e04cdd888a2c2a662ccc515f5060e0e981d115f62bf429a818299af105455f4cc3858e16b406c8281050e2c0c58085871c2e10443268b0b1626198c64582f3078e2bfa656c1f3195a058c65cc4df162532b66498abf195705fc5894c9383e610545898b11190b137c5dfc46b16bf15b42ad43d98b0e0f64231840295db13a44c5c5f51629260666e84f890b321645768415177d2166208841315e9139e42c84e706c60d7c51c44e793160d944d244e5923e0e241c7898084871394273824295c72b8c0b78b5e98bb033c6494c57948a234408a8998904f209c62b88970226223262bc10f0222240a413c827101a045440f491f871a0e4c1c3891e90b321b441c836110b1313e0b5814a81e303c43334c4d82ae140a598c04f02710df61c181ef06f9237e40c88df022622ca56ac49f1aa2144a0b8cb3102e22b52625c4870ad130ee7b984d296a30be45a84b1f8106110a0d7cb1f035d30b6291855a9857128c27d84f48633046c0a884fd0315067e0158299063235142c9838308e6067c2174c0f87fa3a625ebc2991ca62eb615d80df81be02425d5c3970db92ea62b081d704112e9e2398ccc884b10942c74b9f8a3e30220cec19d1df12e5614c8d8e971f0a241ea4b8b8c1a019a5c1c8f5022a2a325bec8e3022622da5bac213031d205606c881496bb12146ba4b5989b6101a07dc0fb005d2d4612b82bc967b3aa4017403b858a00ea466c8cd19812ce62518b338bd6055c27a4b198a7a2b2a57cc5230a5e068a57bc4a31ab52bce60f849d18590dbe1d0830706dd03a603e82e101d12bbe2e58bd695bb11a42064ad98baa1b72563c1f50ab906be5868b3d035e2ce24ebc16d02ea2b72479c245053923c62388e1091bb091461448cd99860bba465c39916e9217608181649043020c418417182e207e45988ac6902b0b1c6268d968c3308cc15086188cab2c1c580865516091fe60e987f88ffb074c0b687f9990a05123fac07505820a8462747e586722b62043c0ff010d1f1600680130e29080e3e28203040220523e2c85d03fe232a2d3c5990b4d1efe23284590ac51ece62f828a8f471e8c4eb836112e11e8e1ad835713151dde0ab818c8e7f04a4198473d9f6e00bc08c832c8d331274324ce9d097113761cc86ed1b9d133e26e88cd11e623d447884cf0c921c9a267c285099d19263828c3e8c4b0a3421c4585841e0eb61d683cc869709941a544dd91ea23cc2c183ed11e2176c2f787030e121acc304856709ba235a2b3c597090a3cc226ecd6311ba393429388ea899f3bc46d644c784260f3225ac0d908ae313a1c0c051170108de02f838101fe00ba116ca0714aa0d4c4e641c583ca06820e0c0e500ba07dc670419580fa0b74062418381fe3912091c1e119ad045e072856d1f5d0326243856680431acc34c40038006032405e80b90ab6)))) (q (q (ReplayFast.packedGroup 6 0x185c0f781e915fe033c5ac8b0d022e2bf403980bf160601640e7861119822c0430f80bf16060b0c5d44b5996922c240f78afd00e607a457f80cf03ee2c540f98afb1b36185c05f8b03039e11842688e3b1c62304c583861119820a145804b49817e2c0c0e780c101620b3c5a48afb03da07d40f38afd162a2bfc03980cf16b20f045f2864318d12f9605f8b0300b2073c5f24c698412157c24b4be58d3e2efe230811716192d665ac8b49977e02fc581833b059e073c5a48be515fe033c6794b498c5e315405f8b030676073c5a480db01a22c045d4c285160d185e0f481f315fe05ac57d411788ba045a05fc0bf0c2e2bfc02181e717522afa30bc6170ccb0a0455f461782ea02fe05f8c6a854303040588496817f02fc13ec0d501a2051e57f8043157d02fe05f83c7077e2bfc0f48b08817f09f431381cf0542198c332860f0c8e338455f804315fe08240a380bf1619051e2af804315fe030405881471612185c58a8561092e2c4230bc1f503e22bec6cd8d2c817f185c06080bf04ea00b420442a18c2e09ec5808bd5160a0b046644147839e07cc0f781f715f6366c0a38b1484fb185c306865f19c22afc021827d04f22bfc5838b0117aa2c1416082a118d1338613f827b160e2c040688cc08c2f09ec580861718d709fc5834be583ce079457d8c6b15f9185e1408abf006e0ccc0e780d100ce183434186270c2e2334584461783d207cc0f78aff0c2e2bea466c0d1077e0b1446683a3053e0a84582836b17c9302e2068b0c980f05bc55f4c0182da2bfa5dfc17515fe079c5d4c16f15f52d6657d81e70d5f05d457f467788c6119422f8b0d162a2d645874657866e2c2230bc35115f9090e1608243160d0f6e0f9816486cf039c677426b81a605d45d44205882a2c320a5c55716bd01ee0218aff02da017403d8587162e330c587814b01c62c1c16183c71cca185c327414b88e601fc17380c503de2bf46388f4480f708c40218aff01ae05b40e9805d04d6193c6098617029605146ad83c709a2366c1688b07162a01ec58b80e3181503a61ed8b1100b6010c57f81d302da115406b85a116060cdc1e086170cae18bc63a86850cee191479b836906ce082410283210ac21abc039861f058a03a2357c1bd0c762f7c33c8d4107460b4c565465780862bfc0e9805b0296051426880091b362c5430f807b03e20b141698b07162e038c676461780862bfc06b816d03a6304c323814b028a081426880ef1b3606ac58a8e4519862c3a2d0c33704620b3c133864f0c9a304c30e853f801205121edc33700862bfc0b681d305022c0c11882cf04ce349c3278afd1826052c26684d1162a07c45df4185866e2bea074c27d160d03862b8855a81b317d458b404381b22c3402180e9161103666f780d9162e348400e8c011625036606c8b0905122c1c19a818515f603845894185850e2c0406c8b091fbe19343318289160e0efc6cb8b1108d2079c0bd8aed1a1503a614080e91605010e0218b1705022c0c1448b0707b611b473c8b1081b303641ed41179af22c3a070c1df058a0efc0708abf01a233cc0b78b030c2e1a1430383a305de0bcc1b5829f17ca2c1403a860108a2168458b82e50b5103860708185022e01bc58a801d0bea348458b429185c216a2074c28716023f7c3278c130c96320c1448b07066a010c58b8291160a01f417080e9018207940f38dcf1ee62bf2074c2e100fa038402e80e9162239e40624291850e0a4458044359b8e03121edc05d01c237e4582828716020a2458382c90462099432b82670c96320c14840d99bde11bc234847508a2017407081e919c22c5c71482d1050e2c04118826500b22c3c03b8b15162203642d68d09161610d432b82670c96194c32686a10d5e18741ed853f180d3426580823104ca0384727817b0cae2bec1338c551c1133861738d2108ee009c062465786660384581833915f6195c0bd8d0884df077c02b833b18321874648864d001e09ba60cc00900163882178c5ad01b20afc17182df16062c146708b0118f630641784f85857e0b5c16c8b03161208d419d8e0b84de18b47054c4f83a60754383cafb06822c22229cee7162508ce11982c904d1090e0718abf006e039c57f80eb1622031c05981d302d63e14581870708a611541218b0f161a09d42038333099a019c62d8c4e8e0f031c0718abf01ce2bfc7c28b0302d6074c01b8075016a02cc7f18b0d1f3a09d419980670e0e183416586271612052c19e8343099a3dc27f1c0e3157e03ac7edc41516213e7601680b50811090e229845508ae2c3c5868b150486101a7c2c1d3059233ca7c0c16702d631be0ae8afa851f0b0415088cd18de0a3a5fac4cd09a22fd27bdc62717aa0ccc1a08afb02de052a7b9ce0b15f530b60fb8c2d0ab93c161a185d09b2b33cc5814c9580ba038c0624c93882a2c445a1c56d16251a2e0b380c7162a2c4c0be8aff03ae104c20a868b16162c442af80eb160e16041e38b010412325466046cf86d606ac0d0468b8d9e2c4c0be8aff082610542008b0b162203ac3458b43161d1b3e58a815300aa031c3678415162236840758aff19262c1c0eb8b0f00ee36d47b982c31d522c22367cb150d9e157c10e8aff03ae1524287821d15fe075c02a80c7016a104c20a8b0b162203ac5f98b07161e01dc6da8f73058e2c246668b169927) (q (ReplayFast.packedGroup 6 0x40c22c846316220344586410380b209f4080801101fe2bf403980cd0056188462a81031612040407f8afd00e60044061802b19fe18e2081c0c305be2c1411a8e1519fe2c32080c011018602cc07f8afd005607740e88b1515fe010c55f8cff161a10546498b1116263ebc26f8527158d03462748bf0802300440688b0d0206040401585d109da103a068c1cd162e009400f807b0022031406381db16120afc581805901fe2bf403980cd01de161c2318c7d15fe074430f80d10e1e34ec38a8637162a0ccc00984030a86340c0cb41cd802216a206acc7d15fd0346039870f066632b2008c6ff03b62c2415f80ff020601ec0698687162211ac233852100222afc06880cf160e2bfc1e581e51625004657e80d31622119c587846b162a144458b8043039a010c57f80d5160e2c0c0698b1108d22c342c388ed03f60a0c43f801116011bfe07f8afd0dfe07740e88b1515fe11d4235814916191bfe00c86ff08de119c5868b11016a105455f8cab00dd1bfe07f8afd00e6033422882bf1606016431186a50b1e185e228847708f211cc5868b150dfe2c3a0edc2bf1606016407f8afd00e603340ed86170d0e1c44228847708f211cc3118b0d162a2c3c35286ff8a221bfa3fec64b0ff3320c14947118b52185a343c01f004a01ec06380d3018a11b45884617803e009403d8b170c2e031c06980c5162211ac4c54617962e03fc57e81db057e2c0c02c8073019a185c310861d18aa1a4434384cd15da2c342c384030026334a343c98b057e2c0c07f8afd00e6076c30b802b1a3a18e658685871cb918c608085d08c2f040407f802b08ca11642318b1516222c3460d8bf08a930a0466b42bf857e040408183470ba10afe0148274819b0afc01480cd04ea0c5419980cd013609fc58382c516120d041a185d115f6041c57e866502de1c8c29fc037091f09ec58043458b3a163a17ec4151ca62afa066cb0305922c141678b0905fa0dec0158025003e006479d83450052033458a8c2d095e3aac2758108819b2c0c1648b0505a22c5c2c68b0f059e2c2417e837b15fa0dac1618b07004a0d1400f8dab15fe123c58880a9014a03bc01585610a22033431c86a50d0e108c2a483dd099a3cbc58642fd96060b0c583807b004a0afc1a282cf1612007c06282c9160a00a461482fd1a990d1600f8b03091e2c441618b07059e2c241688b1701360afc077807b08f22c5429f83bb1a460edc199831515fe0ef42b08fbb068a1ff457d453f85a22c5c2398b0f08ee2c341ee8479162a0b2458282cf161202a4077836b06f62bf428880cd0c721a94211448f85a22c5c03d846d0e21114e0b3815e84d70904016840908de1652118c2d109a2161c70541f780ae01647548afa83eb2bfc0e98d2d028a2c241998f9283e7077c02b80d30c1a002434f82cf058a31ac58141f1806e07b613b8b0083d31164169861c80232c0c1188b0d1c2a193c3298c5518261a5c00881e9162a134471541e996062c341188e150c9e304c326846305a2059c02c804315fe03a458880d3162605fc7738afb0c3a0ce429f401188c60b442c3805900862bfc201800d002207a458a80e91622034c229862083d3059c71d8e2a83cb05f464741cf877a034c1e58aff03ae3184135414784fe2c0a074c46b01ca2c4c2b6849681b7364c58940bf89b62c4a058cc551c0901ee0e780bf1606123c58880d301d22afc0218aff028e2c540fa81f703e22bec5848afd1b360b3c19d807300f6199c23e80da80f7051c58a80e9157e01ec58680c10162059c0378b13003a33920a3c0e9157e01ec58680c10162051c0b3806f003a10220a3c48f162203a455f804315fe158422b80d3017e2c0c02c81cf028e2bec0f981ed16122bf416780730c3e191c1e08208828f123c588845701d22afc0218aff01a601ec58680bf160603040a381ef16120b3c19d840d1af21334587807718ed051e05f8b0301d22afc57e848f1622010c57f856108ae01ec58681cf018234043188687081a35e42668b0f0a221522074c48f162201ec58680c10295036e1e087f881a7034c06b814680f7123c5888cd7091e2c4403d8afb01622c4c0bf806f008a1044585407b891e2c4422a80bf160601640e781e515fe035c03d84d1162a07dc0f88b0915fa366c167833b00e61874333864d02ce05ac55f80bf160602c438d80db160101ee2478b1103ca2bfc06b845501d22c240f78afd00f605b4561407b817e2c0c1618b0701d22c242478b1108aa105455f80bf16060a0c580833900f503a62478b11082a2afc589828701d22c020f2c48f1622115405f8b03008607940f581e9157e2bf458a8b0901a6134437d448f8c2e2afc0218aff017e2c0c1448b070586035430b8abf050e2c040218aff017e2c0c247816d15f607cc0f681f517522c2457e8b150c9a01cc5df8db2891f02fc581848f162a2efc5ac807300122bf40f681ef15f62c245a4833b17c9123e24781f515f5123e0f88afd03ee2c2405f8b030676123c5f2c62d017e2c0c30b8e9f157d2d6630b8abf050e2c0405f8b0300b2073c30f8621182631545d48b5915f52ea605f8b0303e62c2419a8e6496b3185c55f8287160202fc5818059039e2d246cd81ef0b422c225a4c0bf1606073c68c4617817e2c0c5a48b0903e607bc30b8afb15fa2d646098d0096b32d2458481f7162a) (ReplayFast.packedGroup 6 0x2c4458380c30ada061416d82d50aaa2c5c58285871c0a2e140ec412380322c340088afb1626133406c8b15003e009409181d315fe06640a4cd35029106660618dba8247004457d810516060ce40088afb1626133406c8b15019a03bc0918b1703f6066460086668247048c0828b0300322c3406685870e1e036458a80d115fa007c012807b00ee2c3c238851f1f0e0312091c0d9162a034457e807b0186048c03b8b0f0a3e1572091c1051606004457d8057019a18743268123162e0b846288b048247006458680cd0b0e09b2082c0d9162a041416e8b0500ea033416b8b0704fa004457d805705c62c240ef86230d4a076406180ef00f6048c57f8cd9046107660688afd00322c34287851f0dee2c3a091c10505ba2c1403a80cd05ae2c1c13e801115f6015c1718b0903be188c35280c301b22c540688afd00322c340ec84cd162615bc0918c09161e143c37b41d980862afc08282d7160e09f40088afb05c62c240ef82dd160a01d405980d9162a034457e8019161a03340778c7302ce2c4c67b841503362fdc58841058cca006458684150209066623c8dba824711c45cf410581b22c5408180d115fa004457d80cd003e009403d8b111a6a11ac57f80c503a6039455f816b020a1334589856d0aaa147c587807719be041e01c80371de22c2a082c0d9162a034457e8019161a004457d80cd01de31cc03b8413161e2c2c28f8bf28207007c012807b018e034c062846b16210406171827481b3040c58180d905c6034457e8107020a00a4782827481b3040c58182bf1612006458680ef00222bec08081e109a2033464881fb01b1040e0ee81d9160e00645868199162e161c081801115f6078426880cd01de103c60c8c9082070064586801115f603bc16a82d9160a2c2419d8103024506660ec8b0700222bec0f08019161a13440688afd019a03bc03d82db0d0e07ec6398c9103ca059c199833b15fe2c241e580e70762066411141e583b22c1c16d868700222bec0f08019161a134406680ef046107660088afb03c2006458684d1019a03bc13e81d9157e010c57f81e5162e07ec118c16d18e507ee03a80770a0a2c120f2c27d00222bec0f08019161a134406681db8b0e07020ecc27d00222bec06681e119e5070669d87c50805034606881db162e07ec581801115f60764066802500f60b6c34381c1192a33cc55f41c183b62c5c00c8b0d08e611e42368b0f162a0bf458840d180222bec0fd8b0306722c1c06881fb16060064586801115f6007c012807b03ca2c24118845108aa07040628da1157e1ba457f4231960e0794584827d03b62c5c0088afb03b201cc00c8b0d019a03bc64884cd09a22c5423c8c2c83cb034413e81db162e07ec581801115f607640398019161a015c066801f004a01ec118861b0df6079435084cd09a22c1458a8617018a163458783dd0846143c7c3423180322c340088afb003e009403d845108aa031458880e51b422afc71b8afe81a309f40ed8b1703f62c0c00881911d4a2bec0ec8019161a0334077807b01860b9c1708b09160a0cec1b680d103ca065c23084550a1e2c54588855d193a12bc64c41db83f62c0c0088afb03b2006458680cd0b0e118c2a48231160e09f4276833b03b62c22118c5490186006458681fb1606161c0088afb03b203bc03d82d505b22c1458482351f0a0db419d8231099a0b342768b151626192c0698633162239240cb454980322c340fd8b030b0e004457d85490672103a2a4c01115f607ec581833909db0064586846300222bec0ec80cd00e607ec58185870e1d103e00c8b0d00222bec077801f004a01ec06380d3018a2c442358467162a1a4c58741fb83f60afe13e8c6a83f706440fd801115f60afc16e82e305ae2c145848b07066e079215fc07300222bec0ec80cd00ae06440fd861f1826006458680ef005201ec13a8333062a1524648812302122c442668b1509622c4c235856d0aa907ee00c8b0d0022007c012802900f611442318461162e2c541728275018a0c5408484b1095e3e1a0f2c019161a004457d807303b203bc0668c911626134458a866702ce015c31086850c3618cc689836d197606ac69883bd19ea2bfa0eec01106722bea0edc2d905be2c1c582827d1b0506160088afb003e009403d8184803300ac00c8408830b34440758b0919a20cec581401980320ccc0088afb0052030c13a816386722c0a00cccfb08ea2c540088afb08a207842348b1101a603bc066846f161e01dc3338167016a00640378c06817f02fc58a41038c5a3812080c011030903fe23a846f162a144458740d18c6a193411a80138676099a008c01100262c5c1728b0305ce2c241708b051a2a00440098b1705ca2c0c07f8afd05ce2c241708b0506da08d406687fc80270344325801100262c1c16b8b0305b22c2416a8b0502062c3419a82cc81a303fc57e801100262c1c16c8b0905aa2c141b682d7160608d406687f88027004c58180ff15fa00441718b0905ba2c141b683bf04fa1864247401384fa040400880c301fe2bf4039802b01a22c542328013157e058c2048b0c82c709f42c38e191d31004e080805901fe2bf403980cd0c3a1a443108c5500f6040c58685871c2a1c3c00980050666100c63684cd02ce058a081c011018601ec0818d0b039b138458941038056054420740d18056))) (q (ReplayFast.packedGroup 6 0x59c008807b099a050406d4007804e2c0c0bf8b11028e010c55f8059058609b4633860d0ca61a5c0c2827d1626004403d8067000e32142018aff099a066457d81e1162a11ac6dd419982fa057a0c2c027160605fc588814700b20b0c0218abf04fa004403d80e901de13340b2815f0666059c5c541478b0e048a077c14708b6118458780ef1629051e0bf8b1100b2009c58182c304fa076c091c0d1162d03be0bf8b1108d6010c55f84131926337424940e980b2009c581804301dd036e0af8afa81a7036c58a4027804e0b74067c2e50b21009e030807b004e2c4463c8b0f01a6033c58640d3804e2c44030807b08d210d2067c0271622018403d80cf162a11ac21a40cf804e2c4402c801100f603445898b17019e05240eb81e115fe2bec0be815c819f0f7422d82c704fa01dc0218abf00aa188c3528d390c1a09ec5808cc10d5e02c62bb849108621082013c02702fe2c32013c05904fa010c55f8055002201ec13d80db16022c5401b8457004e2c5c13582c704ea0ccc0a48b131af22c3c03b8601030a31b2013c07b08ee009a02cc0cf16222c1c058806301d201ec142827f16022c0c02c860d18ce08cc70b8b05162e11dc66a405980862afc069801100f633040b3816f00b22c4a067cb07016211a406640b1828e048c0588b0d00862afc0678b0f030606562098b0a8307111424a40cf824602c40218abf0306033c57f84970aee2c4a0c1c0770246034458b82d1161a118c05880e900862afc008807b092e2c4c6498577162a2bfc0eb870f03820ccc5fa412383062c32058cb0d01d2030c05e80b700862afc03d828504fe2c04581803702462c5c70b865318ce1a5c3068e5b15fe10545888ce308ce2c54587862b1b7202c457d412380862afc0688fda81d30a14580827f160601ec09182f701d22c440ca8b0d004e034c0218abf00aa114423a846f08ee2c545878b1700ee0b440e78b091b6619347ef419584fe2c0c17b80e90305048e0218abf050a2c0413f8b030296030c0748b11040a2c440698043157e00dc23a8477162a2c5c1688b13024606546798afa832b11bc587807708ea2c542288043157e0154008807b024613842298c6c830b059c02cc05915f5052e0668b1100862afc0c2814b161906160668183962205fe0218cd682db3e0457f412383ae078457f8afb0ae6384a013c063004e0312074c07b01a22c5c2c38b0d08d21bcc013c0270811039629481a880b7048c0d0405989c2057a021c04315fe016457d805703a6016c58880d305120a041438b0716062c040b68e9d078e0ce4732864f0c9a315460986470cc605140c182f300121204310405b9c52034458b805915f6010c57f80e502da03a458a8465050e2c040e9805700ba01ec13e8e9d05022c0c19c8e650b4219345848d510c39016602d84cd00b22c4414380d116022c5c589817f09c233a4586828116161a54581418384fa38ba02cc05b00862bfc008807b00b2075c0ea81d1162a2c2457e84e909d62c346618b0f08e2060c28f842f03520de4703405b802201ec655815e80b338a40c28e9d05d2010c57f80d308f6004403d805b161a0f1c0ca816702fe036c1048b150af2190c22b8059080e05945878db503ee0f343e1405980862bfc1e381670412190c74e82e902ae066434f80591bdd066603a80730f8e2c1457e8ca507990656008807b039a057a02dc04315fe330c587801108222c2c02e80451702115402d80d300f60f1c589817f050e057c58084e309b21fd41228b04830b010c57f80110ac23b7c58a414d83ae2bfa0a4c1e103c61c1a091c36b1a650416117828f1609040e5828daf15f903662c0828a81a3034406c846d016616a206ccb1308da125c583827d00f615b42bb8b1515fe2efc0eb83c701b22c0c02c8103086a0b9c1708b09160a0cd438b8f368207017402f80ef998a2afa06ccb0704fa01ec03081950ca9034623680eb019b125429684968163004403d84cd013b057c0be8b12804b01545ea8e55160a2c0403a82cb006e31b200ccabf013a029c05480251b8e01ec00c82db19c500960308d9480332bfc55f8b07003211442d4401985ca0b9c5818e371611004600c8b0d01a22bf4008846108b6115458a8b0f16222d0c72c401181a22bf40088afb019a03bc00f802500f6036458a81230162041458b81fb08f203140818b111b4233c40728aff160e2afc0b58e42820702c406c8b15020a2c5c0fd81030246004457d80cd01de052457f81d30461052600c8dbf1619041600c8b0d020a2c0c2c380d9162a02c4081812300222bec066801f004a07040e9814915fd02c6091810516060064586801115f603340cc80b103b22c5c2c3826f16120b6416f8b07160a0bc463d8b110ca61a5c6dc83d9161e2fcc58540b18186048c0828b0301b22c5400c8b0d00222bec077809901a609f45888b07030a0b6c16a814d162e2c1431785870161076609181051606004457d80cd01de0b9c1708b09160a077c19d8cda8333048c0828b0301b22c540688afd00222bec06680ef0a3e2c3c03b819903b22c5c1738b0903be332a0ecc0d115fa036458a851f161e143c09181051606006458685870d1d0666061812301b22c540088afb01de0264069827d16222c1c0c2814d0c521a840ec4123820a2c0c06c8b1500322c3403d84cd1626048c069827d0206) (q (ReplayFast.packedGroup 6 0x31c0838722800b001c6d08043157e039c583820500020b1458482c1160a0b0c58180a5004a2bec00380c7016a02b40218abf00222f5419e83431ee205bc26680311ef61832000c007000200140078da0800b00040218013000e03b40028b0f001203a2002c02515f6010c22f845d0009004e000800701d62c44007c009161a115c0694009804a2bec003804308aa118c2308b111b42001658b8019162900060128afb00862afc0b78027001200045818005000e031c0218abf00aa14fc6364005802201ec03a807700e62c145878afd06f614740d4400180862afc0128afb02de00240128afb000e031c0218abf00aa2ae40078b0700260ef4000860d0c22184c01c86470c0e2bfc17782f303a631742cc869f072e01cc6ed4001800e031c0218abf00ce009c00080048073319c313802515f6001c00882171a2e340408140138012004c0028027800e009457d81d315fe36840f08b1500862afc20b8b0b1b7e2c346738b12800b003c583802515f6001c06380b500862afc02a861d18da38c43268005099a09a42008c0a8027009457d8007018e010c55f807500e6027c5828afd1c821942007c02515f6001c0638043157e039c57f81d319e5002600380c700862afc02a802515f62c240ef80090c3a193463a869f0c86183401380b500722c2c02c8b030676004c058800f082a380c58684cd198d01660218abf0a7e009457d8b0903be010c55f8055000e031c00486028073010c55f803900b500260138b09004a2bec00380af00862afc008807500ee00040048b05161e0164580823f07022c2c02d860d0c4e05bc696405b800e031c0218abf002201ec20b80671b4205b202ccb0900862afc0128afb02de010c55f8009004a2bec0ef8007018e0cdc0534027804a2bec58481df000e031c0578043157e004419980271606027403a807700122c14587824100b62c2c1c08b0100b2368457f816b014d0166003804308f609fc0768007016a31f402c40a7828a316c660405b800e010c55f805b160e03ac20b8b1080b702740398afd00120ccc0128afb03be001c0218abf002201ec0538da115fe05ac1e18145196a18bc0d5868500b502c60128afb03be001c0638043157e0154008807b162236840758aff160e0d441e18d3115fa1b3c62e409d804a2bec0ef8043157e0ccc13f8601160d01662ab8b0c804f00941328348804b001c01280eb1622009c0218abf162613841024025804e016458380251606009c266809d19722c5204ec2c3000e118404e81d701a9027600380c700862afc05f81c0804b009c00380c7015a010c55f801100f600940ae85eb067e027458680b10c1a00c40ba80d4816302745868b07004a010c55f807b002205741a08b09077e0b1400380c700aa09ec5808b13197e2c5423081490fea36d45828b0f0bea364204ec07b002200940ae833f004e17ac00380b507ce1022012c02700b2059c00380c700862afc012860d1982123a012c02702ae059c04e8b1500862afc5838c9b000e031c059807b004a2c2413d8bd504ea0414580402588c2001c06380b300862afc0f18024813b001c021801118fa34a2013c007018e02bc0568043157e004403d816502be059c0138b0d013a2c1c0588b0306820d1c19f8b0900621834341868b01a22c0411e8d99032903460b38333000e02d40218abf00f623346278aff043a156a058c027161a010c55f80b1017f051c7ed40b1813a2c1c1618043157e009c586801100f605940af8333000e104c1368b0b18ce18347a4409d804e2c347f18006804f004403d8007016a010c55f8b130332331c56e868d01d9001e008807b000e2c34013814b08ea2c540eb81e115fe2bec04e8027000e2c340588afb03c202fa058c00700b30734586402781622c440218abf16be036c0038b0d00b2009c58182c300862afc13e805507be034430e8007161a01dc587846f0aad03460038b0d081219340218abf00aa016413e80db004e2c0c1618007161a11bc58780770c3618cc23a8b151b6a197c0588b1108ee2c5c2d682f3077a030c0688b0500f6038458483b91a9a0ccc1b5837b04ce2bf400780ff032d038602c802716060b0c13e8043157e01540038b0d08de2c3c23a8b151b6a197c0588b1108ee2c5c2d68e0e81a302c458880db000e2c3402c802716060b0c0218abf04fa015403d8075046a36f432c841716160f7c6908409162e030c40a8293077a0e7465e8b088163001c586846900c6010c55f8059004e2c0c13e807b016203846ce8b0517f22c2c01c80ef0d46183c326806701a23142077c007161a11a420483d715ba03bc58780b101b610842188cfd022e2c540eb857515fd045e2748571164102c602c802716060b0c13e80ef161e01dc0218abf00aa036c31186a5000e2c342348bf908122b7458583d7162600e42708c6d15f605ac0588afe81c32c24234807b03be078c0ea8afb162a2bfc27480e081df001c074cd791619036e5898007161a036c08b8b1481b719dc58b8007161a136c6d440a78086105c55f4007802201ec00380a701d203bc266815f02a60592003c01100f62c4c0c280070666036c57d816502ba137c0be814d1629036e003802702c50346199801100f6059c09f8c6e800f06140bf8b1100862afc02c802716060b0c0688b1708262c2c00380db1fba2c3c233818281b7) (ReplayFast.packedGroup 6 0x30441d887b707362f641518b968137042c00482f1017602e4031806100be01741858d2b06520ec417787ab0fd61edc1cd8b89172e0b045748ba316ee00dc04d42ef86b60b7c3cf87b50f3908ae004805f00ba0bbc71382f1017202bc02f805d045600e43a3835b0e6d0bbe02980bd017202bc031806100be01740ca83091f560bbc2ad822b0072387c3f38bc68013018c030805f1cf606541a68009062a000c01a84f4862b017402f879316b61cd40c681f905e21cac030834907320ccc0318315042a1e14748878d1c7e30fc5788b7b188e1c8438685a50b46151c34486010791002602e834d00be0bc41b0835f0e8e06340c5801f002e002410a852b02710d3602f80611cf60d241cc82f11f6a0c441a785d90bd600d41a8835f06c21d1c40187eb0a0210043ef834d1b0e1ac435e81f10a461fc21a8c7930f1a1e145ad8c3f0e6a311c39087030a0216742a186b30f021e1c7ae8ac90ef90d3602f805d021604540c382150eb10d0e031806100be0cea1a0c33917390cee3f28b72865f018402f805d15ce0ce456b42f18f9e0bc43bc8ee300be01841a483990f963b143e4431580c23f3c7da42f184b60bc217ec06100be2d0419c8b3485e702f40578cf885e302ec057806100ba0a2c68f83010f32355408587cf18221ebc3e585e106ba1ce47d1873f0ea21ef41c58dc31962127c2cb87c10a4e1eea177c0b9015e017c02e8c17045219840c642e785360e0a172c8a1072a2432171c4fd00050b7e2ef85e10f3d0b6e17f82da85bb2e1c19c8b5685b7086c1ea42d98b1e164c17088f285af24441cb88b883ef0e540fb42d58b2e37a2168c8eb0a862392137c9b304de26f20fbc1b1022a07da167cbdd06fd0b362f584f50b9e0b2e7e68b3c8593128451e42c38b3e2c62160c401176901360268b310b050afe00c84731a890aee1c58387116d0a4e14881f583ea21941b1899683eb0d840fa42919116295c1af89ce851f1acc0d8427d97aa0a2a0f0c1e1096909d6258810884df150c4da40fb80ba010407d426d870e2242135c4ab09e509a6417882d10522f144124267814e206c08a884284ab0e5c4914247923a243c1aa883081d703ac24b4021983e008420c4245852e3f52121c31519d509062f1853d0bf508fe33e86b51bb108f624385b883530e740c98c3d0c762f7c33c81a8846b0a342c8422f9cc208ba119c05905c60652118c24b04aa00ba088cc1d16610296052886f022a20f2087c23116fa044408789b0846321d440e8115108908be4c4835f10ad088e7bf89c883533f1c0d441b395b21b642ea83f1090603bc2b481b31be90876409821d116e0d94454421d90260d8c1af88d0842f122461042098f463bd2102cab51d1623e2067cbd5019e09d20fdc36114a107de6eb832683eb0d9442141f3873a2daa0f8c4a10a86134a0f7c5411e2107b6244848514d1079608d8127005d077e2f28f0283bb0a7c27241db89fa2ce20eccc1d1415074e2ee8f9a83a3175438e41cf8baa17220e6c5991ba106ee1c781ba838b174c74941c38bae1b8a0e0c3951a9106a61c28fc4834b037469b41a18ba6175c4e14199932228020cbc0dd0385026e0b783390e46026c68241958b9639aa021c85900862ef2074c49f0dfa3c1c36580e90a2506167aa8cb0810b150404241838326372a0bfc53d0109051e2cf8146817f165c05f417d8baa353a0b9c3bf0de102a62ea80a882db0e5c2cc871882d707bc0d2416989fe13c2021c0431781058e17c8c7e82a712245e5414d9d1205344f18361141105361a9835714ad052e1cb808317c60ac20a4c5930522163a0a3c6eb0b61051614d824682830c141c3832682030404145413f835a3792091c3a50622351a08bc5bf1bba1642083c16b03a61ab2082cd4706220c542558d6f0a5235e41e881c50a41040e392867b0d8e14541b840ff872e0e2c49640fd80c63ef2077c5d51ddd03b646f80ed0222045442040ed90e2043c4d640e9886610dc06540e781fa3b42072c21b1889038613983ab1f49011e023809081b725bc76340d594da166c4b040d38b260aec239844881a329d471a89e8805b00b414e82e11cad031e14c82ba817f121c2d840b19f6e0cba056c4851ba902a60888d4e814f029c08881131169029e470810f135d029604f88db021e26a204fc111022622ba04ec96d12ce121c4a3407b80f62cd40b98ada80f705a40b78ad080cf2a542a08aa680b73dd455440598b96173c1a640558802162a021c859082e2bc201cc9d715c500c61cb859b1acd009e2ce8590804b0e244c140198532164a009c4290b2500462ea8e6e801f2a642fb4009800600d4712400788ae078c34f40058b5211cc2c94001804a2bec009865700122c0c0128afb00862afc0028aff02d6000400380c7002201ec00c8277160200dc1218067160a1834313800f05fe366c0fa4019808600140008019000d004e02180050002001c0098019960e03b41638122802700245818001004a2bec0038013160a090c0f6401380262c240048b03004a2bec0218abf000a2bfc0b58007018e004403d800f15fa07c43914013800e03ac58880091606009457d8043157e001457f816b000202a405280c703e2019c30681f315bd0026000801100f60b3c1648b09160a002457e800f86f603946d74009804a2bec19c800700862afc0028aff02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c00b8003001202bc3a3880900c2026c099803909f6014c07580f4815f002412d80350012000c3ab80af0e6e17843a2806300be007c00b8331065604cc2e68207185614e46118052815f0024001875700f600d405e805f00ba007c00b80610266026c01c84fb01d60d74197409b800600d400f80170012018409984a3017202bc031805f044a1da44c04061815e017c02e832d1ca2388c67b82068013005c00f80350262033401a80f3002e007c01a813106c600d403d800900c2017c1a18e2301361dca001c0350176000c00b801f02620364711805f00ba15cc72840d981b200d405d80f381e6018402f8349073200d415140f396da1cd206cc017003e00d405d8131019b1e4c01a874700f60024030805f1c460f2c1a480f2817735a4337803501760334397820b0e0a00d403d80090e8a0be439885d302d9033605d82df001201ec17c835d0e9e1d743ec87a6817700d400f8017026614ac0b7409b87960d2201ac0cd006a026c03d800905f20a1406c80bb01fe35c438185d3025a04a4001412d803e005c3ee87610ea604e42cc8c111fb21ec205dc0cd006a02ea06cc07b050a002417c80cd006a026c06c80bb8176000a06ccd710e061acc38280d9021603fe198800281b3174c6c387e90eca05b43aa40cd80f6002405c8285019a347c6088d8d1bd5033609b81a8806b0bbc160809b00f6002401a82f90fba1d842cc80cd0f020bc474140cd858202ec3ab87530f3a0e5c2f08cb0806b026c01a85db0bde1c0c359807b050a0cc40858c59097900d6160809b00f60024030805f00ba007c00b80d90272061c0fc83cb069200d42e085e101fe0d043b9403580be01841a4803500a6018c24c853909f212ac29e80cc81b300d4029809b0012018c030805f00ba084c0c3810b01fe126c2e084f90a721c841cc8349025a0d5c06c40ff8c92026e03d82e900120be4404876d0b32026c07f8ee10f260e4c11c84ff00a612246ba423980ba017c03d800905c608e4109818702161f7c17c876d01fe1e4c1c98ee1101216643f5849d1a9d0b8e07f809b0a020b8a11cc75901fe1e4c04d807b0012018402f805d003e005c3ef8139022a061c19483cb00a60d243d5880905e6122417e40ff80f6002440482f90eda166414282e901761cfc60887590fbe03fc56c86ed047216ca04dc07b0012202417c876d0b320a14031805f00ba06347a3821302161d641cb809b06561cfc2e785cd0fbe13d43f5822b893a05f209bc3290a5e38e2096c3010f4d036601a80530ee61784180878e819b2d943c3409b8352002402f805d0df20b04001407b80f602f405780cc80f7036429580d900c6017c04d807b025a0b042518d69006a13e429c81371c460d0c1a64137817202bc2998224825b026c6b4800280f7026c06c806100ba0a2c03d82c104b6000a03dc05300be01743a3807b090614c43ea409b80a6036405c80af00c2017409b828b0492026c0b782c10e8e08ac096822515c21224404409b8216026c0b7c0030252142c0b7409b8012018402f8349074a1edc1cc809b0eae14e43c981410cd22f7c2fd85e3100504de06c806300c2017c18482c1094604dc01a84f90a720d0c1a6836316c50d36030805f16c21cda1a1c35d06ae1cd209bc2c1001202e4057812d026d0cbe39b8acf15c10c2606c8009017202bc001812d025204de11283d481b30364030805d0e5a04da180c06300be308c6e185391c9504de004801f002e04e418a813685e3018402f834901360e643a040d981b2002402e805f030e084c0fc83090316140c030828b0b020bc412d806100a60c0402f832f0a722d841a18e8513ba12621a1c74f06ae1d2a197c30101360cbc1ab83419d0a1d3a197c7730bc217bc38586d507690366184806300c2017428680d88613018c030805d0612036606c804286130ca40048c8106121cec71682f08653002402f805d043e061a184c00900c6017c19683d50b9e173410f89810a110c06004806100ba1f7c1458581061232043ac83010012007c00b8de302650c26031805d00c20a2c2c08043001214341848759062b084c1ea43098fbe018c02e806105161604021800906022ffc1ea430185e2045412d879285e3018c02e8acd169a2d2c2098ad085df13fc0d442c189fa38f2151c7470e8a3b143a1420b85be17ba103c06300be38ca04cc20b0132081a11cc59f100502ee004805f00ba084c05d422b9e721e4a0d4c00900be017410f818c832b143c217408d811a0af205dc121030d026e031806100be06546b6400985e2002411581a901360d6c05d80af00c2017412d828b06021e9470e8d55187e0fb439f810b0e0608e43ce409b85e208ac0d4809b001202f405d80b9015e1eac7b583b10f6e0e6c1a1832f08261054151880308021fac27f858100a63e8c667849704522e32151c06100be0d045b8422b8456002204dc009013608ae7b58fb482df018c02f805d0e8e1fac401840115e205bc5bd409b85e2017c02e81a9013606320d4c1a906b60d9439b41a98f560d643a3409b83f208ac00482f1017602e402f805d003e062c10a810b0252026c6d185390a96068c1dc8e6905461d643f881a90f6d0a8e1ad874f0f4206a43cb409b82160bc4177809b0216002417887eb0eb21f7c1c8849d097235f435886bb0eda19e432081bf04b61eac17880bb0172) (q (ReplayFast.packedGroup 6 0x1ac435c860917be1c2c6b8844905aa034216ec30d05ba0cec5b38511150a100453c430d87b2150c4f640238a06008a09dc13b0b1d04967d081250bb636dc2f742f795d62edc20a8bba85072eb415b427d807e09f209dc149018211e409d852084ef173c2e6830d03f904964ec839d073e274208cc25b023e0cc4195830d0b9a173c092811903fb160c05d82d8838f12f4439418d83fe07f452940d181a228e20bccdc700a505de5598541154505565dc8ae9082a2ed208fcdc7023d038e01c8c5f01c60af208fc25b08060cac198811f0b05051e6d382f081fb0a74178406f879e09dc1a4405f8bc6051a020c4871ae900e638d806f00820cc201bc0371ad206045c740378cde00dc297805e806f19bc12d845305f203f401b82f702ee0f2c0bc84ff031a055401c417981fa14ac201417785ee0cc4608832b061a3efc07e81331b8e17342e7803707a205dc108898100ba35e42028d210b2904c6213859281fb19bc02fc25b00be371c19580fd0b0502f605e8cb080bf11bc09882f905ee371c01b828518220cc4195805f0b9a0c3c18688f30866049422b412b825613e2098c25b08a504ae0bc84ee81fb013c07e412188ca2caa083cd791a42163a07dce11029100de083803701f60cc414183d50426314a083c03701f604840958181026201ba01ccd1f18220eea01bc03701f614bc2818ddf0a1500de07d853501f611c42978463009e12442998581183a0ffc68f833102c20f7c01c81ab077a115422f8af516fe00dc08381c7172100e623180fb0a6611c468f8c1d02c20cc40e3803888e304845ba40fb81f611be231825b06560cc46e3811e88d3154c233c45f10ee2f22232c415165111765978b2516360ce422e445f88be2214242886888c7096c2c14461880e36a42c7445f89061224435445b80b607b42448a6081f7116c12d832b18220cc46e385cf0b9a0c3407d845f05b20f842c1445f84b60cc422d81811afd116e22d825b080511764268543109d116e12d8d1f06560c3422d80cf0515116e12c825b06560c341878c1105f23efc22bc5830176164a201c4030b0511565728b9b082a2e62229c32b061a0142228c45106720cd45bb445196d22e8a12acc1f12b1040612a871880a304041e7404f809e01441984449954a150c557405b9eea016a222c48314ed016e54e854300b510de0618c8c877f12141f88b1e858f018c6fe425f8bba177c52441d7877e16ca058c4870b2e02fc6258e730b721efc16381d718c901ee03c825f0162049470e83f500f502c612f8f5304be01e474d80b0827734ac09d42c9948e0b2221ac28d06dd01ee03d832a8867143468d442184ae104a20cc9151bb2245a133c38d071e23ea053c267014e21ca20bc82306c623fa204cefd0811104e15b82bd17aa1eca0f8c5e503e10cbe1c4832e81a7034c2c841d187e20742116c381045908de7a08236881f166c79440c59e820312204ce8f1161100e6b4804f1a1d0956201838b04a9100e4618389112d0f9e1c5888e87bb17445e784c1193d0f6629589ea85930b2451d402980f600a21ebc3890726261a151c2a31e423c521e4c93112060e3c4c640bd817a231c1c488a0817b0e2c1cb892a806b3e3c2da4029817a00a401a425984b236c21b6c36d111a0e2445343c391660e5c48543b9822a361a1dac21f031d0ec60ff856887532a5c25b40f7831e03dc0c6439b9182397a1c8c5e11e010d962ee836480cf019c29e8ea687070e0c44f838b12510e0e1cb838911890e061c083571d990e064f0836112f50cb611c8a48827704ec19640af815e0cac198812b00f5077648f81dd1f9223fa1bcc36113b50dc6408884a811f0074047436d872e0e2c47e43658bbe17844fb43598b3a2c621a8c351071e0e34486435192720e4c4cb434f84b63e8a08fc3f7061a047a1a6c34d06ae3de21a6c97d06c621421a1c13500010d061ab89a2865339344e042e585ca0ca41cb88b4865f0e5c1c988a682d3055c0b44159895e0562194c31d07260b92184c5990b2e2512180c82f0b3621aa17ec2f919010bce12e824d005d0bc6002859082df0fd40b742ef867e062a171c85b10760d944c642df93060e744c941598bd60562036c189031601b474342cd8a823f5a165c0b5018208a2160c86306c62652151c38d1e2905f61ca811502f909d61cc8d6484a30d8478b423986c226da118c3c10ac90896043834882b712ac2a8815a844321dc1b1826e841712942e842078fb61c92097c8791595047e097811e81f303e40d341fb86220e947618ef883cb07ec4e341a99bfe292a0a5c59b0295047e08f802e8337066c13a416f80c603aa09bc39115b104ce110813185fe0f52081c38b074230dc29e8193020504b62a5826a82530be43d98ed281ff16640e240f583261c4c33c8ca281e70bd417d805c8007000c16640eb80060b2a073c0030461036600181e48163000c05840cd8006039a062c0031e9502f6001873c8177000c5c040b980063f0a057c00304a1026e00183a880f7000c7db406380063ec2030c0031e75017e0018bee80bb000c062402f800600ba029c0030951012604b8ded0092160a01ac00317d9008e1148e66803f0a3401340179ec602fa004c5ef1b4a0b52001c0030a6600d4004850d00f602f4075800300c60174021853500450026297800380f600d405e805f00ba) (ReplayFast.packedGroup 6 0x106212dc97d04b635c218cc0390a66008c153803906ae160c1f685e10bde14a40b242a78a5e00e212dc971036e25e20e8c1d104b5082e153820a861f166c18741658e061acc7e58165036e079a17bc1530e310b5e2cb83e48587286c60f8a1e854f1c0c35982a7036e284c7268a0e854f288c7268a18841728947268a1a83cf0ca44d74025804a24220dbc7090c121c0c35383ca82a7054c486859b134506d638586d50e061acc35384bd036a06dc0f3899f03db12242b441e7890a110a0e8c5990b2e244a0e3c907072e22ba0d7c3950726223a0b2c99b1c9a26720b0c3950db905762cb85991285054e2cb8599120105464e38597133d00e6105803902433b4c0b182f904f9047608e83950726225a08ec903072e22b2084c109072a0e4c4064109903e0e5c40740e3913a0e4c4584051872e0e544844047872e0e5448040398046160c01c83ed0ba635c438186b3008e0b9436e830d04b6111c2cd8340808f008c2c183ed008e00e4105801b0bb635c438186a70e12182435980611e86038c34e8109083616e403282e900a104260908489072e250a071cf6d083a163c2ce800880c30c342cb8599112a06c448040398a4a00e42c183f707fa03ec06182f1008e371c1058023023a13f46b887030cf62f5414685db0946038c1728cb104b6054c14d806101b200bc0a8810906f611420a9c25b05ca0dbc17b40e39ae21c045ef85db0946040465880e30536018406c802f06320544144810906f60f3a080c597020104762ed8023023a0b941d98cb103a60dfc1b189a2823b160c07d80c305e22f5405a8e4f05160ba401180471ae21c24304811d0b72117c1ae8363091225e208ec70117be0dfc080c59906122504161894281c70db41ab82d6808f148c011820b0072160c2958111008e13fc1da82891bc5011e10580230072160c295801b183a03ec06081a30a9a02d40678111009e0fb40248e4f02ba13c42b983d1051605c41cc82e91ae21c0c3598047014e071a023cd710e12182438186b303a216e47628819158210540d740398b06082c01185ed06e2038c292801b022230742818d710e061c1435981010072079c14480451a4a3abc22b403986e2160c07185251ae2140c60e80230222006c02783ed009205840a98039008a011c7274039892239440e9845500720a9c0e24101983a006c1f685d30636174424d84b7061a0402071c3710bda160c1f6802301f6030c06082f117aa0d3c00d8111183a038c281813b02ca35c41bb87030e121acc304811d0316114402280bb0b1e16740f683a913e107b60e885b103da122416a8e4d14b504762818c1d016a124460a8e4f023a11a21a7c5ed1b8e0fdc1fe834f02f301840bc434f9ae21c0c36380fb01860bc45ea80c10bda0d9421b88f3097e217422882d719620bdc1a7825a86e3148c2c1852b0036033c60e80230222082c2f6804901f6038c09d80c301820bc40b2837707a20f3c10f85730ad60a24728845106e21172201c30d0806095660f825482a71c2434e87030d660ecc41384bd02a50dfe2cb837e87cf23544698bd311ad082e2c1820b07f20fb4011852707cd0f6614c80d28123012c0488047808e01f2105c3d90b06008c063839b0415031e5eb804b018d079e0c7818b03ce059212ac25514c9074618685991c9a07421ecc58307da008c1ec83e70a4e008c449820a888f24340d888a0886712dc18681c48807166425e8c1f113204544824153929625240a9894c87f72a3c2008a7e87cf0e0476481990fa630fa1f2c30d0b32307c49f4255861a166c12a43d98046224c6b1820b829a1e8c2cb81c482f31744105817901f60a6c06182f087971b9405f83bb883a0d121d9cf2d12190dfe12d859b06ae24321a7c5990b2e074444a893f16de250a0a1c1430b21019e033859f00b50cee52f808312a10bde17b89210b2e24aa198c4fd099507a60ea81e88657225c44a8f5d11310c3e4ac8bd112d10c361868a5d0b36253a186c5990b2e24f217bc59b0b32285216bc2d707120f9a16ec3751a7a0a0e1468277883a164a12dc91b0b36279a12cc4470b05094e4ad808314cd08960418a6c83fb04644a3859712d9074e2cd859910d507462f8895d12be074c4a04017802e312a0c6ca6f14d62f4c53240698b3201a2071c0e30b0505ae1fd858282ab2a042008a90827703f406180fa804719bc011412b84e209cc07e412594ee2a4c0e88ab48243122424288d6823f254452f808311c504760b0850715a504662cd859914ed038e5e784b281a305ac1a440b3844a0dfa03ec59100fa3e0c01740af88f2052203fc59b0e3101ee433818d11a101e62ce8ac880d30e3c6e9404f9af2325c2c7403982422b12011c0230a5e3dac0118039009e01a46e280ae80d300e41ef8462809f01fc1f280ae805b00b40984039804614d401c4047816602d42d4403980460d3c01c8253008e008c07180370a6635540858e1d07da0ecc248812502a900e601180470a661244027828700720cc41958069023a09da027c043183a013c1ff801b07c6096c19585cd03f9011e01185330a1900a6143804280473dac08f8259006e04646be82531aaa173c2e6873f021601e470e807b050600a41f683e107be2f542c781490276167423680b5018211e407c804702560af46868289004600dc09283b3006e0bdc16e84bd0d6e))) (q (ReplayFast.packedGroup 6 0x4b62cb8de680af015c0f0411d81860522079c115047d02162f2808481a7203c1c5883481272f5c00e85250123006415f842e808f0a64178403986c23df200dc01b0a66011a00dc5830076008c00d82e307da011c03685dd0bde1c0c3598e4d025a14a40b2836110bd006e01d8039008e04b400d804f1f1a0fb40118f990a520a5407d80c1076e024c08085ef0e061c040b2811d0cf61acc5ef8387012232c204fca411359006e01c80230076034c0ee83ed00360b8c04f818481a700ec096802307da034c17184e700da027c61f81850e061c241a886a70c120292069c023008e00e4188803b0a5203cc08085ef0e06059435983610592034a079c5eb02ae35ac2e88399093603cc0e283511d8a0a8a079c5d30be20c340a984b706c21ad408880f2825b14bc023411d8e061acc105409382ae01647d28ef304fe0af414081c90396024a088c5990b2e24ba079ca3700fe24e2069c433096e0f2200dc01b183a04ac07e80c31f820524145806b0175029616a83bb1ed902460488f8d014a165c0968c1f1dae0442052c2c3014a3e2c08840a5896e307c2e380a50239024618682d704a901b612882c0808f01b4011803b02b6011c01c8583017a0fb4069813b073602440e240d39126071404fc4e702a6165c76a406d8076056c0118039008e02f4080858307ee0ff41f68dc700da0e6c6588091820217bc38586d50e022f7c384869d01a60d840a88091013e2f4407940d3823a05140a1406d80c605e406985cb01b200bc0a78ceb098601b20adc52b008d02f66e380bd0b0505162cb8a331eca28d20a1c11d14a207bc51b40d384e20512048c9cb0b2e2682023c0230076011c09d839b0b060fb404881010bde034c384869d038a04440a18361135e266c53d89ac81a704042f787030e022f7c35985d3183e1b7408e8361013f04b44dc40918076160c1f68047027600e401180910a46034c17185db0bde182c04f414394fe165c52c413b818e160a096c11d0b2e298c7cf8a10823b292c2cb8a308223290c2cb8a2e81e7267c16688aa814b21f41ce828d0285027e25e8e4d013e029440b40919f52160c6e38537095637ec1898091009e3bcc15e815b0a9e03ca069c58302ae17ac27f812d01a60a54027816916663f4402c41018bbe177411c825e80c3055c27f818a808f008c023803b0b060fb44498d710e061acc0e280610619011e088813b0b060fb401d80390046013c08085eb02ae011c2e783111ada23746838590808f055c2f58c411bf609fc14080fb0596011a088c583007600e401183ed023a0c44088413b8b060fb401d8023020200ec011813b02be00e4188858307da17ac2e8849b112635c438186b30865057e2c1801b1852164c5d385908277160c1088023007200ec2c183ed02020c442f58dfb0ba203ec06082ce823b04ac7d281008223351c080c5db0bde1c0c3598893080632c205ec3fd07ee0b1a059caf703b63ee41fb85828127063c626818680fb0db4197839504d9019e25184fd0bd6055c7b74047830e0a2c19e83dc808b087c27f8157031100ee02280390076160c1fb8dc707fa018c6fe81b707da03ec02380c305f209fc178807d0a66176c2f7870117be1c2434e87030d8e024c05980668127176c05e8093038a167c1c14067820206342cd830f12c9011e01d8533007200ec2c183f71b8e0ff40318dfd036e011407d80b507da008c69b8ed30166176c2f7870117be024c02381f9079a0e6403385fa816710742c7859d0125011e2ed85ef0e061b1c35380b30be20b947b6804707cd02ce2ed85ef0e022f7c38186c71962040402d818d0932166c4b240938bb617bc3808bdf0e12182420f805b020216c4004845a80fb0e9414d823706910116292803b8b06307400d8039008a14a407d80c100760be413f8dc9027500ee01c80450b0614a407d80c1016a06dc0278491183a008c01d8ed3011235641ff858f07c6167464e8a831be6311c1cc84c71db2393c0af8e5108cd00ee2c18039008a14a407d80b5036e06ac248801b07da0ef4011813b01260e94263850d1ae205941b1845f175e2ee4595803b173501162c1801b036e0fb401c8023022201f4022828904fe0be47e08dc7077a03f418883a51df237ec05983490322140c2ed818f06ce17bc0fc842b0e121c042c7860917be167408e84cf03be239c16a88d2823b17bc0dc85f105ca04741ca81b4837317bc381863d196206e4186811502a501f62c1807d1da634dc05a80fa80fb160c60e801b01f604ec060825a808b160c60e801b008a024476940458b06307400d803903a60a04022845700fa0b8414e83a50692300c1e641d3836e00e42c182a70a06008c088804f00360fb4145827305de12442ed80fd074a3be41e68087182a39442d481091962074c13442ef83160bbc1a385d10bb6126c2f787030d6612dc186811d19610a9e0278c1d003637ec25583111de6153c0a4809101763b4c022812b0515096e0d18ef8841b08341d641b78a5614bc2c18039036e0be412d41b78b0630740db821080c3018405384bc84b70af40d283d48423006c291813a836f3be4793821115f100e601c802304b61e8c2c183ed029a08b429781b701b5096e12d803905f20c5420941b7836e30fa12dc0390a66176c0118039054e0c640e8858307da096c2f787030d66071429483230726) (q (ReplayFast.packedGroup 6 0x46c1e081da820b14f44b685d7040a1fbc6f286d902321acc2988e971bb22a4a072cfa70d860782012c007004a0ef4199816706d219d42eb896d0726201c4058aaf156e178c07281190a622a4c0e9818f1549039629e80cb04d21c7c792848b03d10096003896d004a2abc29e888b02322adc2f1853115263d640898d5301c71ac420e8bdf00cf35cc2c7402592da0e4c2eb8025155e14f40658535023500962eb8aaf0dba1b6429e888b188623e200ac5310035001e0728007002a3c4c012836101fe2422012c0ff1269005600a85eb00ce271448485dd0b32041461f81c50e061c24012805101c61acc3698609033a3ccc7e582651e62167c208858a820b0714787802480cf00541b180670b32063c4154067820a20ac0918025038900b6059852500cd00560168015138a242461f85990e022f7c658802500a2038c0ce826f1d6500560168363002a05742cc882b12aa258c2f784010e061c0435986bd0a62140c4a5849d1b860ee4706810b113a04f47b34015802a04161c981c4805b177c2ee8a9a802b25542ef85ef0e1218244b181c50ace014407185351285001e07289c912ce175c1c98599002a294c176802d1566259c4e483930b32294c1af8333000d00b6298811b1ae900564b385990726175c00a83bd12ce16643ff87fb06661b7455986ed0e4a07ac2cf85b31d6636b408d848d08fe0bac29c839903c6188434283a306d63ea4016812b05e6041c57780bd1de5005654f8105151a12741de85d70ffe1fec19985e515663704736822b03de0fcc1f78369021a15f400a41058bae2acc0f585310235039607281050912082c2cc8c210a7a24cc24485991ae21c2c36a85690e022f7c3848609038e36b41e085270221071e0e38936841712240e28f5b0545068e24482511ae904160728f1b0912068c08285bb0b7a175c4cc89cd121e2f6c02f859f057e1bbc1cc839d0a821b7c4c489bb0b120c442f5834a834716640fe896b0476149c29e8932820b12241638a5512d60bb46ba40e58912039408285990416243a082c105091207147ad8c210a7a242c4df83c3071206744c24105891227342cf805f0bc616c41cc8c270dea14e429e85410daa270c4dd8105108a15a40ff8529116d039624480e50346082e2cc8d7118421c2c29e86d50ad207e410583090a4e2572105cd710e1218241648ec4834712240e28f5b18420e541c983870a7a227c494819d12b9039624480e50b3207f44b58527058225820c7c15901c2048c07e40e5831e175c24481a30a720b2c29e8af70246082c16385f3155a28ac34080e50956041454183991af22dac0c88520859714f41658211053a0e4c0ce89608597175c2448d9f058e222455681ff0a5223da163c48903d5068e2eb823b01960e4c4b5418f89120b1c2ed8c230bde1c0c384870b0c121b542b481f9034616642cb854112a624fc4ab818f0593167c1cc8e710b6d068e2eb81a30b720ba41e683a50dba0e4c49242c789120b1c2cc82c8858f175c24482c907260b1a164c96b0562256a163c0cb03d605da161c52504b5074e2a08d7b03a6386c39486bf0d82122c23e81df194e1acc36d85a51b0e159408a8c62858314f411d42b18a8208ea003c59f0bc60ac42ea81eb0e3e321c37086dd091a182412a85b30f861f1c1b482c5000e19c2158c9ab147e05ce2eb81728477158c6c28eb2807b12740be85e505da370437081ef04560fcc1f7865d021a0c9415582b1047617fc30a803d1ae90afe2cf8c2683c31ca436086db03c10aee4138599014d051e7e08146854f2a4408a88f6853b2f8478e429592a204544514173871a05ca13fc3111a860ebc0234279870a0e1c4cc427397c208441d282191e3a22da135c55304d509b608d849116a509ae54c8b5484d31b746f28725156a3acc559425f883a0b620e5c3130395096e2a98a990922046c2858bc884ab1bb4392812684a30f1c75a422f845e2832125c9bb10f60d7c5264245911229541af89cc8447088c52942419062243c1af893a847f21d47c48a44847b0f1c03d4239804614bc0224237949e149c51c4231857626241ca88c88423082c48783891311082e1c983871259081e10381de83df127418f822a82e7178c2cf86e102e6321a0f5c59f1ba9073e24e85e9039d07862a08231194d049e2cf812683bb3bfc5998d79015d076e55b82410a4e2aba0ebc38d078a272411e89a483a712742a08c38824f075c6d6411b979a111455a40e78236049c06c80e700c609120e5c24b048903460a780d10485066e0a7819a839304240e240e58bd6055c070826b01ca153c2a8805c82b30c4c0ac41c786c227144858f3d139506e62f5813b1ede12b4017406795ee076c23a84fd00ce398c0f58fa504f21dda0dbc289050e023202cc3b700b106d653f8a8b0a82329c465856482a30d844678a4b0772290a01cc03902a102be057858e835b156464e842483470e1c36e40b18e161b5438486090e061a9c5d080b0831f01e4623418d89120ec20bccb19077637c20b4c429003105960e38395038e0e4c44d415f916a27044d789c71bb2372c0d687ee81230c2c14c8d6101220df401581a282b70a342c9415984e231020a8c8611325051628784f68287050c1ab83788287263c1ad8974827317744e54045843e13fc0228777027601ac09c4025924e009209dc02b02b1) (ReplayFast.packedGroup 6 0x17bc795841f0e06133c43c826f0d660ee2026c23115321c7c5e485af176100fe01f800704ae14c400d804d149a299c55289bb153e2a8c1c685970bae0b1a026c03f000e095c298801b009a2ad455b8a5701ca1494557404d807e001c12b85310036046c2998eb700aa2acc4e68a7502ee013202ac2b114a62724538859702e500fe010800704ae14c400d816706660ef41b486750c8a095c29882f90036046c01f8a67154a26ec55185970bae07ac02f83950732131c474403f84ae14c400d811b09222d4417c83bd04ae14c400d816703963b3c60783f700a600bc0738063029e090c0cb8187079a00fc1cc81ab0336154c54c808501322e4a026c5d702590096200859f0bca3e7c1ce87250e4e19ec36086df03e610e426b8c7100a90086012852f000e095c026801b004a016c01c829309ce092c24284011d9e01b41f68021047d01b627382930b2e001c12b801b1d6e00e4049822f00be07ac1ce85d71331016e5a881331a6e3b3a026c52d004900e60368244804b001c01c802504ae006c294825a807314d4012c039000e095c00d8025044e124428584e705223adc08d8597157a2e4411e8b5c80730094285821d0a62011401c810103ea17bc17184890e061c2c35986d50ad2080c10081ff077220da022c135044e088c087807b167e10244cc403d891208ea012c007004a00f4283813504ae00ec087826c807b0094003825700760b0a012c5310a0e00946b8870117be149c09a82210aa62d540538eb301d9009609a8507021e149c1354007800e14bc003804d004a000e27f815900050096003852f008a0094003803d0a5635c438186b300b6054c1b0811102a1016e44981c4808b0134003805b0a5e14ac022405b800e14bc003804d004a00f400d8249043e3c9c03e85db0a5617bc38187010cd61acc35e81c502a60c3475f81150656166c2cc852302490136003852f004a013402d8893007a139c030c59b0389016e20b83611eed0136003852f000e148c02d85eb03f601f401280070a5600f4026405b804a00f400d806f00fa016c026c01b0492176c2f78cb10e060c340a982bb0cd61acc75f403d8a5a001a001c13b00050096003803d004a056427f813b0a5e000e295815709fe0134030806b005e000c1ef8069850e160a012c007004a00f478d8291048209142cc806909ce021e242852b1d2a07aa034c291048a09042668f1b0abe14c474a823f0b3e178c2cc86e10dfa07ac38f8069190e182435c848d08fe26643e687d110ce078c2d9811305d6021a01ec03d004a016c4d889cf133227340148f1b15b2095201ec05b000e009474a8f1b007a023c054853503f902a65528a93093a2adc20085e50152149c08240a9954a2a4c24e84491875023e5528a93093a23e4047817c807b3a5478d80a912d62a8c52a8a91087a20042cc803c815302a44ad80b5149902a674a8f1b015a166429680a9016b16640b940ad8802148c4998ca103e232a475940a994aa295c0568a38804b001c012852f04e614ac11c8e95021e04d429681fd016a148c05440b591ee23e446c80ad8b3e02b2054c0a900920002054c33b0152127c1128960815307f405a8083015221b205ac0a91061021e6ec86d080df3be41d2808700dd009600383bd066600940b383690ce61a84297852b1d2a087c79382730a5a07f405a896d154a273c47c8ab714ee2a4c51685e508020fc47ae830515e6073c35b85430a8a15ec3548423088102d610f86fd0e261ae45ef80b5195e36b205acaa315223d7453a4025800e09cc02d852f004a023e29681fc804b04d4284810f08c22d3c0aa852d004a0fc4077405b8a56001a014c90f0b32273a012c9a514be21b47368a66800f00a4012805b000e079202dc029004a001c4e38363110a2ac402d8123187e1c045ef808e80b72ac454e8c3f0e061c0435986bd1f4e2aa42938a6f1eba149454540298052016c003802503ea17ac05a83111a8e0e64623859d0b1e3ea41f482f304b2006a05ac0251ae21c045ef802900b6001c0fa808f82b2055c07e812b023a08cc7d28d7904ea35ba02dc029004a016c2f583111b1e0a6c79980eb04f605ac01d405b804a35c438586d50052001c02d801b049a03f40a380e1075604641e681f91d61016e29a80290bd6009402d84ab0a4e006c12e85d101720c4421682d880b700946b88705000e0b9401485eb0ba607ec0e2805b00360bdc126836301fa0384180405b805217ac0fd805b02b2038407e405b800e0b9401281c51ae21c2c36a87030d8e1acc2988fa90a1a057c15d8135034e0d8c59d88811036064c42a4029804a016c292850308c2149c00d84910b0200a202dc007004a176c2f7870b0daa1c0435e87030d66154c02d8f11024a14c4281856308f604f45e38407081a3e44205844f016a14d4047413d87f610441d4412594e629947d38a6a8233268c1b1886a804b00940038ab4804b001c01289ce821b166c0d940798b36120c1314025804a046403c407b8a1a01ea03cc079000e25b41c984ab0bd6149c6fd81fd0622097c0924079800e2a940868a931af61ca403c81de82331494012410d8bae25b45528393023607f41314025800e00944e7407b847e089c10e810f026a3a3403d8b3e820b3d8453b4025800e009478d85d712da2abc29e8105021a14d408c410d94ae1b740658de50e4a)))) (q (q (ReplayFast.packedGroup 6 0x26bc29389a3121a148c4e3802f0a52043445a402f8a520b9200cc019049e09840cf842d005d003e24f800e817b14c400d82570a6614c41728153027232c205dc003069902e6001814c816f17bc00185e1106502b6546800313de0d5c01189aa814f14b400d408d939e0e1c516404d8006008c764400584ae160c002804c80cf3a5c4e7404d889a0af2002c0670b1e000c12b858307ea0bec14482f505f2358c74d853500462ff40028527016e030414b852d005e08a404680f700990236281850d1f66042c0a68ec901b60664244800680cf095c12c4047808e000c011822c808f019c69f808d1456019c1d38046811b2adc053808d11ee0e2c0018a070bce0e8405680b5990e17cc2ce8681086a1642056c08d11ee000c503859714ea149c55681030a5a2aca053c5d700462732046c08d00ce000c50383551b02222203cc5e707423c92033c003140e029c05a8ab300ce25ac55b8599015a29d42438037139a0c0c2eb896b11ee29d404183971bea1c641f6866d06aa222403c8aa30662042c7608326815b14c4033c08d014e0a9c54888f7016a2acc4b5839700ce043453a4067814e23dc05a8ab312d60e5c0018a070bce149c55680ad0a7a354c393841d00cd02d62918aad0a5a29d44b580a711ee166c01b89cd0bae0e5c0018a070a562a4415380b38e3202b6181866d0d6a02a61938ebd1fa5029e2978533152225ac01b89cd0726175c29a8a750b362acc0018a07156e373436585e7013e14a4556409f8a7a3ab404cc3bb0e3d023e14682770a31023601b89cc802f122405f80170dde05d434d841a8117000c1aa89f2810f000c7644085917e04544f9407d8006050c4dd8f5713f101ee287855280df0a54487406d853a2f8445b406382c62d4417c82570a6609f202dc4d5066e329a02cce9b0532351400c8131174e0312009cf8d0532160c1ec8013018d008617c82570041015606e8eea809f008c026c003109100b61ca8305032600b4079841d02b60dd2025c2f9084101162eb83950dc100e677d85b4805b04540c981411d4634f2012c6dd0dfa1bb435580a4801f1c0c38086c717be05e2001cdc70046000a003c53d18663762001c00f000e012c003802d00060bf4007802500720a4a012c4ff042a009201cc007005a000c17e804509ce165c01c85670c1214ac74a80630dc1000e003800f00960134007802d00060a4c022804d005a139c2cb80391d6e021a022c007008a003a026c00f005a001c02a805a805b001c007802d0097095c00d80458396012a016c00f000e095c02280b300b200b40ab8ecf00da3e34027852901f603040268ef311e202ba036c04f016614dc2558ef30a3602ba02cc15900973b3c74d816e808b001c007802d008a095c2f584910522088c273811b0b2e02f474a823f0a1a3e5c5cd81d916a60c944cc884503463eb47b181d6808b001c007802d04ae358c2868535008900b62f58b5100aa01640ab8159005a3ea4767804f00960ffc05d84ad015e13e202cc05505f2095c5a88491023604a41388059041a022429480bd0a1a06e419f80ea80b30164087850d026a2d4a02cc257017901565a8808b00b2056402a405996a2022c12b812904e201560b78ece809b08cc02c402582b2055c3bb818900d603340ee4021811a006a007c021000e095c012801b0a62003c6c4810103963b3c74d83ed07ea00bc2f7814f0e061c2438085270d661b4c35e804d03520404026832d1d8a167c1cc834904ca16242e284b7134d013660f809f1f4e39fa012c007001e00942958ecf07da2a945498ab7080217a45798523089100960038ecf0042003c6c48257004a26ec5518a4d02e6165c533806f14423e7c1ce87250cf610e41468f98804b001c010800f1b12018c76783ed009a3a540b3833300aa165c03689a51472297c53a849d004a09fc50b406d9f2a3b3c1f68e9504ae059c036806f00f62a444e68a551456307c1ce83050d6218145ef86790c4a045a03dc2571d9e01bc1f6833300f6307c3588bdf1d66150c11b8527144e00944e1407b948a26c40128a1c80df05a41ec406d8a4e3c22031c27f007d015638c87130dc21ad45ef8609183e2a440938a44809b14ac007403f84f23b6c4c4400f800e095c01f800f009a2a9453f8aa11372006c61f85350e06239c359805503610136026800f007e140c00380211ae21c045ef87030d66095c00d81cb1d9e3a6c1f683f5005e053c03184b7097a126c085852703160f640db828101a1018e12b801b14fa167c293812e809b003c01f8503000e095c54089bb153e1224026849114ce2e6c2cb83f1064a0c84077404d953e1224551823b0a4e2a62007c03f0a06001c12b800f0036124408d804d14ee2a4c55a8ab71f2e10047c88bc0809b140c12b801b023612442308ecf17820fb4200804c80ab0fb4767400f801e001c7ca803f1d9e0fb402a85ef0e061c0438586b317be1b5460f8f1f05f206d202ac00f007e00840b38a93139e201c4058ab503a62ada007c0071d9e0fb47ca803f001e01342f787030d66307c5448541042d01365488d5f1565003e00382571d9e0fb4230803f0a0600842cf804d0a6a149c1ec800f1ae23b14795841f0e060b7c6f0828f05a1003e2a98f950a062a640078bc70e4a1f6c0aa404d9d9e3e5474a83bd05f22d4429a8b950b0a112c29381ad009a) (q (ReplayFast.packedGroup 6 0x16408b80c700120e1c2cb85d7000601e4429405980b221b444585970006214c06380090bae01d42978523103a14ac441839510ea043c0594075911601644368597018e00242eb888700ee20740b080450dda197435480c7001220741ca805910da222c2cb80bb00ea20c40458249081e0a0c157407780b2221c00188530bce222c4368597018e00242eb8f8d10620e4c07886cb0a52220c04f853310e901d62cb858307da029202cc88b0a5a221c02c88310b32031c00483930a4e031c00485d711161b743928ef71d66011a038c5d50be500664d288b70106243a005c00300e20064005836100461dd2038c00b06b6006600c80710bde002a039c52b007501c62ed800a8033006403880370006002c3c883570f5101c600580eb00e21c0c363807300ee01d43b38d3d0ec60244298875e812301dc03987030d8e34f43b186a7174214ac3b540758e061a9c293875f1742148c3b5407180ea008c03840758b320e4c00587050ba61c62038c5990e061a9c32d807700e201d40488249055e0e5c3a6852f01e6352c08c40918e061b1c005807300ee006c00a87831a7a149c3c440198032002c00183570f35003618e8016801702dc006800b06a61f42028c023002d0066011877a801701443b7800b0a5a1f5c2cd80190eb60e5c03980770a4614ac3f987e11a7a17545f440518032002c29587e100a219fc05087b90a5a148c3ad807300ee01c43f98d3d0d9a19040e080910f29028600c875b001601cc038807506d60e2c73a837306ea1e541cc83070f5a148c68f8c3101f20f3c15a82b316390146005807300ee1b2c69e85230fe50066297800b801600360118794801701dc03980190fe604943f08d3d0d961ca409380c50e9201443dc81290fda048c3d685e70bee1674364849f038604ac6a2800d00161dbc050857f0dcd028605180a100e60e4c2d380108257006403980770fe604943f08d3d0d961ca40938eb3101504a63ff8019024e01dc03987f3024a1f8469e86c90d821ad460f8517082207c2028c07700e600643f981250fc234f436686811cea0142093c0190ffe14f43f9412580321ffc06287491bbe1e542eb87f300e601dc6ab853d0d9a1b2c36286810e5239d43dc85330eb60e5438980030f5a179c2fb859d1a8a1dbc2cd85310fad046629a877e818b00dc00b4019803214a43ad40b780061eb200cc01900a300dc3ca401980e601c400c80b71cfa014205bc76f0b36149c3eb40198032014629287e0803301cc03881c10c7619e473a87b902d20062025c023005d005e025835506ba005a025c04b00a20d8c023404b800601441b181671412178c027804b016e16641c985d70b3e0462028c00312f6049401d800300a222940b3801701ba23ec01783970b3230fc3818ad9018904960018051114a005c2ee85ef005e1c2c36a818c80a3059c0278003002e03d447d802f12f616647628f5b0732122410c80508233321c36e84dc81db0e24076411790ae000c08b884680ff0e4c03f411786ae008c00441118a7a17f2086c3a11e9900666e38018820b000c1c041018006277a017c02f139d03f6001819881f7165c7b6404185d2165c02040f78b220a3415540f584ae14d400d40eb84ae03aa01dc0db01e6272407a8257007503d600280f281b7000c06d40f3939201460018ebb00a225e41ae883f042603cc4e389c50b063b141428e8081e703cc028c8b100a2242407f89c681e703cc29a899e81e710c42c0801a81e3175c1c980ed8b321bf2075c0050035006600c801281cf008c05c40d3872e01fa068ca290046000c4c1835713a5033612988e8816f000c1234009801214ac42288431ae21c142e98009016e14d41fc880f1d9e034205bc0b7108502fe2cb83be801321142ed883b017e20e4421859707e203340048185039216746a280d2817f211429680be81a305b440f40bf9086176c41f8c230a7a149c41e40b7907e20e406880bf0dde1c1405b40d1907216742cb85d3019a203c05b87031fb220d46a281c8819b02dc3848609107212142cb801b0b720344066883681a30bb412b881e819b06ac39983bd0a5e20fc05880b6810b02144bf40bd80060822045c86d1042207200bc0170a5a008c00b89cf01ce011c2cf8029139212242d886f50daa02f200bc02301a203344e489cf0906000c0b3802301ce091c2cd897f0bce011c2cf82bf002e14f41f889c30a4a022a066c167009e000c01180e7048e03442cd8133139e011c242805f0732086406640e782ce037205ec3b10a6a02f2072c2a9064d035e2f28541093a1754776822b04c61bf438f8c8903aa035c361845905a603c426a40e18a5a21b206ec04f0097000c025408b811626c2066c003048e02f404a80d101060332068c0031e1a2692066c52b021e0d0a063c037009d03162958972817b02f41aa835d004622da05ec003117e0d8c01188a4814f1b2433e82dc805f02f44d7802f1382029c06289c6814f174c01789c1018e24340538987000625f41eb852f116a03d42968152818b176c06240c7805e02f476783ed139630fc30581e6814f029c05dc2570025029e05380bd135e00bc4e0800312fa14bc2f080c5138d029e48685d3116a031c001814d0176378c29680a705d2268c124814a818f000c4be85e1017a271c01789c1135e031600785ee805f149c00d8257017a) (ReplayFast.packedGroup 6 0x3a5401486dd0e4a05da014c02f0b2e04d4002802882f3121c09a410382ea179c0818535026a121c7c68121074205fa081c0b10176040c090404f809e17da0bbc121021a05d6001811882e708d415641718bae006455d40ef8b060fb4077416f81da0c9a0b5c057019d03b6182830301d905a677480d682cf04ac09d810301ed00260048b8280af002402b40198012006208fc009023d023e004808e810b0024042402d801200b2046c0090119033600480cc80df002403740678012019a023c009008d00fe004803e805300240144165801208420b1c009052901b6004806c82c30024118415f80123a5a08dc0090235057600481fc821f0024087409d801202720adc0091f4105660048c5682af002478d415580123c620a9c0091d7105460048eb6829f00243f1414d80121f320a5c0091501051e0048aa4828700244dd41418012294a09fc00914ad04f60048a5e827700244f441398012251a09ac009134904ce0048a668263002451c412f801229da096c00914e104ae00488d88253002447a4127801223e2092c009133104860048988823300244bf4117801226c2089c00913c9044600489f2821300244a84105801225b207fc00912cd03f6004893a81f7002455a40f98012281207bc009142d03d6004892c81e7002451640ed80122752075c00914390386004891c81bb002450440d78012234206ac0091191034e004895a819f002448740b1801222da055c00911d1029600488be81470024471407f80122a4a03ec0090bce175c64383991bd602aa03cc0dd0013000c004405780063c2a00dc5d7071a1c4a00bc02300f900560898006801f0fc407d40098046005400480b9004a12142cb8f5b02090026011800f002a006c12b852f00120a146f14009802e0024084835703a2071200ac52d001f008c02b800f0bc20d5c01d80151846019629e8076802b008c00783570076015c244801b04ae054c7ad80a4801f015c011800f0036095c0e881c500fe12240e28c211eb614f40108529035e0292007c0150046019406d804d001e35c2032c01500ae01e412b8ecf02c60a5c29382f9019e35c41f6802105161c0c38480650d661a7472680a3083501e600a8057004635c403c8599122a2464007c00f00ed01e60e2807900ff00ec1c9891880f335c438486090912085c2d8853d00c316745648020802b14c400a825700ae008c0e8806080eb14940104061802a095c00b85d31ae20714382826700c225c447d803b0ee2034c05840618a6606ba02bc023005e0d5c2ed85ef0e06015c767891b0726018429881d11e85018638283571406174c4f8807f001e01dc4f340578bb617bc38186b3005e0d5c50183ed00c227c402b84bd0362008419188bd038a03d429381d080c300bc1ab807507f214cc48d89e705ca018203bc5270041015e6178e4d083a1ac42c78bdf06b1013e29e803d8a520082012c02301790086012800300ae013c0118977007a008448b839301fe27fa027c023007a0d5c010890713821664297803b09123d6c4df40258046013c01e8f8d00ee29b40128597155d00964e18a27070e0684027807714da3b3c1f68025155d013e01e852f155e25840278a27071201dc06a8a6d1556121c03c8a4f01ae00dc0d0407995562abc4b0807714da00f403c85d50a662a1a06ec0510059013e557896100ee03545368485009e06844e1839301af07ac023404f807a0c2c01b804e81930c2c02740ab86aa00b203bc535007b00f402bc02301f900f6001803d008e02ac53680570a5a2aaa02bc077007a015c4b085990046068406482c6815700f402b8961004601dc0d080c90b321b843048567008d015e0028257024100f603b83bd0bb6035c14f80e101ba03ac1ab88bb13da095c0b182f91b1204544fe8bd513f61a646e18ec5007a0a2c4fa849b073214e403480ab191605ec5fd818100ad03ae01180d701ba01dc4bb825702c60be44df8bd51d8a0a2c1cc80690156322c0bd845081c301d406bc0770bb6032406b83571ea2245a06bc023019203fc4834077955e01dc01189c08193008c064839502ca03ac4e140c991de000c45d8357115d013e60b804e818f0eec08840c58b3e3d7a05bc31705cd004629d8011027e08aa02bcb37168a2d1c5a98b55058a015a059c597019102ae14483cc814f0a142c140a58076272c0018391014a0f0c29489bf0a7a308a052c0030722242c7a889ca8147122405640a1894e0faa005c00b01ad015e00580568123002c055408f82e2061c016408b8cf21b140c9808f1a8101e62438599071e073437080330b3a197412480f680ef000c79a407584ae005202cc5e7196d00b6063800900b2045c03b824900ea01e408781410cda207443a83871116175c01687191106165c293886c80f301dc1248075103a031c0048059022e222c2eb853110da0374418808b0a56221c07680310d560a3413b8d4a80ef01dc44380dd00f2160c1f68075018e002402c8117070e222c2eb809107f221b40458f3e812301dc443858307da01d440e80c70012016408b8387060a21d408780910a46220a048c1931fa61ad405340799116165c07040778b060fb403a80c70012016408b83871116175c019886d1ac621d408780ef01ba1664418407580ea14d44364033890e165c2c183ed00660eec6ea40758a52220c445852f110e))) (q (q (ReplayFast.packedGroup 6 0x26003802700060374181800100fe057c18e806d001200d62eb87190cda0c9c12480ee8013000c00380dd0bce03ec000807f004e057c01a849f0a7a2b5407184b8800f000c013800700ae009c18e800700da05a401985990bae1b84304811305da166400440338b32175c18e806d0dc218243898bdf01e21aac31f87190cda0004181835306aa05340ac804d064e00cc218800905d60a9402381bf1d66024402f4033863a02fc05e4009808e167c2d940078012009c18e806d0bae0004003859901e21c4c38c86b917be19b40198041064e01442e18303005a00e438f8c870a7a0e646f580f88083166418e806d0492160c1f68fd3008e167c759853d015a01f408840338206001c013831d00da16642eb807702360102003c009004e0c74036800101c20c0c0038103006a00e4019403580ee0572019c0ff01c2179c18e806d0bae1b8464386090065001e08485d7000e1bf438c86b90cda02a2003c10902ba14b407f8197000d0026013831d00da00040b18001008a00242cc831d010a175c2f386e10c1200d401cc59f008d00d664380338732122401c40278046037c06d8001016201b401480cf1d2a1bf436a8027007607fc01681230232179c01a80330ac500d60148e950dc218243898bdf03f200bc2b0853d020e00a401a85f8820f00bc0148e9500c200c409a4027800201b406d8103008a00a474a87190d6a045c7e9852d004d037e0008e95030201b401d802900023a5437e86d503da00ba06dc0011d2a049400c8539022e01b40148ad901271c940ba403380761224017402b821e0292000c02b000216040834001825600cc00085828067008c2958531023604bc09a85d7072a00cc0ae804183d6011a019c52b0a6204b403a85330006024c0b34001825604e406f802b004614c42958033005e000476981048003046c248808300020c94591403387da008c29585310236165c019803b0bae0e5406d8d7505d20af2019c0230a6614ac298811b092200cc00782bd0bae0e54020403380da05c4019412b804601d4299852b0a62046c00180b10256029409381290bae165c29e85e7184e00cc2ce81611a8a01b206fc5830a6614c400183fd1bda069469b80df07a6024c62441398046011c001852b0a62046c2998151013e017a083c33100f1017e05c81eb00be175c09c402b898a1324298852b0b0638042488f4f050e010c0a2802b020d05162988075028a30342028148821b0c7405c40e986de007c08640318dc200cc3548249081e0a0c01840db830e04b2064c0d5022a03aa04fc0b9007f165c05e40258a6a009401f408781ee165c0794025804a008c2cb80b8807f008c299852f007a027c01f80c91d2a021c07480da819705e401d40c9804614d405e409f804614bc0cc803c807f0054011803e809f175429e80ca802b013c29785330029013e0278f8d0191013e001803d0a66013c2ea80c7031604fc08985990bce1c4c362809f0a5e05020c5c0c70336166402580c70336000c2cc818a8337000c0cf819b01b9067e299804f0baa1b8430480c7033b0314023419b86a6012a064c0c902ad027637e86cb0139066629e80da82f305e4017413982320e7c09240c78a5e3e3407f80c70a6a120c09c419781fe122408240c79f1a031c29a8138818f3e3401e8533021203fc059c53d07e23da204ec5bf013d013e297804d002b3e340018535009e008c74a803d02ba065c00a810900fe04f408883930a7a179c0598cb31e4900560cb85351f1a000c02780231d2a00f40638393013a038400a85e7005a084c1e8839902fd031e01e8f8d02ba1bf435c86cb1eb200b410983d10732031c75641978a6a3e340ae8003009e008c74a80fb01fe03e41c983550e2600b45ef821307a2063e1cc818d9b5a011a027c03d0a6a008c08b849f007614f40178135090e000c08c85e71ce63b7436b841d17be163c2ce804e831304140178393190d05ce3628bdf01f6051c0c4841d0b1e16740ef411f893a12ea087c0e1010604ea022c0230a5614bc0878deb0732019c6c48003010a0114037818d00da3a542f386e1190e1aa42ce8181022a14b4095848507e21e2c21d40458a5614bc011810f1b1201bc0c681170146063c022860900ce0ba40368e950a5a04f408f84850b6a16740b9418f804614ac2978de3021d06362cc806683170d4c06e418981f62f4c0a341879bee03fa0c2c46b1c8d05f60be858e8303003c2968135019e02c401784851bee14ac013c13507e2045a00cc00f019e01b40148181003200bc1768713055a2f7c14680030232009c76541818a5a003c0368029007606040c287130d8a01dc6e58531022d0616058803b001e033c0368029026a3c8c0dd4181830201dc01d800f019e02c40148bab0e4a14f40bace7702e9060600780cf016200ec1008029175601b437086a90db2064409a80190302120c6024181807600a40c280a1004210740c041858076003c03680291dda050a0c0c483087d0086290802082fb10ac010417b885a00820bbc51b0041040e2918020814312ac010407387ee0282007c0bb001e01cc294816080e7003c2918005026a01cc08b80290076040c0d980b0820714a400740738a4a003e010800f005e040c039400f804200bc081803b001e14bc0b0400f805e045c0028135005235dc35481770b3a163c20e800e82ef) (ReplayFast.packedGroup 6 0x342958140801b166c018400b800a01d4002800b0a620572005c00b0006055c0028001008e178c00685d700361b843628609033a051c7728543013100360028001028600bc2a18eb3184a0312005c00302ae001400080d3019e179425085430bae1c7c1dd8bea801314cc0024003800a14c400140078a620012001c0050a56000c08d8491000a0004003840b008e008c00482e905f20bfc0ae8533012a01b40b8800d00be35d4082812f0106049a004c005000217b408d8491000e102c6e38079008e008c00480c30182002c109806300920bc40ae806d02e22f54006840100be2e940158339066a2de45d983db10ba18c2006c005000207ac0a3400b800e01e41e684370182030c00280010bda0bc465283770536174406c805310ba01ac0474009800a001c6e38009079a333403a81950b1d0026002800700f2086c107805d00ea065408e4007800a001c039800500021182003c3e11d9e0014299852b00120004213817b00f60554203801d008e025c08d8bc3000e2cb2004c4270921001e20080cc800b008c005800d0032005c00680230012001c0a18117000a003c022822a801f00240a185e5022e3a54002803b002a1b742a0826301621c942fb80cb00220182003c00b000e0036005802302ca00240908e95000a000c08c85e7074202d2005c017001200dc00740098016004c00680f5002e0be4004801f01aa032418e81610bae001401486dd0be6092439286411da602040df81f9031e0f32006c0bb0016007c2eb831d000a01b400387f70041002e0058249004e0a7c0038393001203c435c800d003e160c1f681b1183e02aa006c0250bae0024002800c8017009c14f8007072600942eb8009000a002c006c0ad0296362c023400b803e0a7c0138007005a02ac24e802502520e4c2eb8009000a03c436e800d0d861c942f2854100b6002a016c3930bae002408a80f102da1ae43368ebe8053004c00f80c90bae001438c866d000605ba013c013004a0344004801f07260c740028057002603ac01280d100120e4c0028489009e01da012c01700a2000c18e801f00da005c0228013004e03d40038024804f0c7400f806d002e004c2eb8005004e053c0758111000e0d540a5802d1bd60b6c03e839901361674750817c804f001418e801f00da175c38c86b50cda005c0228027000e040c07680a8804f005c002831d003e01b42eb86e10d52009c0228009045614b405f8132804f0c7400f806d002e0114009800501460354003822b0155009600281090456034a009c5d7000a0e1c38986790dba1c9400980030051004e001801f004a0e1c00280a50bce0e840094025860a001408a83870069008600f831d021201bc6c380d2803f002400b802105fa3e3401280d101d614d407b801f016600f2012c0210bae0e1c00b82fd0012001429a825716a202242c18085100a0d12010c52f004a175c0048005063a00540b287130cf21b743928003004e1224010802981d20442013c0e901f1008618e801502ca001401040258012001418e801502ca03ac06884890043013c01e401f81a2121c07b4019802a01b2004c009004600bc04683950726031c09340098012006429a807f0baa001437e86b9003e051c6c3810b186a019a00fc0190176001a00cc00901e601fc00f8127003203ec2ea80050e261b140c18076803f14d400440198a5a00260018017000a008c03f802f0032014407d82f90baa17cc34080dd0606179c004801f017603ca00fc36f051a0adc15c83d5007a015200cc07f025e175400286fd0d72008c01783f1003203cc00180dd0bce17cc34083a106de007c0c44019802a001c0938039028d005e0738003004e0094002801902a6013406b831d02b2008407e8113045600cc00b4027804a0064002802102a6175c18e86dd0dda06740b540218032175c002802502a602ec36e87250006056c0c64019804e009401080190046049200cc0230baa009400c8539000a04dc0494021804602c2009c5d700e2321c340859d046a10e2002c01301ce00140ae8003002617c403f80dd0046179c0148ecf017601441f68087023601041d0802102fe00f40934039822a047a010c305036207dc3588003049219e406e82f91fc20dba002c0130096004c08680130a6a049c03f80210be200dc0148067000a001c08280f3060a01dc24f8193011618ec33480e5037900862968077002603ec0a3853b00fe140c01083ed00d21184023804308020a840c28bc68043051c60f81730d61004e032803f0abe165c048813d002614f476783ed02363da2009c0651d9e019412b80390b2e0244053813300ca02740098021004635645a8809e8043021c05085970be2163c0108c97007a064469780591ada04ea053c597012204f401f849d0a82029c1f684b7040e1acc2d58d5c814f3b3c032409d82ee02ba048c00500cb011c2cc803f0abe05740cb8065047500fe0488005012200fc0288040812316640ae852d01fd00fe01f8023005100fe01f852d020100fe18e803e810b046c6ea405f8922046c2008b2680a702dc029405781ee048406a85d7006101466c48078808303ec2cb812c800f005400340278046045a004c49f013a2f9a003c007004e0c7405c8003000e0374000807f004e057c18e806d0bae0024081852d02ba0d5437e802d0d72378c7e983ed014d)) (q (ReplayFast.packedGroup 1 0xc03a815500f62f22001c003000a130c2c1400384ae008c001800b0012001c09840098016000c0ab80fd001a002406b400d800604fc09285d7000a) (ReplayFast.packedGroup 0 0x2852b000e001400084910236))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24441 : (runProg 6 (evenMask 217) (s24441,get4 s24441 0) p24441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h84 h94 h100 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s24441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4701 u115 115) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5486 u124 124),Z774,Z774⟩,(R u36 Z1773 36),Z3318⟩,⟨⟨Z247,(R Z4880 u120 120),Z247,Z247⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5759 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2038,Z3596⟩,⟨⟨(R u65 Z427 65),Z5197,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),Z6887,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2281,Z3858⟩,⟨⟨Z583,Z5327,Z583,Z583⟩,⟨(R (R Z1497 u94 94) u125 125),Z7286,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u116 (R u114 Z2602 114) 116),Z4274⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,(R Z5557 u124 124),Z804,Z804⟩,(R Z1894 u53 53),Z3388⟩,⟨⟨(R u7 Z309 7),(R Z4934 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R (R Z5808 u115 115) u120 120),Z1077,Z1077⟩,(R u57 Z2095 57),Z3663⟩,⟨⟨Z478,Z5224,Z478,Z478⟩,⟨(R u28 Z1299 28),Z6939,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2347 u125 125),Z3880⟩,⟨⟨Z646,(R Z5368 u115 115),Z646,Z646⟩,⟨(R u63 Z1566 63),Z7599,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2833 63),Z4338⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4794 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z5612 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1949 u46 46),Z3458⟩,⟨⟨(R u71 Z331 71),Z4966,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z6715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2171,Z3719⟩,⟨⟨Z500,Z5260,Z500,Z500⟩,⟨Z1384,Z7102,Z1384,Z1384⟩,(R u63 Z2407 63),Z4022⟩,⟨⟨Z679,(R Z5394 u120 120),Z679,Z679⟩,⟨(R u28 Z1612 28),(R Z7823 u44 44),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u57 Z2940 57),Z4438⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z909 114),Z5718,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u7 Z1995 7),Z3546⟩,⟨⟨(R u71 Z365 71),(R Z5018 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z6788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2224,Z3769⟩,⟨⟨Z543,(R Z5290 u124 124),Z543,Z543⟩,⟨(R u28 Z1407 28),Z7201,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2463,Z4214⟩,⟨⟨(R u7 Z723 7),(R Z5438 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1692 65),(R u57 Z3022 57),(R Z4583 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4722 u120 120) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R (R Z5506 u120 120) u124 124),Z783,Z783⟩,(R (R Z1814 u100 100) u115 115),Z3335⟩,⟨⟨Z290,(R (R Z4896 u115 115) u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5769 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u36 Z2047 36),Z3619⟩,⟨⟨Z436,Z5201,Z436,Z436⟩,⟨(R u121 Z1265 121),Z6892,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2292 u100 100) u124 124),Z3862⟩,⟨⟨(R Z595 u92 92),(R Z5338 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1509 62),(R Z7366 u44 44),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2635 u52 52),Z4283⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R Z5570 u124 124),Z808,Z808⟩,(R u117 Z1905 117),Z3424⟩,⟨⟨(R u7 Z316 7),Z4939,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1095,(R Z5820 u120 120),Z1095,Z1095⟩,(R u121 Z2119 121),Z3675⟩,⟨⟨Z482,(R Z5230 u115 115),Z482,Z482⟩,⟨Z1322,(R Z7018 u44 44),Z1322,Z1322⟩,(R u126 (R u110 Z2384 110) 126),Z3885⟩,⟨⟨Z651,Z5374,Z651,Z651⟩,⟨Z1582,Z7626,Z1582,Z1582⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5620 u115 115),Z864,Z864⟩,Z1957,Z3498⟩,⟨⟨(R u7 Z335 7),(R Z4977 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z6732,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u110 Z2180 110),Z3737⟩,⟨⟨Z517,Z5268,Z517,Z517⟩,⟨(R Z1388 u92 92),Z7145,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2423,(R Z4043 u124 124)⟩,⟨⟨(R u110 Z693 110),(R Z5401 u124 124),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R Z1630 u64 64),(R Z7843 u44 44),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R u57 Z2948 57) u61 61),(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4852,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z940 u20 20),Z5725,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2010 71),Z3563⟩,⟨⟨(R u71 Z369 71),(R Z5027 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z6852 u44 44),Z1182,Z1182⟩,Z2233,Z3823⟩,⟨⟨(R u28 Z549 28),(R (R Z5304 u115 115) u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z7223 u44 44),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4226⟩,⟨⟨(R u71 Z739 71),(R Z5462 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u65 Z1703 65),(R u57 Z3032 57),(R Z4610 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4736,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,Z5533,Z794,Z794⟩,(R u36 Z1819 36),Z3355⟩,⟨⟨Z295,Z4923,Z295,Z295⟩,⟨(R Z1046 u53 53),(R (R Z5781 u115 115) u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R Z2077 u100 100) u120 120),Z3645⟩,⟨⟨Z453,Z5208,Z453,Z453⟩,⟨(R u121 Z1274 121),Z6896,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2310,Z3868⟩,⟨⟨Z599,Z5344,Z599,Z599⟩,⟨(R u62 Z1516 62),(R Z7479 u44 44),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4782 u124 124),Z35,Z35⟩,⟨(R u1 Z814 1),Z5599,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,Z3430⟩,⟨⟨(R u71 Z320 71),Z4945,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1102,(R (R Z5844 u115 115) u120 120),Z1102,Z1102⟩,(R u121 Z2128 121),Z3707⟩,⟨⟨Z487,Z5237,Z487,Z487⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7038,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 (R u110 Z2391 110) 126),Z3982⟩,⟨⟨Z657,(R Z5380 u124 124),Z657,Z657⟩,⟨Z1600,(R Z7727 u44 44),Z1600,Z1600⟩,(R (R Z2899 u52 52) u64 64),Z4382⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4810 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z899 114),(R Z5635 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,Z1977,Z3505⟩,⟨⟨(R u7 Z340 7),(R Z4989 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z6743,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2207,Z3754⟩,⟨⟨Z523,(R Z5275 u124 124),Z523,Z523⟩,⟨(R Z1392 u92 92),Z7155,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2440,Z4070⟩,⟨⟨(R u7 Z707 7),Z5421,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4863 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5736 u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2018 71),Z3581⟩,⟨⟨(R u1 Z389 1),(R Z5037 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z6865 u44 44),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2237,Z3829⟩,⟨⟨(R u28 Z558 28),Z5316,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1470 u61 61),Z7257,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2489,Z4253⟩,⟨⟨(R u71 Z746 71),(R Z5470 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u36 Z1723 36),(R u62 Z3192 62),(R Z4642 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4746 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z5544,Z800,Z800⟩,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3382⟩,⟨⟨(R u7 Z304 7),Z4928,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),(R Z5794 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2082 u100 100) u120 120),Z3653⟩,⟨⟨Z469,Z5215,Z469,Z469⟩,⟨(R u121 Z1280 121),Z6910,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2320 u46 46) u61 61),Z3876⟩,⟨⟨Z631,(R Z5350 u124 124),Z631,Z631⟩,⟨Z1553,(R Z7548 u44 44),Z1553,Z1553⟩,(R u62 Z2787 62),Z4318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4788,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R Z5606 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,Z1937,Z3449⟩,⟨⟨(R u71 Z327 71),Z4952,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6029,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2159 u44 44) u46 46),Z3713⟩,⟨⟨Z491,(R Z5244 u120 120),Z491,Z491⟩,⟨(R u28 Z1349 28),Z7061,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2401,Z3998⟩,⟨⟨(R Z675 u46 46),(R Z5387 u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1604 u127 127),(R Z7787 u44 44),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2904 u52 52) u64 64),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),Z5708,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1987 7),Z3524⟩,⟨⟨(R u7 Z344 7),(R Z5010 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z6757,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2219,Z3759⟩,⟨⟨Z535,(R Z5282 u120 120),Z535,Z535⟩,⟨(R u28 Z1400 28),Z7181,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R Z2451 u127 127),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z716 7),Z5433,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1663 1),Z3018,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4869,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z999 84),Z5753,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2023 71),Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5054 u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z6878 u44 44),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2241,Z3835⟩,⟨⟨Z576,Z5320,Z576,Z576⟩,⟨Z1485,Z7273,Z1485,Z1485⟩,(R Z2505 u128 128),Z4262⟩,⟨⟨Z758,(R Z5479 u124 124),Z758,Z758⟩,(R u114 Z1755 114),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4662 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4702 u115 115) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z5491 u120 120),Z777,Z777⟩,Z1791,Z3322⟩,⟨⟨Z267,(R Z4881 u124 124),Z267,Z267⟩,⟨(R u84 Z1008 84),Z5761,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u36 Z2041 36),Z3606⟩,⟨⟨(R u65 Z428 65),Z5198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z6888,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2289 u100 100) u124 124),Z3859⟩,⟨⟨Z585,Z5333,Z585,Z585⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7287 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z4275⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z5559,Z805,Z805⟩,(R Z1897 u53 53),Z3390⟩,⟨⟨(R u7 Z310 7),(R Z4935 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R (R Z5809 u115 115) u124 124),Z1082,Z1082⟩,(R u121 Z2112 121),Z3665⟩,⟨⟨Z479,Z5225,Z479,Z479⟩,⟨(R u28 Z1300 28),Z6954,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u126 (R u110 Z2377 110) 126),Z3881⟩,⟨⟨Z647,(R Z5370 u120 120),Z647,Z647⟩,⟨Z1574,(R Z7601 u44 44),Z1574,Z1574⟩,(R u63 Z2842 63),Z4342⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4796 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z5614 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1950 u46 46),Z3469⟩,⟨⟨(R u71 Z332 71),Z4969,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z6716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u110 Z2173 110),Z3722⟩,⟨⟨Z503,Z5261,Z503,Z503⟩,⟨Z1385,Z7106,Z1385,Z1385⟩,(R u63 Z2413 63),(R Z4030 u115 115)⟩,⟨⟨Z680,(R Z5395 u124 124),Z680,Z680⟩,⟨Z1614,Z7824,Z1614,Z1614⟩,(R u57 Z2941 57),Z4441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4833 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z910 114),(R Z5720 u115 115),(R u114 Z910 114),(R u114 Z910 114)⟩,(R u7 Z1996 7),Z3547⟩,⟨⟨(R u71 Z366 71),(R Z5019 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z6789 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2225,Z3787⟩,⟨⟨Z544,(R Z5293 u115 115),Z544,Z544⟩,⟨(R u28 Z1410 28),Z7208,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4215⟩,⟨⟨(R u7 Z725 7),(R Z5440 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1694 65),(R u63 (R u57 Z3029 57) 63),(R Z4584 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4723 u120 120) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z784,Z5511,Z784,Z784⟩,(R (R Z1815 u100 100) u115 115),Z3337⟩,⟨⟨Z292,(R (R Z4901 u120 120) u124 124),Z292,Z292⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5771 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u36 Z2048 36),Z3620⟩,⟨⟨Z440,(R Z5203 u115 115),Z440,Z440⟩,⟨(R u121 Z1268 121),Z6893,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2293 u100 100) u124 124),Z3863⟩,⟨⟨(R Z596 u92 92),Z5341,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),(R Z7392 u44 44),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2638 u52 52),Z4286⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4777,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R (R Z5579 u115 115) u124 124),Z809,Z809⟩,(R u117 Z1911 117),Z3425⟩,⟨⟨(R u7 Z317 7),Z4941,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1098,(R Z5821 u124 124),Z1098,Z1098⟩,(R u121 Z2121 121),Z3677⟩,⟨⟨Z483,(R Z5232 u120 120),Z483,Z483⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7027 u44 44),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u126 (R u110 Z2386 110) 126),Z3911⟩,⟨⟨Z652,Z5375,Z652,Z652⟩,⟨Z1584,(R Z7627 u44 44),Z1584,Z1584⟩,Z2881,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4802,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z5622 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1963,Z3500⟩,⟨⟨(R u7 Z337 7),Z4982,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z6733,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2186 u122 122),Z3739⟩,⟨⟨Z518,Z5270,Z518,Z518⟩,⟨(R Z1389 u92 92),Z7147,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2428,Z4058⟩,⟨⟨(R u110 Z696 110),(R (R Z5409 u115 115) u120 120),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1640,(R u121 Z2956 121),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4856 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R Z5729 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u71 Z2012 71),Z3564⟩,⟨⟨(R u71 Z370 71),Z5029,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1186,Z6853,Z1186,Z1186⟩,Z2234,Z3826⟩,⟨⟨Z551,(R (R Z5305 u115 115) u124 124),Z551,Z551⟩,⟨Z1447,Z7224,Z1447,Z1447⟩,(R u110 Z2484 110),Z4227⟩,⟨⟨(R u71 Z740 71),Z5464,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1706 u113 113),(R u121 Z3060 121),(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4738,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z796,Z5534,Z796,Z796⟩,(R u36 Z1822 36),Z3357⟩,⟨⟨Z296,Z4924,Z296,Z296⟩,⟨(R Z1049 u53 53),(R (R Z5786 u120 120) u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z2078 u100 100),Z3647⟩,⟨⟨Z456,Z5211,Z456,Z456⟩,⟨(R u121 Z1276 121),(R Z6897 u44 44),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2316 u46 46) u61 61),Z3873⟩,⟨⟨Z609,Z5345,Z609,Z609⟩,⟨(R u62 Z1518 62),Z7480,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4784,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z5601,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1925,Z3443⟩,⟨⟨(R u71 Z321 71),(R Z4947 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5845 u115 115) u124 124),Z1103,Z1103⟩,Z2131,Z3708⟩,⟨⟨Z488,Z5239,Z488,Z488⟩,⟨Z1341,Z7046,Z1341,Z1341⟩,(R u126 (R u110 Z2393 110) 126),Z3985⟩,⟨⟨Z663,Z5382,Z663,Z663⟩,⟨(R Z1601 u127 127),Z7777,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2900 u52 52) u64 64),Z4386⟩⟩,⟨⟨⟨Z88,(R Z4811 u124 124),Z88,Z88⟩,⟨(R u84 Z901 84),(R Z5636 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1981 7),Z3506⟩,⟨⟨(R u7 Z341 7),Z5003,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R Z6744 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2210 u44 44),Z3756⟩,⟨⟨Z525,Z5277,Z525,Z525⟩,⟨(R u28 Z1395 28),(R Z7163 u44 44),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2448 u127 127),Z4082⟩,⟨⟨(R u7 Z710 7),Z5424,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1656 u94 94) u128 128),(R u62 (R u57 Z2966 57) 62),(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4865 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z5744 u115 115) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2019 71),Z3582⟩,⟨⟨(R u1 Z398 1),(R Z5039 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z6866,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2238,Z3830⟩,⟨⟨(R u28 Z560 28),Z5317,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1471 u61 61),Z7258,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u110 Z2493 110),Z4254⟩,⟨⟨(R u71 Z748 71),(R Z5471 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u36 Z1727 36),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4748 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,(R Z5548 u120 120),Z801,Z801⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3384⟩,⟨⟨(R u7 Z305 7),Z4929,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z5797 u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2083,Z3654⟩,⟨⟨Z470,(R Z5219 u120 120),Z470,Z470⟩,⟨Z1282,(R Z6913 u44 44),Z1282,Z1282⟩,(R u110 Z2323 110),Z3877⟩,⟨⟨Z632,Z5363,Z632,Z632⟩,⟨Z1554,(R Z7557 u44 44),Z1554,Z1554⟩,(R u62 Z2792 62),Z4319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4789,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z830 1),Z5608,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1945 u46 46),Z3451⟩,⟨⟨(R u71 Z328 71),Z4958,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6081,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z2161 u46 46),Z3715⟩,⟨⟨Z492,(R Z5245 u124 124),Z492,Z492⟩,⟨Z1358,(R Z7064 u44 44),Z1358,Z1358⟩,Z2402,Z4010⟩,⟨⟨(R Z676 u46 46),(R Z5388 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1605 u127 127),Z7788,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z2933 57),Z4426⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5710,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,(R u7 Z1990 7),Z3528⟩,⟨⟨(R u71 Z361 71),Z5013,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z6759,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2220,Z3760⟩,⟨⟨Z538,(R Z5283 u124 124),Z538,Z538⟩,⟨(R u28 Z1401 28),Z7195,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2452 u127 127),(R Z4115 u124 124)⟩,⟨⟨(R u7 Z719 7),Z5434,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1666 1),(R u63 (R u57 Z3019 57) 63),(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4874 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5754,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z2030,Z3591⟩,⟨⟨(R u65 Z421 65),Z5193,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),Z6884,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2269,Z3837⟩,⟨⟨Z577,(R Z5322 u115 115),Z577,Z577⟩,⟨Z1487,(R Z7274 u44 44),Z1487,Z1487⟩,(R u57 Z2521 57),Z4263⟩,⟨⟨Z769,Z5481,Z769,Z769⟩,(R u114 Z1757 114),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4665 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4703 u115 115) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,(R Z5492 u124 124),Z779,Z779⟩,Z1802,Z3325⟩,⟨⟨Z268,(R Z4886 u120 120),Z268,Z268⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5763 u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u36 Z2042 36),Z3611⟩,⟨⟨(R u65 Z430 65),Z5199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z6889,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2290 u100 100),Z3860⟩,⟨⟨Z590,(R Z5335 u115 115),Z590,Z590⟩,⟨(R u62 Z1504 62),Z7300,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2629,Z4278⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,(R Z5563 u120 120),Z806,Z806⟩,(R u117 Z1900 117),Z3412⟩,⟨⟨(R u7 Z314 7),Z4937,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R (R Z5814 u120 120) u124 124),Z1088,Z1088⟩,(R u121 Z2115 121),Z3670⟩,⟨⟨Z480,Z5226,Z480,Z480⟩,⟨(R u28 Z1302 28),(R Z6967 u44 44),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 (R u110 Z2380 110) 126),Z3882⟩,⟨⟨Z649,(R Z5371 u124 124),Z649,Z649⟩,⟨Z1580,Z7613,Z1580,Z1580⟩,(R u63 Z2843 63),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4797 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z5615 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1951,Z3471⟩,⟨⟨(R u71 Z333 71),(R Z4974 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z6727 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u110 Z2175 110),Z3733⟩,⟨⟨Z514,(R Z5263 u115 115),Z514,Z514⟩,⟨Z1386,(R Z7124 u44 44),Z1386,Z1386⟩,(R u63 Z2418 63),(R Z4038 u120 120)⟩,⟨⟨Z689,(R Z5398 u115 115),Z689,Z689⟩,⟨(R u28 Z1617 28),Z7826,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u57 Z2945 57),Z4442⟩⟩,⟨⟨⟨Z141,(R Z4835 u120 120),Z141,Z141⟩,⟨Z917,(R Z5722 u120 120),Z917,Z917⟩,(R u7 Z1997 7),Z3548⟩,⟨⟨(R u71 Z367 71),Z5022,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z6802 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2226,Z3789⟩,⟨⟨Z545,(R Z5295 u120 120),Z545,Z545⟩,⟨(R u28 Z1413 28),Z7220,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4218⟩,⟨⟨(R u71 Z733 71),(R Z5441 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u65 Z1698 65),(R u63 (R u57 Z3030 57) 63),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4734,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,(R Z5519 u124 124),Z787,Z787⟩,(R (R Z1816 u100 100) u115 115),Z3351⟩,⟨⟨Z293,Z4921,Z293,Z293⟩,⟨Z1023,(R Z5772 u124 124),Z1023,Z1023⟩,(R u36 Z2049 36),Z3642⟩,⟨⟨Z450,(R Z5205 u120 120),Z450,Z450⟩,⟨(R u121 Z1270 121),Z6894,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2294 u100 100) u124 124),Z3864⟩,⟨⟨(R Z597 u92 92),Z5342,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1513 62),Z7456,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u117 Z2761 117),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4779 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z810,(R (R Z5584 u120 120) u124 124),Z810,Z810⟩,(R u117 Z1914 117),Z3427⟩,⟨⟨(R u71 Z318 71),Z4942,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1100,(R (R Z5830 u115 115) u124 124),Z1100,Z1100⟩,(R u121 Z2123 121),Z3689⟩,⟨⟨Z485,(R Z5233 u124 124),Z485,Z485⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7028,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u126 (R u110 Z2388 110) 126),Z3947⟩,⟨⟨Z653,(R Z5377 u115 115),Z653,Z653⟩,⟨Z1585,(R Z7682 u44 44),Z1585,Z1585⟩,Z2888,(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4804,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z5623 u124 124),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R u110 Z1968 110),Z3501⟩,⟨⟨(R u7 Z338 7),Z4984,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z6740,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2189,Z3741⟩,⟨⟨Z519,(R Z5272 u115 115),Z519,Z519⟩,⟨(R Z1390 u92 92),Z7153,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2432,Z4059⟩,⟨⟨(R Z699 u94 94),(R (R Z5410 u115 115) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1653 u92 92) u94 94),(R u121 Z2957 121),(R Z4461 u124 124)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4857 u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z5730 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u71 Z2013 71),Z3566⟩,⟨⟨Z386,(R Z5031 u115 115),Z386,Z386⟩,⟨Z1197,(R Z6859 u44 44),Z1197,Z1197⟩,Z2235,Z3827⟩,⟨⟨(R u28 Z552 28),(R (R Z5310 u120 120) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1461,Z7231,Z1461,Z1461⟩,Z2485,(R Z4246 u124 124)⟩,⟨⟨(R u71 Z742 71),Z5465,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1712,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4615 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z797,(R Z5539 u120 120),Z797,Z797⟩,(R u36 Z1825 36),Z3372⟩,⟨⟨Z297,Z4926,Z297,Z297⟩,⟨(R u117 Z1053 117),(R Z5791 u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2079 u100 100) u120 120),Z3649⟩,⟨⟨Z459,Z5212,Z459,Z459⟩,⟨(R u121 Z1277 121),Z6898,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2318 u46 46) u61 61),Z3874⟩,⟨⟨Z620,(R Z5347 u115 115),Z620,Z620⟩,⟨(R u62 Z1519 62),(R Z7483 u44 44),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4785,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5603 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1928,Z3445⟩,⟨⟨(R u71 Z322 71),(R Z4949 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5850 u120 120) u124 124),Z1114,Z1114⟩,Z2136,Z3710⟩,⟨⟨Z489,Z5240,Z489,Z489⟩,⟨(R u28 Z1346 28),Z7048,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 (R u110 Z2394 110) 126),Z3986⟩,⟨⟨Z664,Z5383,Z664,Z664⟩,⟨(R Z1602 u127 127),(R Z7778 u44 44),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2902 u64 64),Z4394⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4823 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5645 u115 115) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1984 7),Z3517⟩,⟨⟨(R u7 Z342 7),Z5004,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z6749,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2212 u44 44),Z3757⟩,⟨⟨Z526,Z5278,Z526,Z526⟩,⟨(R u28 Z1397 28),(R Z7167 u44 44),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2449,Z4086⟩,⟨⟨(R u7 Z713 7),(R Z5429 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u62 (R u57 Z2971 57) 62),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4866 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z969 u115 115),(R (R Z5745 u115 115) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u71 Z2021 71),Z3583⟩,⟨⟨(R u1 Z402 1),(R Z5040 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R Z6874 u44 44),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2239,Z3831⟩,⟨⟨(R u28 Z563 28),Z5318,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1472 u61 61),Z7259,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u110 Z2495 110),Z4255⟩,⟨⟨(R u71 Z749 71),Z5473,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u114 Z1744 114),(R u63 Z3231 63),(R Z4654 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4749 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,(R Z5549 u124 124),Z802,Z802⟩,Z1871,Z3385⟩,⟨⟨(R u7 Z306 7),Z4930,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5799 u120 120),Z1070,Z1070⟩,(R u57 Z2086 57),Z3656⟩,⟨⟨Z472,(R Z5220 u124 124),Z472,Z472⟩,⟨Z1288,Z6920,Z1288,Z1288⟩,(R u110 Z2330 110),Z3878⟩,⟨⟨Z635,Z5365,Z635,Z635⟩,⟨(R u63 Z1557 63),Z7597,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2825,Z4330⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4791,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z5609,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1946 u46 46),Z3452⟩,⟨⟨(R u71 Z329 71),(R Z4963 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6673 u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2162 u44 44) u46 46),Z3716⟩,⟨⟨Z493,Z5258,Z493,Z493⟩,⟨Z1378,Z7075,Z1378,Z1378⟩,(R u63 Z2404 63),Z4014⟩,⟨⟨(R Z677 u46 46),Z5390,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1606,(R Z7799 u44 44),Z1606,Z1606⟩,(R u57 Z2935 57),Z4430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z5714 u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u7 Z1992 7),Z3531⟩,⟨⟨(R u71 Z362 71),Z5014,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z6760 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2221,Z3762⟩,⟨⟨Z540,(R Z5287 u115 115),Z540,Z540⟩,⟨(R u28 Z1404 28),Z7197,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2453 u127 127),Z4194⟩,⟨⟨(R u7 Z720 7),Z5435,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u1 Z1672 1),(R u57 Z3020 57),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4876,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5756 u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u36 Z2035 36),Z3593⟩,⟨⟨(R u65 Z422 65),Z5194,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z6885,Z1222,Z1222⟩,Z2272,Z3840⟩,⟨⟨Z579,(R Z5324 u120 120),Z579,Z579⟩,⟨(R (R Z1495 u94 94) u125 125),Z7275,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2522 57),Z4270⟩,⟨⟨Z770,(R Z5483 u115 115),Z770,Z770⟩,(R u114 Z1758 114),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4666 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4721 u120 120) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z781,(R (R Z5501 u115 115) u124 124),Z781,Z781⟩,(R Z1813 u100 100),Z3326⟩,⟨⟨Z269,(R Z4887 u124 124),Z269,Z269⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5766 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2044,Z3613⟩,⟨⟨(R u65 Z431 65),Z5200,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6890,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2291 u124 124),Z3861⟩,⟨⟨(R Z593 u92 92),(R Z5337 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1507 62),Z7323,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2632,Z4282⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z807,(R Z5564 u124 124),Z807,Z807⟩,(R u117 Z1903 117),Z3422⟩,⟨⟨(R u7 Z315 7),Z4938,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1093,(R Z5818 u115 115),Z1093,Z1093⟩,(R u121 Z2117 121),Z3672⟩,⟨⟨Z481,Z5228,Z481,Z481⟩,⟨Z1313,Z7017,Z1313,Z1313⟩,(R u126 (R u110 Z2382 110) 126),Z3883⟩,⟨⟨Z650,Z5373,Z650,Z650⟩,⟨Z1581,Z7615,Z1581,Z1581⟩,(R Z2848 u53 53),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z859 u113 113),Z5617,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u110 Z1955 110),Z3472⟩,⟨⟨Z334,(R Z4976 u120 120),Z334,Z334⟩,⟨(R u7 Z1139 7),Z6731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2177,Z3735⟩,⟨⟨Z515,(R Z5266 u124 124),Z515,Z515⟩,⟨Z1387,(R Z7141 u44 44),Z1387,Z1387⟩,(R u63 Z2420 63),(R Z4042 u124 124)⟩,⟨⟨(R u110 Z691 110),(R Z5400 u120 120),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u28 Z1623 28),(R Z7827 u44 44),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u57 Z2947 57),Z4443⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4836 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z5723 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2007 71),Z3550⟩,⟨⟨(R u71 Z368 71),(R Z5026 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z6809,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2232,Z3821⟩,⟨⟨Z546,(R Z5296 u124 124),Z546,Z546⟩,⟨(R u28 (R Z1415 u20 20) 28),Z7221,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R (R Z2478 u46 46) u64 64),Z4223⟩,⟨⟨(R u71 Z736 71),(R Z5461 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u65 Z1700 65),(R u63 (R u57 Z3031 57) 63),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z5532,Z790,Z790⟩,(R Z1817 u115 115),Z3353⟩,⟨⟨Z294,Z4922,Z294,Z294⟩,⟨Z1044,(R (R Z5780 u115 115) u120 120),Z1044,Z1044⟩,Z2054,Z3644⟩,⟨⟨Z452,(R Z5206 u124 124),Z452,Z452⟩,⟨(R u121 Z1271 121),Z6895,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2295,Z3866⟩,⟨⟨(R Z598 u92 92),Z5343,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1515 62),Z7471,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4781 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,Z5598,Z811,Z811⟩,Z1919,Z3428⟩,⟨⟨(R u71 Z319 71),Z4944,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1101,(R (R Z5835 u120 120) u124 124),Z1101,Z1101⟩,(R u121 Z2125 121),Z3696⟩,⟨⟨Z486,Z5236,Z486,Z486⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7031 u44 44),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 (R u110 Z2390 110) 126),Z3974⟩,⟨⟨Z654,(R Z5379 u120 120),Z654,Z654⟩,⟨Z1590,(R Z7723 u44 44),Z1590,Z1590⟩,Z2894,Z4370⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 Z897 114),(R Z5630 u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,(R Z1973 u118 118),Z3503⟩,⟨⟨(R u7 Z339 7),(R Z4988 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z6741,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2204,Z3750⟩,⟨⟨Z522,(R Z5274 u120 120),Z522,Z522⟩,⟨(R Z1391 u92 92),(R Z7154 u44 44),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2438,Z4062⟩,⟨⟨Z705,(R (R Z5415 u120 120) u124 124),Z705,Z705⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2963 121),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z943,(R Z5735 u120 120),Z943,Z943⟩,(R u71 Z2016 71),Z3570⟩,⟨⟨Z387,(R Z5034 u124 124),Z387,Z387⟩,⟨(R Z1203 u20 20),Z6860,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2236,Z3828⟩,⟨⟨(R u28 Z554 28),Z5314,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1469 u61 61),Z7241,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2487,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1714 36),(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4631 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4743,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,(R Z5540 u124 124),Z798,Z798⟩,(R u36 Z1831 36),Z3373⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨(R u117 Z1056 117),(R Z5793 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2081 u100 100) u120 120),Z3651⟩,⟨⟨Z462,Z5214,Z462,Z462⟩,⟨(R u121 Z1279 121),Z6900,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2319 u46 46) u61 61),Z3875⟩,⟨⟨Z625,(R Z5349 u120 120),Z625,Z625⟩,⟨(R u62 Z1520 62),(R Z7535 u44 44),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2786 62),Z4314⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),(R Z5605 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1930,Z3446⟩,⟨⟨(R u71 Z326 71),(R Z4950 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5866 u115 115) u120 120) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2157 u44 44) u46 46),Z3712⟩,⟨⟨Z490,(R Z5242 u115 115),Z490,Z490⟩,⟨(R u28 Z1347 28),(R Z7049 u44 44),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u110 Z2396 110),Z3990⟩,⟨⟨Z669,(R Z5385 u115 115),Z669,Z669⟩,⟨(R Z1603 u127 127),Z7779,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2903 u52 52) u64 64),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4824 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5650 u120 120) u124 124),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u7 Z1986 7),Z3519⟩,⟨⟨(R u7 Z343 7),Z5005,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z6755,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2213 u44 44),Z3758⟩,⟨⟨Z529,(R Z5280 u115 115),Z529,Z529⟩,⟨(R u28 Z1398 28),Z7179,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2450 u127 127),Z4094⟩,⟨⟨(R u7 Z714 7),Z5432,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1659,(R u62 (R u57 Z2972 57) 62),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z5750 u120 120) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2022 71),Z3586⟩,⟨⟨(R u65 Z415 65),(R (R Z5049 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),Z6877,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2240,Z3833⟩,⟨⟨Z573,Z5319,Z573,Z573⟩,⟨Z1484,(R Z7261 u44 44),Z1484,Z1484⟩,Z2498,Z4258⟩,⟨⟨(R u71 Z751 71),(R Z5476 u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u114 Z1746 114),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4655 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4768,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z803,(R Z5556 u120 120),Z803,Z803⟩,Z1893,Z3386⟩,⟨⟨(R u7 Z308 7),(R Z4932 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R Z5800 u124 124),Z1076,Z1076⟩,(R u57 Z2089 57),Z3661⟩,⟨⟨Z476,Z5222,Z476,Z476⟩,⟨(R u28 Z1291 28),Z6925,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2336,Z3879⟩,⟨⟨Z644,Z5366,Z644,Z644⟩,⟨(R u63 Z1560 63),Z7598,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2830 63),Z4334⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z5610,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1948 u46 46),Z3456⟩,⟨⟨(R u71 Z330 71),(R Z4964 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z6713,Z1129,Z1129⟩,Z2164,Z3718⟩,⟨⟨Z499,Z5259,Z499,Z499⟩,⟨Z1381,(R Z7078 u44 44),Z1381,Z1381⟩,Z2405,Z4018⟩,⟨⟨(R Z678 u46 46),(R Z5392 u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1611 28),(R Z7808 u44 44),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u57 Z2939 57),Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z908 114),(R Z5715 u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u7 Z1993 7),Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5016 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z6764,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2222,Z3763⟩,⟨⟨Z541,(R Z5289 u120 120),Z541,Z541⟩,⟨(R u28 Z1406 28),(R Z7198 u44 44),(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2454,Z4211⟩,⟨⟨(R u7 Z722 7),Z5436,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1689 65),(R u57 Z3021 57),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4878 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5758 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u36 Z2036 36),Z3595⟩,⟨⟨(R u65 Z424 65),Z5195,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z6886,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2275,Z3854⟩,⟨⟨Z581,(R Z5325 u124 124),Z581,Z581⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7283 u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2530 u50 50) u53 53),Z4271⟩,⟨⟨Z771,(R Z5485 u120 120),Z771,Z771⟩,(R Z1760 u100 100),Z3317,(R Z4667 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24441 ok24441)
