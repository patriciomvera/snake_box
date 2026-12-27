import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s30156 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 837755296490618908) (lf 123705863954589) (lf 123705863954589)) (node (lf 8634058124478159274122) (lf 7969660049559096819724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16712016103)) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1035930175722176564) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 7969903249436533407766) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856716849)) (node (node (lf 117108525670547) (lf 123154631229492) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606745) (lf 9150566947541339553850) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882073) (lf 7674737340853250474026) (lf 66526426882073) (lf 66526426882073)) (lf 16712122600)) (node (node (lf 85232590831888008332066826) (lf 1117012563415990362) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 936845487368699952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1585320401457315872) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 102258474123308) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 7305676342096147333132) (lf 130306155323589) (lf 130306155323589)) (lf 131407546245323)) (node (node (lf 1140957193) (lf 1008889888475185176) (lf 1140957193) (lf 1140957193)) (node (lf 3288719405) (lf 1117009263874179124) (lf 3288719405) (lf 3288719405)) (node (lf 14698569923) (lf 7453340374375221149722) (lf 14698569923) (lf 14698569923)) (lf 1085498367919390896)) (node (node (lf 100615582834835) (lf 1035927979182309430) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454618) (lf 9150548947436481200212) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930389) (lf 7969885249331675054128) (lf 136904298930389) (lf 136904298930389)) (lf 16510730430)) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 7674521149379438624776) (lf 56630687948871) (lf 56630687948871)) (lf 6913024035) (lf 3457325))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908913) (lf 1080963973643681836) (lf 1908913) (lf 1908913)) (node (lf 5302214727) (lf 7453178241490100633620) (lf 5302214727) (lf 5302214727)) (lf 7584194637)) (node (node (lf 14026940553) (lf 9328558124) (lf 14026940553) (lf 14026940553)) (node (lf 4094074901) (lf 1117019159478976564) (lf 4094074901) (lf 4094074901)) (node (lf 972894631594852500) (lf 7674728328156437577760) (lf 972894631594852500) (lf 972894631594852500)) (lf 111830139851395718072385586)) (node (node (lf 5972893719) (lf 1035940071326973963) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 9150666044325327929434) (lf 4228341807) (lf 4228341807)) (node (lf 120960977617098) (lf 8560181070686570725444) (lf 120960977617098) (lf 120960977617098)) (lf 3178765)) (node (node (lf 720662262378037388) (lf 1116976278525018136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973270537) (lf 7305703361494888349704) (lf 5973270537) (lf 5973270537)) (lf 61029942616135) (lf 3244351))) (node (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350187) (lf 1053965465221333036) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223437) (lf 7969885233938512265236) (lf 6510223437) (lf 6510223437)) (lf 132507192090855)) (node (node (lf 14161207443) (lf 100059182432267) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 9150548930943806783542) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068102) (lf 7453340380972290916390) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 7986798647)) (node (node (lf 119307817394325) (lf 1053958868151468043) (lf 119307817394325) (lf 119307817394325)) (node (lf 401441) (lf 909804098395127820) (lf 401441) (lf 401441)) (node (lf 53332690034775) (lf 7969930299621600002122) (lf 53332690034775) (lf 53332690034775)) (lf 3227927)) (node (node (lf 10805829783) (lf 8265096191712208519192) (lf 10805829783) (lf 10805829783)) (node (lf 58829174317131) (lf 8560199052099731406856) (lf 58829174317131) (lf 58829174317131)) (lf 135805726941383) (lf 3457353)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 123705863938193) (lf 8633895967397272535068) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 7453160222693544607756) (lf 42336231399437) (lf 42336231399437)) (lf 16712016103)) (node (node (lf 1433745) (lf 9060122635) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 981896874993221684) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 6272613645666841002010) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510795824)) (node (node (lf 116558434312338) (lf 128651921014836) (lf 116558434312338) (lf 116558434312338)) (node (lf 33539064422427) (lf 9150666026733141884986) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901717) (lf 7674755355251759988778) (lf 8120901717) (lf 8120901717)) (lf 1007723)) (node (node (lf 102815008792731) (lf 1035951068926492768) (lf 102815008792731) (lf 102815008792731)) (node (lf 5704884293) (lf 891820486613844036) (lf 5704884293) (lf 5704884293)) (lf 123709890961617) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 119852807651372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 7453340366678639755276) (lf 130305886822541) (lf 130305886822541)) (lf 131407411962027)) (node (node (lf 2214731785) (lf 1116976279800709144) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 1080981565829988404) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623812) (lf 7674755346455666966554) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958563)) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 118209782161559) (lf 118209782161559)) (node (lf 499771) (lf 8855491114249139077204) (lf 499771) (lf 499771)) (node (lf 1117015867454570708) (lf 909823888060923952) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3227907)) (node (node (lf 18143888187405) (lf 1117021359509012586) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 7231844327605877866504) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15772475619) (lf 3309873))) (node (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1008918473160097836) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7010483405318030360596) (lf 7449731143) (lf 7449731143)) (lf 1941739)) (node (node (lf 7674638256168252833928) (lf 112159514787884) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405335) (lf 8043618185729653817398) (lf 3691405335) (lf 3691405335)) (node (lf 48934106587159) (lf 8560181050895361425440) (lf 48934106587159) (lf 48934106587159)) (lf 1859795)) (node (node (lf 48929945329673) (lf 1080976068271767563) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325111) (lf 9150639029324633423974) (lf 12819325111) (lf 12819325111)) (node (lf 120410617757850) (lf 7969930296323065118788) (lf 120410617757850) (lf 120410617757850)) (lf 3162383)) (node (node (lf 990879889489035404) (lf 954846689523826712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436383241) (lf 7305793433487435923464) (lf 5436383241) (lf 5436383241)) (lf 61029808136231) (lf 3408193))) (node (node (node (lf 918820095555379338) (lf 3408249) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 59926403964941) (lf 1117021358502264876) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192721) (lf 909808494898135060) (lf 62128917192721) (lf 62128917192721)) (lf 16175194343)) (node (node (lf 1220629) (lf 112159246352436) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 8634085132875273601078) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108004270018969750) (lf 8560181054193896308774) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16712130775)) (node (node (lf 7969714099905612644488) (lf 981902372551442443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6644342851) (lf 936831193717538838) (lf 6644342851) (lf 6644342851)) (node (lf 52232909938767) (lf 8560262142076933308496) (lf 52232909938767) (lf 52232909938767)) (lf 3162395)) (node (node (lf 12819095703) (lf 9150548914451132366872) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 8560262102494514708488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9076870068535266394310) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3391835) (lf 548899) (lf 548899)) (node (lf 1008894837821505688) (lf 9150539909450900865052) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12249124497688531386380) (lf 7969687071156861091852) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1925227)) (node (node (lf 1695883) (lf 83571943833624) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 1080976068271767604) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 7969714100451206758426) (lf 6107586627) (lf 6107586627)) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 131948911951883) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 9150566957436944203852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769369) (lf 8781559999676346351658) (lf 66526963769369) (lf 66526963769369)) (lf 1711434936395595836)) (node (node (lf 120409073885339) (lf 1117015860944044039) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295802051) (lf 972891876573773904) (lf 14295802051) (lf 14295802051)) (lf 123709823844560) (lf 3326247))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 131948911951916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132620) (lf 7674755338759085572108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1071986469458690218)) (node (node (lf 5436088337) (lf 85771235524636) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1080983764853276724) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 8781559990880253329434) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 974947)) (node (node (lf 7896026205551489900678) (lf 1035930175722176523) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499765) (lf 9150593984532266614870) (lf 499765) (lf 499765)) (node (lf 1117015867454554264) (lf 7453376422963449479230) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3318163)) (node (node (lf 10478020867438799912972) (lf 1117024658043895920) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5436399685) (lf 6272640657369000624136) (lf 5436399685) (lf 5436399685)) (lf 1908963) (lf 3522869))) (node (node (node (lf 1155211) (lf 3441009) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 1117004865827602476) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 720657310548230164) (lf 16040730831) (lf 16040730831)) (lf 1941709)) (node (node (lf 1812127763) (lf 126450682658827) (lf 1812127763) (lf 1812127763)) (node (lf 7986405415) (lf 8633995060882726027318) (lf 7986405415) (lf 7986405415)) (node (lf 103367511432038939215151174) (lf 8560199065293870940192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991349)) (node (node (lf 5972893705) (lf 1117004867103031372) (lf 5972893705) (lf 5972893705)) (node (lf 12819292319) (lf 909801899371872264) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 7969903275824812474438) (lf 14832853149) (lf 14832853149)) (lf 3293455)) (node (node (lf 6375612447) (lf 1053925882802372632) (lf 6375612447) (lf 6375612447)) (node (lf 7047159889) (lf 8560172030501967134728) (lf 7047159889) (lf 7047159889)) (lf 128108608643271) (lf 3457347))) (node (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 11068532865973856059404) (lf 963870381587218484) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 132506252353743) (lf 7674566193072293806102) (lf 132506252353743) (lf 132506252353743)) (lf 16040943847)) (node (node (lf 46731190542357) (lf 116553870114827) (lf 46731190542357) (lf 46731190542357)) (node (lf 450613) (lf 8855491097756464660534) (lf 450613) (lf 450613)) (node (lf 5973401685) (lf 8560199068592405823526) (lf 5973401685) (lf 5973401685)) (lf 2023607)) (node (node (lf 972865490711117960) (lf 1053959967663112203) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713411) (lf 909815093511405600) (lf 13624713411) (lf 13624713411)) (lf 12913153249393488019486) (lf 3293467)) (node (node (lf 53328528777241) (lf 9150620972045170425880) (lf 53328528777241) (lf 53328528777241)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (lf 9076870068535266164902) (lf 3440973)))) (node (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 9150620974244193681436) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301387) (lf 7453205258689818394636) (lf 121510062301387) (lf 121510062301387)) (lf 109412288176133265261609034)) (node (node (lf 1695903) (lf 954846692946640920) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1008922871206674484) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 7674611231267590848538) (lf 14295916691) (lf 14295916691)) (lf 132507057660081)) (node (node (lf 84023517438318590189256710) (lf 136348770959412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 8855491109851092566092) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 7453367408067613327408) (lf 119311441764505) (lf 119311441764505)) (lf 2015470)) (node (node (lf 6862900449933387776138) (lf 1053968763756265483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6912794691) (lf 7453115184498247565320) (lf 6912794691) (lf 6912794691)) (lf 1013430876934635680) (lf 3260715))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 963870381587218476) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 7453160227091591118868) (lf 5436465227) (lf 5436465227)) (lf 1941613)) (node (node (lf 11879456909) (lf 1080949681804935196) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1080987063388209204) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 7453277327278972731424) (lf 119311307415701) (lf 119311307415701)) (lf 1007699)) (node (node (lf 18143619768329) (lf 1116994971229945914) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074909) (lf 8634085152666482901082) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844703002650) (lf 8560199081786545356862) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211529)) (node (node (lf 88521223348365) (lf 9150287705672744402968) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973352519) (lf 7305676339897124077576) (lf 5973352519) (lf 5973352519)) (lf 1908933) (lf 3473723))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 102266259726474) (lf 1117009263874179116) (lf 102266259726474) (lf 102266259726474)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 136348502523948) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 8634031089679745056822) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 7453250308979743342630) (lf 119311441649815) (lf 119311441649815)) (lf 8121147495)) (node (node (lf 88520954929289) (lf 1008922873824018516) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228259873) (lf 666609718919331852) (lf 4228259873) (lf 4228259873)) (node (lf 14832804045) (lf 8560226107782356140102) (lf 14832804045) (lf 14832804045)) (lf 3227925)) (node (node (lf 4228112407) (lf 8633895965198249279512) (lf 4228112407) (lf 4228112407)) (node (lf 12101532535098593296452) (lf 8560181037701221892104) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 128108608413863) (lf 3293511))) (node (node (node (lf 647179) (lf 3375485) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 1053942375476805684) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 8781442895090918227990) (lf 132506252353681) (lf 132506252353681)) (lf 16040911023)) (node (node (lf 83417800140907063963435012) (lf 117657073008692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 991287) (lf 7896161328929044070458) (lf 991287) (lf 991287)) (node (lf 66526963769431) (lf 8781442906086034505770) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 32437673615379) (lf 1117010364661170262) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161600707) (lf 792727000757698602) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3473693)) (node (node (lf 6509830169) (lf 85765396987932) (lf 6509830169) (lf 6509830169)) (node (lf 8043708269824413548682) (lf 7231790286609372577804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584161895) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 1053928081825628188) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 666609716973174796) (lf 1679437) (lf 1679437)) (lf 1908967)) (node (node (lf 1187979) (lf 3506557) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1053944574500094004) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 909809594409762838) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 62129454063665)) (node (node (lf 117108525703317) (lf 126452897726516) (lf 117108525703317) (lf 117108525703317)) (node (lf 991257) (lf 9150593969139103825978) (lf 991257) (lf 991257)) (node (lf 6510288981) (lf 7969885246033140170794) (lf 6510288981) (lf 6510288981)) (lf 16712122584)) (node (node (lf 85232590957989897477251082) (lf 1117012562409111563) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 936845487771353136) (lf 1613893) (lf 1613893)) (lf 1585320401457250336) (lf 3277089))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 112155286732844) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 7453250294686092181516) (lf 114912724033677) (lf 114912724033677)) (lf 131407546245291)) (node (node (lf 2214731789) (lf 1053925882802143243) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 1008923970718318644) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 7453367395972985421850) (lf 14698569875) (lf 14698569875)) (lf 1085498367650955440)) (node (node (lf 118207768879251) (lf 1053942377423388726) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155389082) (lf 9150566961834990714964) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622493337) (lf 8781541988576371720240) (lf 123709622493337) (lf 123709622493337)) (lf 3162371)) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768159698950) (lf 8559964864919107715080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892579) (lf 3506477))) (node (node (node (lf 10268844169) (lf 3244399) (lf 10268844169) (lf 10268844169)) (node (lf 1908873) (lf 1116992771199516716) (lf 1908873) (lf 1908873)) (node (lf 6375989323) (lf 7969687075554907602964) (lf 6375989323) (lf 6375989323)) (lf 7584194605)) (node (node (lf 11879587985) (lf 102258474057739) (lf 11879587985) (lf 11879587985)) (node (lf 11363716799950764785684) (lf 1080992560946430004) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 990909030104334484) (lf 7453376406470775062560) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023651)) (node (node (lf 18143619751945) (lf 1035940073810214988) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309023) (lf 9150621011627589025888) (lf 4228309023) (lf 4228309023)) (node (lf 120960977617050) (lf 7674755369545411149892) (lf 120960977617050) (lf 120960977617050)) (lf 3195149)) (node (node (lf 990879889489084564) (lf 819738698689445912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047012361) (lf 7453277314084833198088) (lf 7047012361) (lf 7047012361)) (lf 61029942616103) (lf 3277119))) (node (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1117015860944044076) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 8560181044298291658772) (lf 7583965261) (lf 7583965261)) (lf 16175194347)) (node (node (lf 12013756563) (lf 100064886702132) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 8265123229802647207990) (lf 135801968320663) (lf 135801968320663)) (node (lf 972895731106496662) (lf 7453367402570055188518) (lf 972895731106496662) (lf 972895731106496662)) (lf 7986667575)) (node (node (lf 119307280490633) (lf 1080980468130512980) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441185969645944864) (lf 909804098797781004) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690034767) (lf 8560226109981379395658) (lf 53332690034767) (lf 53332690034767)) (lf 3277079)) (node (node (lf 12819112095) (lf 9150539907251877609496) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 8781559980984648679432) (lf 58829979623499) (lf 58829979623499)) (lf 135805726941351) (lf 3490121)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 9150404801462079504412) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928820162629) (lf 6272586616372495335436) (lf 59928820162629) (lf 59928820162629)) (lf 16712081641)) (node (node (lf 1695889) (lf 126452897726475) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 6493974574551758274586) (lf 6107603027) (lf 6107603027)) (lf 13577312605488242360368)) (node (node (lf 116558702747794) (lf 128649974415371) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 8855392030659290234956) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 7969903260431649685546) (lf 5973385241) (lf 5973385241)) (lf 1007707)) (node (node (lf 120407194837147) (lf 1053965465221333003) (lf 120407194837147) (lf 120407194837147)) (node (lf 5704818693) (lf 936856482887630916) (lf 5704818693) (lf 5704818693)) (lf 123709890961569) (lf 3227943))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 123151745187884) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132676) (lf 7453367388276404027404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 131407411765419)) (node (node (lf 3288473609) (lf 85764859985931) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1117010363385823284) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623764) (lf 7969903251635556663322) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 958547)) (node (node (lf 118209782145171) (lf 1116992771199516683) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124085) (lf 9150639019429028773972) (lf 4094124085) (lf 4094124085)) (node (lf 9150593986187843240088) (lf 8560199074089963962416) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3252619)) (node (node (lf 10478020867438799962132) (lf 1117021358502264843) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035945575395639430) (lf 7305631303900850290696) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15504007363) (lf 3424565))) (node (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 1035940071326973996) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 7453205263087864905748) (lf 7449862223) (lf 7449862223)) (lf 15906726093)) (node (node (lf 1204243) (lf 116553870049291) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 8264979114614571089974) (lf 4228309031) (lf 4228309031)) (node (lf 52232775721031) (lf 7674755349754201849888) (lf 52232775721031) (lf 52232775721031)) (lf 1859763)) (node (node (lf 5972893717) (lf 1080976070084001868) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 9150666050922397696102) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 8560226106682844512324) (lf 15101305051) (lf 15101305051)) (lf 3211535)) (node (node (lf 1302559) (lf 963853888912785432) (lf 1302559) (lf 1302559)) (node (lf 7047159877) (lf 7453367386077380771848) (lf 7047159877) (lf 7047159877)) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 112160656171146) (lf 3424633) (lf 112160656171146) (lf 112160656171146)) (node (lf 33538393350157) (lf 1117024657037197356) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461298487312) (lf 8560226080294565445652) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192058031)) (node (node (lf 15944596496403) (lf 112155286732811) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986125593821334) (lf 9150593966940080570422) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108003719927611542) (lf 7674755353052736733222) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712130743)) (node (node (lf 972865490711134356) (lf 1008923973335646294) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5033746499) (lf 909811794976522266) (lf 5033746499) (lf 5033746499)) (lf 52232909938719) (lf 3195163)) (node (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 5534689831825006821388) (lf 120410416455883) (lf 120410416455883)) (lf 9076870068535266394278) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 9150548916650155622428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12249124496039062568972) (lf 6272613637970259607564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 61030211084363)) (node (node (lf 1302663) (lf 83572212269080) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 1117004865827602484) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 7453232287984164061210) (lf 14430150867) (lf 14430150867)) (lf 132507192074449)) (node (node (lf 47830836387863) (lf 131950724382772) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550600218) (lf 8634085144969901506636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 8560262121186212380714) (lf 8120901657) (lf 8120901657)) (lf 1941725)) (node (node (lf 102815008776339) (lf 1117015861950873696) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295867589) (lf 1044949470611832912) (lf 14295867589) (lf 14295867589)) (lf 123709823844512) (lf 3162411))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 136347495333932) (lf 1450151) (lf 1450151)) (node (lf 8707854107422429315212) (lf 7969903243938975268876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1071986469458493610)) (node (node (lf 5436219409) (lf 1035913683047514123) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1117012562409111604) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 7453232291282698944544) (lf 119311307530437) (lf 119311307530437)) (lf 974931)) (node (node (lf 7896026205551422750854) (lf 1035930178205564986) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499757) (lf 9150621006130030886998) (lf 499757) (lf 499757)) (node (lf 1794139) (lf 7674755366246876266558) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 88521223397525) (lf 1117024657037197323) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973270597) (lf 7453232278088559411208) (lf 5973270597) (lf 5973270597)) (lf 1859781) (lf 3359035))) (node (node (node (lf 1269899) (lf 3457393) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 963886874261880876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7453232284685629177876) (lf 13893198023) (lf 13893198023)) (lf 1957999)) (node (node (lf 5570256915) (lf 126453166161964) (lf 5570256915) (lf 5570256915)) (node (lf 7986405399) (lf 8855355989767643299894) (lf 7986405399) (lf 7986405399)) (node (lf 103367511405016791359471638) (lf 8781559994178788212768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958549)) (node (node (lf 88520954929301) (lf 963886874261880843) (lf 88520954929301) (lf 88520954929301)) (node (lf 860289795624386718) (lf 909801899774525448) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305045) (lf 8560199086184591867974) (lf 15101305045) (lf 15101305045)) (lf 3326223)) (node (node (lf 2080595991) (lf 1080947480969248792) (lf 2080595991) (lf 2080595991)) (node (lf 5973352457) (lf 7453376393276635529224) (lf 5973352457) (lf 5973352457)) (lf 131407277777095) (lf 3211591))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (node (lf 11068532865974057410572) (lf 981884780365135924) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 132506252353741) (lf 7453232285785140805654) (lf 132506252353741) (lf 132506252353741)) (lf 16040943823)) (node (node (lf 46732801155093) (lf 116557561364532) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421721) (lf 9150639002936354357302) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882133) (lf 8781559997477323096102) (lf 66526426882133) (lf 66526426882133)) (lf 16577781975)) (node (node (lf 1269787) (lf 1080981567642140758) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 909815093914058784) (lf 14161584323) (lf 14161584323)) (lf 12913148743045081579550) (lf 3326235)) (node (node (lf 53328528777233) (lf 8855491081263790243864) (lf 53328528777233) (lf 53328528777233)) (node (lf 129207314784459) (lf 6272559594774731063308) (lf 129207314784459) (lf 129207314784459)) (lf 9076870067985174806694) (lf 3457357)))) (node (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 3422871587) (lf 9150638988642703196188) (lf 3422871587) (lf 3422871587)) (node (lf 130306155323595) (lf 7674566187574735667212) (lf 130306155323595) (lf 130306155323595)) (lf 109412288176133265261609002)) (node (node (lf 1695919) (lf 954846689523597323) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 765696605356900378) (lf 14698602707) (lf 14698602707)) (lf 132506789224625)) (node (node (lf 84023517546404981246148614) (lf 918834384642424843) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 9150639015030982262860) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 7674728336952530599984) (lf 136904298930391) (lf 136904298930391)) (lf 16510730430)) (node (node (lf 8043492070650799079562) (lf 1053968765970890854) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6912860231) (lf 7453151213295266594824) (lf 6912860231) (lf 6912860231)) (lf 1859683) (lf 3309867))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (node (lf 15637815463) (lf 981884780365135916) (lf 15637815463) (lf 15637815463)) (node (lf 5436465223) (lf 5903651739295679725588) (lf 5436465223) (lf 5436465223)) (lf 7584194667)) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1117015860944044084) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 7453340377673756033056) (lf 121510330671253) (lf 121510330671253)) (lf 1007667)) (node (node (lf 2214797335) (lf 1116994971498381370) (lf 2214797335) (lf 2214797335)) (node (lf 4094009373) (lf 9150593986731289870426) (lf 4094009373) (lf 4094009373)) (node (lf 12765696388194831515674) (lf 8781560010671462629438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227913)) (node (node (lf 121506840682645) (lf 83566373732376) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047094343) (lf 7453250292487068925960) (lf 7047094343) (lf 7047094343)) (lf 129757943185604) (lf 3506491))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654538793098) (lf 1080981565829988396) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750412365) (lf 7453340371076686266388) (lf 53331750412365) (lf 53331750412365)) (lf 13503521126143666798638)) (node (node (lf 14161191059) (lf 136347495268363) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 9150539923744552026166) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 8781415882289246978086) (lf 135804250415255) (lf 135804250415255)) (lf 8121147479)) (node (node (lf 119307817394327) (lf 1008922874092453972) (lf 119307817394327) (lf 119307817394327)) (node (lf 499761) (lf 720652914447876108) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 972886377472131142) (lf 14832803997) (lf 14832803997)) (lf 3277077)) (node (node (lf 6375596055) (lf 9150404799263056248856) (lf 6375596055) (lf 6375596055)) (node (lf 12101532535098593296392) (lf 7674755336560062316552) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 131407143526599) (lf 3342663))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 1080963973643681844) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 7453340372176197894166) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8855513644349823500462)) (node (node (lf 83418980732527781374738436) (lf 119855827861556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120623129) (lf 9150539925943575281722) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348761) (lf 7453340383171314171946) (lf 53332287348761) (lf 53332287348761)) (lf 8121032793)) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 909820591069544490) (lf 15235342531) (lf 15235342531)) (lf 53332689952801) (lf 3490077)) (node (node (lf 6509830161) (lf 819740897712635932) (lf 6509830161) (lf 6509830161)) (node (lf 8634004080183119200394) (lf 7305577262904345001996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121032807) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 1080949679992504348) (lf 88521223381137) (lf 88521223381137)) (node (lf 44535388921925) (lf 8559955859918876213260) (lf 44535388921925) (lf 44535388921925)) (lf 136905372803303)) (node (node (lf 1187975) (lf 3539325) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1116994970222805044) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 8560199059796312801302) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13577312605488510992464)) (node (node (lf 85772108734610) (lf 126453166161972) (lf 85772108734610) (lf 85772108734610)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8560181056392919564330) (lf 66526963769429) (lf 66526963769429)) (lf 136905708339416)) (node (node (lf 85232590957988797898440714) (lf 1117012563684425818) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 5704818755) (lf 909831586185822270) (lf 5704818755) (lf 5704818755)) (lf 12986944728738332016672) (lf 3326241))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 116553870114860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 7453277316283856453644) (lf 121510062301325) (lf 121510062301325)) (lf 130307900137643)) (node (node (lf 3288473613) (lf 1053925885017407512) (lf 3288473613) (lf 3288473613)) (node (lf 7583703085) (lf 1035945568885194804) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 7453376403172240179226) (lf 1744981) (lf 1744981)) (lf 1085497268139327664)) (node (node (lf 100615985504407) (lf 1053942377691824182) (lf 100615985504407) (lf 100615985504407)) (node (lf 102816283967642) (lf 9150593983432754987092) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762026649) (lf 7674755358550294872112) (lf 136903762026649) (lf 136903762026649)) (lf 3187075)) (node (node (lf 18143888236557) (lf 1080992560946429963) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023044291) (lf 6272586614173472079880) (lf 127008023044291) (lf 127008023044291)) (lf 1925347) (lf 3522861))) (node (node (node (lf 83572548509830) (lf 3260783) (lf 83572548509830) (lf 83572548509830)) (node (lf 15637815433) (lf 1116994970222805036) (lf 15637815433) (lf 15637815433)) (node (lf 7449731147) (lf 6272613642368306118676) (lf 7449731147) (lf 7449731147)) (lf 7315497005)) (node (node (lf 14027071633) (lf 112159246352428) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 1117021358502264884) (lf 1499191) (lf 1499191)) (node (lf 990910679573102740) (lf 7674737335355692335136) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023635)) (node (node (lf 2214797333) (lf 1053954470104891403) (lf 2214797333) (lf 2214797333)) (node (lf 11732412989545260630046) (lf 9150639026026098540640) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120960977551514) (lf 7969903274725300846660) (lf 120960977551514) (lf 120960977551514)) (lf 3244301)) (node (node (lf 990879889489084556) (lf 837753097467363352) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973352517) (lf 7674638242969750470664) (lf 5973352517) (lf 5973352517)) (lf 65427989127207) (lf 3309887))) (node (node (node (lf 85771571798154) (lf 3252619) (lf 85771571798154) (lf 85771571798154)) (node (lf 59926672416811) (lf 1117019159478976556) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192781) (lf 7674755343157132083220) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090831)) (node (node (lf 14161240211) (lf 102263641554996) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 8634058111277509328950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108004270019068054) (lf 7453376409769309945894) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2040055)) (node (node (lf 119307817394313) (lf 1117009264881107028) (lf 119307817394313) (lf 119307817394313)) (node (lf 1597507) (lf 936825696159399948) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 8560262138778398425162) (lf 53332690001999) (lf 53332690001999)) (lf 3293463)) (node (node (lf 10671579287) (lf 8265105198911463276568) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 7969930263337716285448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407143297191) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 725166411895472272) (lf 9150422815860589019164) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 44535388872717) (lf 7010456379322219577356) (lf 44535388872717) (lf 44535388872717)) (lf 1974505)) (node (node (lf 1302667) (lf 136348770959367) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1035940071326974004) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 7010483408616565243930) (lf 5704933443) (lf 5704933443)) (lf 13577312604388730732592)) (node (node (lf 116558702772373) (lf 128652189450292) (lf 116558702772373) (lf 116558702772373)) (node (lf 32439015923739) (lf 9150539935839179931724) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120967257) (lf 909820589526040618) (lf 8120967257) (lf 8120967257)) (lf 1007675)) (node (node (lf 102814874558611) (lf 1080987063388209163) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 936857581996605510) (lf 117111747289283) (lf 117111747289283)) (lf 123709890896033) (lf 3260711))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 126450682724396) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 7969876222341210996748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 129207851638955)) (node (node (lf 5435957257) (lf 85771235459100) (lf 5435957257) (lf 5435957257)) (node (lf 131953275027600) (lf 1008926169741606964) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974708232082422267924) (lf 909811793433018394) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958515)) (node (node (lf 6715326495144419672198) (lf 1116992772475125814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124077) (lf 9150666041026793046100) (lf 4094124077) (lf 4094124077)) (node (lf 1117012018962530456) (lf 8781560002974881234992) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3260675)) (node (node (lf 10478020867438799962124) (lf 1117021359777448042) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1035945575865442438) (lf 7453205256490795139080) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15772442819) (lf 3473717))) (node (node (node (lf 352267) (lf 3375473) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 1053954470104891436) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 7674566191972782178324) (lf 14027448523) (lf 14027448523)) (lf 1974509)) (node (node (lf 1543675923) (lf 119852807585803) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 9150422830154240180278) (lf 4228309015) (lf 4228309015)) (node (lf 52232775720983) (lf 7969903254934091546656) (lf 52232775720983) (lf 52232775720983)) (lf 1728691)) (node (node (lf 2214797321) (lf 1117004866834595916) (lf 2214797321) (lf 2214797321)) (node (lf 12819325087) (lf 9150666053121420951658) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 8560262135479863541828) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 2214846491) (lf 1008889885857579032) (lf 2214846491) (lf 2214846491)) (node (lf 5973254153) (lf 7674728314962298044424) (lf 5973254153) (lf 5973254153)) (lf 108203214782563847118798886) (lf 3522881))) (node (node (node (lf 139275) (lf 3449251) (lf 139275) (lf 139275)) (node (lf 11068532865974057410602) (lf 918834384642424884) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 123709085573325) (lf 7453178242589612261398) (lf 123709085573325) (lf 123709085573325)) (lf 16175194319)) (node (node (lf 46732801122323) (lf 112159514787892) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220062870) (lf 8634112154473037873206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 7969903258232626429990) (lf 1777753) (lf 1777753)) (lf 2023655)) (node (node (lf 972861642219094152) (lf 1008923973604081750) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97322144410151951708749891) (lf 909811795379175450) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 105784551419033653416149022) (lf 3244315)) (node (node (lf 6509830175) (lf 8634085116382599184408) (lf 6509830175) (lf 6509830175)) (node (lf 129206509478091) (lf 5682263784414951669772) (lf 129206509478091) (lf 129206509478091)) (lf 8781695141208057757862) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 9150566931048665137180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531337228) (lf 6493974566855176880140) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 59930564976683)) (node (node (lf 1695879) (lf 837753102903230488) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 963886874261880884) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 6494019610548032061466) (lf 14698586323) (lf 14698586323)) (lf 132507191877809)) (node (node (lf 47832447000599) (lf 136348502523956) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178115550791936065562) (lf 9150593979034708475980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 7453340386469849055280) (lf 123709622509781) (lf 123709622509781)) (lf 1933532)) (node (node (lf 120409073901723) (lf 1117015860944044043) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561924366530) (lf 1044949471014486096) (lf 116561924366530) (lf 116561924366530)) (lf 123709823778976) (lf 3195179))) (node (node (node (lf 1122439) (lf 3359083) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 837769590141796396) (lf 1368201) (lf 1368201)) (node (lf 8707854109071898083468) (lf 909804096851623948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1062978719843958954)) (node (node (lf 9731940489) (lf 1035913685531148316) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 1035951066443415604) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 8560036935707285307424) (lf 119311307530389) (lf 119311307530389)) (lf 974899)) (node (node (lf 1253401) (lf 1053944574500093963) (lf 1253401) (lf 1253401)) (node (lf 499741) (lf 9150639020528540401750) (lf 499741) (lf 499741)) (node (lf 52232909840411) (lf 7969903271426765963326) (lf 52232909840411) (lf 52232909840411)) (lf 3514795)) (node (node (lf 86322065875085) (lf 1117024658312331376) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047012421) (lf 6494019600652427411464) (lf 7047012421) (lf 7047012421)) (lf 15906709701) (lf 3391803))) (node (node (node (lf 1400971) (lf 3482023) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 1008922871206674476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 7453250299084138692628) (lf 16040714443) (lf 16040714443)) (lf 62129856929895)) (node (node (lf 10134659219) (lf 128652189450284) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 936836689732173856) (lf 119311441748167) (lf 119311441748167)) (lf 958517)) (node (node (lf 84122774184073) (lf 963886877818667092) (lf 84122774184073) (lf 84122774184073)) (node (lf 516145) (lf 936823497136144392) (lf 516145) (lf 516145)) (node (lf 15101305037) (lf 8781560015069509140550) (lf 15101305037) (lf 15101305037)) (lf 3178773)) (node (node (lf 4228112411) (lf 1116976278525083672) (lf 4228112411) (lf 4228112411)) (node (lf 7047094281) (lf 7674737322161552801800) (lf 7047094281) (lf 7047094281)) (lf 131407277777063) (lf 3227975))) (node (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1008906378532012084) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 7453250300183650320406) (lf 123709085556881) (lf 123709085556881)) (lf 16040943791)) (node (node (lf 46732801187861) (lf 117656804573236) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120623157) (lf 9150666024534118629430) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603545) (lf 7305703380186586021930) (lf 48934106603545) (lf 48934106603545)) (lf 16577781943)) (node (node (lf 32437673631771) (lf 1117010364392734806) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 909818392046288934) (lf 15235326147) (lf 15235326147)) (lf 1843297) (lf 3375389)) (node (node (lf 6509830173) (lf 9150638986443679940632) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461699) (lf 6493920523659648335884) (lf 129206509461699) (lf 129206509461699)) (lf 1908841) (lf 3490125)))) (node (node (node (node (lf 106662426919046) (lf 3277151) (lf 106662426919046) (lf 106662426919046)) (node (lf 6644097059) (lf 9150666010240467468316) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 7969714092754625363980) (lf 114912724082829) (lf 114912724082829)) (lf 109412288176133265261412394)) (node (node (lf 7600842271574581133446) (lf 963853892201398296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1053958868151468084) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7453277323980437848090) (lf 14430134467) (lf 14430134467)) (lf 1085498367919587536)) (node (node (lf 84023517546408279848181766) (lf 1008906378532012043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816351084699) (lf 9150666036628746534988) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509721) (lf 7453376415266868084784) (lf 123709622509721) (lf 123709622509721)) (lf 2015422)) (node (node (lf 8043618172539944263818) (lf 1080990361923141643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6912925767) (lf 6272568599774962565128) (lf 6912925767) (lf 6912925767)) (lf 7181492323) (lf 3375405))) (node (node (node (lf 1122313) (lf 3506539) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 1008906378532012076) (lf 15637733513) (lf 15637733513)) (node (lf 6376005711) (lf 6272586620770541846548) (lf 6376005711) (lf 6376005711)) (lf 7315742797)) (node (node (lf 10805715081) (lf 1116978477548142603) (lf 10805715081) (lf 10805715081)) (node (lf 102266796662930) (lf 1053968763756265524) (lf 102266796662930) (lf 102266796662930)) (node (lf 990910679573217476) (lf 7305793446681575456800) (lf 990910679573217476) (lf 990910679573217476)) (lf 811091)) (node (node (lf 1677910025) (lf 981896874993221643) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 9150621008329054142554) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 7674737355146901635140) (lf 121510733373595) (lf 121510733373595)) (lf 3260681)) (node (node (lf 121506840682637) (lf 918817891967926296) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436399625) (lf 765686709752250376) (lf 5436399625) (lf 5436399625)) (lf 1892455) (lf 3522875))) (node (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944579064422538) (lf 1117010363385823276) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6510223439) (lf 7453367392674450538516) (lf 6510223439) (lf 6510223439)) (lf 13503521126143398363182)) (node (node (lf 10403111059) (lf 136348770959404) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 8486466144289054965814) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 7453277330577507614758) (lf 118211661586583) (lf 118211661586583)) (lf 8121147447)) (node (node (lf 119307280507017) (lf 1035944469373550603) (lf 119307280507017) (lf 119307280507017)) (node (lf 499745) (lf 792710508083281932) (lf 499745) (lf 499745)) (node (lf 14832738461) (lf 8560262136579375169606) (lf 14832738461) (lf 14832738461)) (lf 3162391)) (node (node (lf 6375858207) (lf 9150422813661565763608) (lf 6375858207) (lf 6375858207)) (node (lf 12101532535098593280008) (lf 7969903241739952013320) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 131407143526567) (lf 3408201))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1116992771199516724) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8560181045397803286550) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1974385)) (node (node (lf 86321931657363) (lf 119856096297012) (lf 86321931657363) (lf 86321931657363)) (node (lf 434201) (lf 9150548933142830039098) (lf 434201) (lf 434201)) (node (lf 8120901719) (lf 7453367404769078444074) (lf 8120901719) (lf 8120901719)) (lf 13872496543863466164312)) (node (node (lf 50031738707987) (lf 1035947767908483083) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 909820591472197674) (lf 14161633475) (lf 14161633475)) (lf 53332287299617) (lf 3522845)) (node (node (lf 87046200935750735069642768) (lf 1116978477548273692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478226456714) (lf 7453151215494289850380) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121098345) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 1116978477548339228) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388921869) (lf 8781316788803793485836) (lf 44535388921869) (lf 44535388921869)) (lf 16175145191)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 963882476215304244) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8781559988681230073878) (lf 1728595) (lf 1728595)) (lf 13577312605488510992432)) (node (node (lf 954848893111279762) (lf 128649974415367) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 34638710399003) (lf 9150639005135377612858) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 8781541985277836836906) (lf 53332287332377) (lf 53332287332377)) (lf 16712007896)) (node (node (lf 85232590957989897410068490) (lf 1035951066443415563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 909831586588475454) (lf 46734412128323) (lf 46734412128323)) (lf 1585320401054597152) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 117653515960364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323533) (lf 8781442889593360089100) (lf 130306155323533) (lf 130306155323533)) (lf 131407411962059)) (node (node (lf 5435957261) (lf 1116976279532273688) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1053959967663112244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 8560181047596826542106) (lf 48933972254741) (lf 48933972254741)) (lf 974965)) (node (node (lf 118208171548823) (lf 1116992771199516679) (lf 118208171548823) (lf 118208171548823)) (node (lf 855786745484361882) (lf 9150621005030519259220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930329) (lf 7969903263730184568880) (lf 136904298930329) (lf 136904298930329)) (lf 3195139)) (node (node (lf 15944730714125) (lf 1080992562758418538) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 7453178234893030866952) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859779) (lf 3211569))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 127555161342088) (lf 954875276826345516) (lf 127555161342088) (lf 127555161342088)) (node (lf 6375989319) (lf 6493974571253223391252) (lf 6375989319) (lf 6375989319)) (lf 16175177963)) (node (node (lf 14027202705) (lf 112155286667275) (lf 14027202705) (lf 14027202705)) (node (lf 3691405351) (lf 1117024657037197364) (lf 3691405351) (lf 3691405351)) (node (lf 1761367) (lf 7969885240535582031904) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 1677893641) (lf 1053954472319729740) (lf 1677893641) (lf 1677893641)) (node (lf 105015911309471) (lf 9150666047623862812768) (lf 105015911309471) (lf 105015911309471)) (node (lf 990912328639266970) (lf 8560199085085080240196) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 990878240020267148) (lf 918817891967991832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047094341) (lf 7453340364479616499720) (lf 7047094341) (lf 7047094341)) (lf 57731273252903) (lf 3350935))) (node (node (node (lf 112159850864778) (lf 3375481) (lf 112159850864778) (lf 112159850864778)) (node (lf 33538124898317) (lf 1080992560946429996) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096337) (lf 7969903248337021779988) (lf 7584096337) (lf 7584096337)) (lf 132507192090799)) (node (node (lf 7748434236364146507923) (lf 102263909990452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 9150566945342316298294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 7969885243834116915238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130791)) (node (node (lf 720660063086346376) (lf 1117009265149542484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4765294659) (lf 936825696562053132) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 8781695125257353756746) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)) (node (node (lf 12819095707) (lf 8486466127796380549144) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 8560226073697495678984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805189808295) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 9150503880653881835548) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12249124497688531386436) (lf 7453178237092054122508) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2040041)) (node (node (lf 1433739) (lf 83565836697611) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 1053954470104891444) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7453205266386399789082) (lf 6107619411) (lf 6107619411)) (lf 132507192107217)) (node (node (lf 1237015) (lf 131950455947316) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 9150548943038434689100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288921) (lf 8560199070791429079082) (lf 6510288921) (lf 6510288921)) (lf 892989)) (node (node (lf 120407060603027) (lf 1080987065200279648) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758931139) (lf 972886379418288198) (lf 13758931139) (lf 13758931139)) (lf 123709622460577) (lf 3309863))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 128649974415404) (lf 15503646887) (lf 15503646887)) (node (lf 8707800064226900869260) (lf 7453376395475658784780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1071986469458690250)) (node (node (lf 3288604689) (lf 85770967089180) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1053962166686400564) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8560199061995336056858) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1007735)) (node (node (lf 7895918115861830975622) (lf 981886982677020730) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124061) (lf 9150566962934502342742) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867454570648) (lf 7453367415764194721854) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293443)) (node (node (lf 10478020865789331144716) (lf 1117024657037197319) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486466157489704943750) (lf 7674566185375712411656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906709731) (lf 3506485))) (node (node (node (lf 614411) (lf 3408241) (lf 614411) (lf 614411)) (node (lf 58826892337187) (lf 1080976068271767596) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448519) (lf 7969714097152671875092) (lf 14027448519) (lf 14027448519)) (lf 16175177933)) (node (node (lf 1812111379) (lf 123151745122315) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 8265060179407863906358) (lf 3691307031) (lf 3691307031)) (node (lf 52232641372183) (lf 909815091967901728) (lf 52232641372183) (lf 52232641372183)) (lf 135255098540210)) (node (node (lf 5972959257) (lf 1117004865827602443) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 882780302010253320) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 7674755370644922777670) (lf 14832853197) (lf 14832853197)) (lf 3260687)) (node (node (lf 2214846487) (lf 1035911484024455192) (lf 2214846487) (lf 2214846487)) (node (lf 7046995977) (lf 7969876220142187741192) (lf 7046995977) (lf 7046995977)) (lf 108203214755541699262988326) (lf 3547567))) (node (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651596) (lf 954863182198259764) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595533) (lf 7453205264187376533526) (lf 132505178595533) (lf 132505178595533)) (lf 16175194287)) (node (node (lf 29139004497941) (lf 116557292929076) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 909818390502785062) (lf 53332287348821) (lf 53332287348821)) (lf 2023639)) (node (node (lf 972865490711134344) (lf 1035945568885194763) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277955) (lf 792721503199559712) (lf 13356277955) (lf 13356277955)) (lf 12913153249393756454942) (lf 3277083)) (node (node (lf 2214830105) (lf 9150593950447406153752) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221763) (lf 5903624713299868942348) (lf 120410282221763) (lf 120410282221763)) (lf 9076843046387410583718) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 1008894837687255184) (lf 9150593952646429409308) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 114912724082885) (lf 7010483400919983849484) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459)) (node (node (lf 1433759) (lf 918817891967762443) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 981901273039798324) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 7453250302382673575962) (lf 14295916739) (lf 14295916739)) (lf 132507057856721)) (node (node (lf 84022336846697872777953286) (lf 136347495333899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 9150621000632472748108) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 7305793455477668479024) (lf 136903762043093) (lf 136903762043093)) (lf 16577847487)) (node (node (lf 120409073868947) (lf 1117015862219309152) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 5460866824533992112136) (lf 1630279) (lf 1630279)) (lf 123709555343520) (lf 3244331))) (node (node (node (lf 1237127) (lf 3391851) (lf 1237127) (lf 1237127)) (node (lf 1908903) (lf 918834384642424876) (lf 1908903) (lf 1908903)) (node (lf 1695823) (lf 8560199054298754662412) (lf 1695823) (lf 1695823)) (lf 1071985919098699946)) (node (node (lf 10805715085) (lf 1053928081825431563) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1053965465221333044) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237781) (lf 7453250305681208459296) (lf 121510599237781) (lf 121510599237781)) (lf 1007715)) (node (node (lf 1677910037) (lf 1053944576715079738) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 9150666042126304673878) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844703002698) (lf 909831584642318398) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178761)) (node (node (lf 121506572230797) (lf 702645108243398680) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294601) (lf 7010528434717234380808) (lf 4765294601) (lf 4765294601)) (lf 1941737) (lf 3440955))) (node (node (node (lf 1663115) (lf 3506545) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 1080980466318344236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 7453277320681902964756) (lf 16040714439) (lf 16040714439)) (lf 62129856897103)) (node (node (lf 10403094675) (lf 131948911886347) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 8265096208204882935862) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 7305676356389798494246) (lf 119311441748119) (lf 119311441748119)) (lf 2023543)) (node (node (lf 119307280507029) (lf 981901273039798283) (lf 119307280507029) (lf 119307280507029)) (node (lf 516129) (lf 666609718516678668) (lf 516129) (lf 516129)) (node (lf 15101304989) (lf 7969930297422576746566) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 6375596059) (lf 8264961083723387158552) (lf 6375596059) (lf 6375596059)) (node (lf 7047159817) (lf 7969885227341442498568) (lf 7047159817) (lf 7047159817)) (lf 135805324288199) (lf 3260743))) (node (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 1035927976698888244) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 7453277321781414592534) (lf 132505178579089) (lf 132505178579089)) (lf 16040911055)) (node (node (lf 46732801122309) (lf 117653515960331) (lf 46732801122309) (lf 46732801122309)) (node (lf 450585) (lf 9150503897146556252218) (lf 450585) (lf 450585)) (node (lf 6510288983) (lf 7453277332776530870314) (lf 6510288983) (lf 6510288983)) (lf 16577650871)) (node (node (lf 50031738724379) (lf 1117010363385823243) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 909818392448942118) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3440925)) (node (node (lf 53328528744465) (lf 9150666008041444212760) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314768067) (lf 7010429357724455305228) (lf 129207314768067) (lf 129207314768067)) (lf 66528037642343) (lf 3178833)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 6644129827) (lf 100059182432300) (lf 6644129827) (lf 6644129827)) (node (lf 121510062301381) (lf 7453232280287582666764) (lf 121510062301381) (lf 121510062301381)) (lf 109412288167125515646877738)) (node (node (lf 1187857) (lf 981868287690473483) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1080980466318344244) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8781442897289941483546) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587504)) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 8265105231896812109908) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043033) (lf 7674737344151785357360) (lf 136903762043033) (lf 136903762043033)) (lf 1949886)) (node (node (lf 8043618172539877081226) (lf 1117019160485757030) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630151012419) (lf 7453160220494521352200) (lf 56630151012419) (lf 56630151012419)) (lf 6913024067) (lf 3391789))) (node (node (node (lf 1677860873) (lf 3539307) (lf 1677860873) (lf 1677860873)) (node (lf 1450121) (lf 1053942375476805676) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 7010456383720266088468) (lf 7449747535) (lf 7449747535)) (lf 7315742765)) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 3557187605) (lf 1080990361923141684) (lf 3557187605) (lf 3557187605)) (node (lf 990910679573217428) (lf 7453367399271520305184) (lf 990910679573217428) (lf 990910679573217428)) (lf 679987)) (node (node (lf 48929945346057) (lf 1008918473160097803) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 9150639022727563657306) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 7969885260326791331908) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 121506572181645) (lf 1053925882802307096) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047159879) (lf 7231916385199915925512) (lf 7047159879) (lf 7047159879)) (lf 57731273482279) (lf 3211583))) (node (node (node (lf 81000833945388945089052676) (lf 3473779) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128655344099466) (lf 1117012562409111596) (lf 128655344099466) (lf 128655344099466)) (node (lf 62128917192783) (lf 7453376399873705295892) (lf 62128917192783) (lf 62128917192783)) (lf 13503516619794991923246)) (node (node (lf 12013723795) (lf 100064618266676) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 8634040096878999814198) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 8781442903887011250214) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679)) (node (node (lf 88520954912905) (lf 1035944471856726100) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094042145) (lf 792710508485935116) (lf 4094042145) (lf 4094042145)) (node (lf 8265136760400524181660) (lf 1044943972181196870) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211543)) (node (node (lf 10805829787) (lf 9150503878454858579992) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 909801897828368392) (lf 1663051) (lf 1663051)) (lf 127008828350631) (lf 3424585))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 1008908577555300404) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 7674755344256643710998) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 62129856913457)) (node (node (lf 117108257235091) (lf 123154362794036) (lf 117108257235091) (lf 117108257235091)) (node (lf 991285) (lf 8634058113476532584506) (lf 991285) (lf 991285)) (node (lf 5973401625) (lf 7453376411968333201450) (lf 5973401625) (lf 5973401625)) (lf 136905708339416)) (node (node (lf 85231410240267290920763402) (lf 1053962166686400523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 936842188833816618) (lf 15235375299) (lf 15235375299)) (lf 1585320401457315920) (lf 3178785)) (node (node (lf 88521357631641) (lf 819740897712701468) (lf 88521357631641) (lf 88521357631641)) (node (lf 8634058123378647646346) (lf 7674512144379207122956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16175145191) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p30156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3e01880b51c221e3c40f8765022e033471ace3518813a1e10c804d04f60c2c12b879710ca1e2c018827b1d86384273ec1d500620b5473e4749815601040118d2f00a2019c20184231a661d2469b47f78082008c7438d2e8e933ad421e857b0e9221d43fb82a508d53b4600a801b07513a160258ed08f8b3a1408f87650f8a0d12742c5691d0a0d12769c58f09050ebe01d83ae9da3061c767c76f04ad39ee331871e8edf39ec3b74ecd86aa33723e2c81f0f893a260558e888ee31dc43c74ecb83a63b261678e209d8f0d5467b47c1850a07541858e11068a1e2c43287c09d8b0d541ab8cb89d870b2c1668c728fd71f1c3f54ec190ea1da275fc2b30656363a75eca2905fe297a75dc1e101393ae609080e69ccf399c12b4d8d80aa3632751c0311d453ade05e8e2e9d6b02cc21e80808e9f1d3c0404e8380623a0a759c0c71d63113c04e4e19806e38623adc8470eb53abe0168e0e9d5b02ec0e447d39c561f4a755c1a104193a461b58e909c6f38dc0404ea984fe3842753c0c71d491f9643b87e49d4b0154145809c87fb015c1fe4ea3859608a271cc0811c720462200c05708013a8601c828d01393a6e0ea804b1d353a7e1658e109d3b0b547104e9b81a20b5472d4e9984ae003c0bf4e97803e018274ace5d0f2d1d4e3a980809d2700b409c81189d23185c1f44e8f86e216ea746c2651b1d3a2e3a480809c2b38541124e89827a3882742ce850101216e43e885b0d813a1e1b783a69c8704e405482791c4300b4721881f0f1e088c00780051c41390e016873f0eca390a71bce37044d3a163a787c3908e1f0a741c0d103a6013418582d502fe39f471d876c9c4f004c0408e270e4d3a0640f879a8fb71f1c3ed4771903e1dc273fc74b010139f606881168a73123c2b085388f6b21f43da4e7b908e1e6273cc2531cef017473ac79b103e1d1a739c051017201923e5c86b0f9539c6388886910fa21ea39ac7351005204643e881090d721b443547518ea202023fec87d0ff9391e01a8e469cdf02dc71a487990f21c42736c451013939ae05a8e4e9cd3021c04680649ccf020471387949ccb21d43c94e63843217241144e61810238dc7084e5f90ca1e2a72ec8650e75395e0188e569cb700bc0408e39023d1ece44387b29cb303142c782148f4f1e543d382a69caf0084020474390ee1d0a6c7c6c10e22363c42c487f90fe1c4272ac04d0062086472482530f12394e43b87949c6f38dc3c54e5180623922727c05100c939363a680808fab21943ea4e4b8f1e207c3ec4e4984320892723c135008939161b584cf07451cae017801f014204f47074725805e02ac09e80810e921d34392872b0e6e1d84721c0410006045a3d3c8770f4d390602b8e3f889a027271ece3901011ea63d480809c7721943b04e398ec238de432874c8f531d3c2eb81168e631cc43d44e3580a206e4032475d90ea1d72707c0410102383c39b4e33908e1dba70ece1d0f0d38c60e981169c5f00d40224e2d90ea1e1a715c8770ed538a6040876b1c4f21dc3a5419d80a60672712c0d50259388e3b188470f19388608b80411c3f1d7470ec8750e6d386e43b87569c2701547094e1982b2011270bc7310f1d20de43e88369c2b1e3c04087310ea1384e14a825c9c2308641114e0f90ea1d22706c60f0e01214e34387338e66214a0cfc053033d382e28684670bfa1212704c5590979381e28b87028e6b1cd44384e0582520baa701c0630869380636c85fb0df937fe0bb81aa9bfb18e438a4dfb818a084a6fcc6df1be30e7426845838e22160c6f8887a9bef1bac3814df58dd2147c3814df38afe1ff46f8c87d104937be1028103038537b624985191b77156c08184be8f571c446dd87aa9bd7153c38a485d90ba1b026f4c7770fff21b43ff4de78dca1c6a6f2c6e70e01203e3fd86ff910e203a302c6050dfd378e26887fb100f221c4034de190da1eaa6efc29704b5377614a82589bb70a4c12d4dd98ab219441c9842a9baf192c2a783f30855121637e857f10d621b4413447b88f6022c2424dd58b761c4c25e4dd38da613c424484a89ba3006c1ca4dcf86420c9402a829504b5373606c810489d30ddc2744dcb81aa04126e4cdc917ca0eec5eb4dc99b8a2f9c1df8bd49b8f022c04c820e9b8b0f441dc8bd89b8700ec1d486f3074d370601a80bd02be01126dfc7d70baf211c3b145d1875217442eb86ce9b7b024404a801c9b7721b443f4db98076114c1d34db780761bfc37386e9075d36a601a80c51b5136d605e81e102b208326d9c555086136c636186c909c936be37387049b5b1bbc5984dab817a00d46d4c1650089085e0a980d5020d084610b80870421369e37287029b4b025c1094da381860ab2274c05708a60fe2271c4e90d8a138a6d0c58d0e29367e2278d9d80760dbc1d44d9b806a113c1d44d99889e0e9a6cbc55d0e29365638583e30c7a364e29b8d918e22203c6c7c88710f1363614b825c9b171c2c31e83e30c39362638586451b0f09b46c2c7110f4221544404d838aaa1c526c0c6cd0d8a08bc1754d7f8e160f8c29d4d7d8bca35da6bdc0db01ca070a24cc497093200726bcc643054a1a3219fc70d056a0cfc194830e9aef0a4c1184d758e16158424785369ae713dc2308d6a9ae319042074d6f854a190c13646fd8da21bf26b6c46308ce2c526b5c39d07b1) (ReplayFast.packedGroup 6 0xc411242278062089a08fc02f023d04660178118823700bc08d411d805e047208bc02f022d0f9e02783e680bf012402f484b88ca35c2161c6d5058512b636984ac89631b4c25844af8da612ba255c6d30955095e026825687d3013c1f4430f8e1a0c3a29dc70b0a750c56386831486271c3418943118e1a0c42254c6d3095109560268254830b012c0c24849866635ba423c86d10b920c64368830901721b440547df90da1f7a420c87d10c11fbe43e87ee8f3f21f43cf472990ca1ca23acc8650eb120ae43a8e8a8e4721d439147cf90ea21023e6c7cf0f991ef63e787bc8f631f3c3d847a58f9e1e923bec7cf0ef920a64158828902f20ac40b480d90562032401c82b10051fd641587f48fc720ac3f1477b90561dea1b6c85506d920ee42a883a9067215441947f390aa1fca3f0c8550fc11cbe443872e906b221c41a482d910e20b23e3c7c7109520863e388208ff31f1c3fc481f903e212240ec84710391e0e42387828e4f21dc3934711910a1c42431c8830e21218643d871090bf220438846c190c61b0242cc8610d811f4642f86c08e5f2164360436d8fa20db2009c72f00251cb639680128e531ca400947278e4e004a391c7230025376e0188ea89b7303440178e309b33156c6f745398e1614e26bec6e91c0d35de02a8dde8f7f01546ed479580aa37723c9c03b1b310fe602b83f880d70144035406780a2019a373c0391af90fee02b83fa87ff015c1ff4231807208c212dc05504b5097602a825c84b3015412c425f80aa097a1d4c03b075104b601b812c826300dc0984133806e04ca034c05100d104be01b812e8337014c0cd419980a606621d5c03b07550eb601d83ac874f00ec1d346058dce18123b0c3771b711d3601c8d7681030194649876902ca33b409a81e3016a00d402881d3005e337466c8277009a393c03381bd0ec221943a68081086e027414e8cf3087e33ac3c3c4270e291d8606881d3005e1d8408c84cd899a33ba3b4c0b51c5d1d5e33f868319e633ac075c29d1cd901963df80eb00ca33820a1c0af039a086402582790062033c0a181a30042395c1af873710ea1c8c3b487870f26004c77481811c923844129859f09220c343ca40659a2a019476a41498aba070a032ccfb043232840258d1504f2389462d8065185202941318025034e39e2032cca11c4a316c0678cfb0432012c68a827900622e1c5c28051016e1cec5e380ab0042052409a8e570e6e1ce443a88770e461e1c3c987570026392470882530b3e1b84163826104ca01940d0879b81f60d0e2468d8e8293389462d8ca10e762f1c68a81e119f600dc0988ee5034205240eb8d368293008405580cf0432012c13c80310f36052469a84d91a620d0c69b479b804202ac0678219009609e40188b87170a395c39b88750e461da43c38793002605fc0c08e491c22094c2cf8491061a0c243cac6e11d191e2e32887148e7702dc70c40eb8f7e3b5c74c8ef301d63ad439d8edd1d0d1d2e61984d9185d1cee025827b19b22ecc6598c1f061602ac0d2801f04c639da075c0eb1d8d0d0e22380811c2a1d2c43b87270732004a075ce2503c209ec01b804d1db631046498ba7181e008401882190156098c12987970f36219440f873b0f161d1c7788e1100ba04d40758343025a006c3ca4edb809a389413d81d506163bd410c8edb04ad3bde5cd81a717313bd60268c1f18a6098c06781a704aa1dbc0bf4e2583c200dc0a98e249d333a64779cc9d19ba3bae67b8ed980960c2c14282191db13ba602580cf034605fa74cce991d8d3b7e2d6801c9d3f192c38a47a190aa1e8274cce9f1dbe3a6276cc2570f2e21947794e9f809a09ec76b87bf1dd20864775813502a63b64432879704ae0c2c5d38c411de2387474f4ef38f163a7e0188e9e9de302ac72b4eeb8432078405b827b00a200dc09680cb01aa3bac5d38c410596051c03389d90c963bbe2d286349ddb109c6d04795843200c402687970f2a219443b87290f161d2c0098e4901020e642de843707523292775c0b700a23b3c0d080649dd302dc0268ed70f7e2ecc649802d015607541858ee9026a054c6298021019e010439b88750ed205fc0d08e4e9dd30c2c0ea81e1016e00dc0968131019603546298021015600b40f0804d041a08540d0817f0eda219439d8041029233b426c858f19ca0ef46754ee5816e393a76bc7bf1dae32747728cdc9dcf00dc0f0815902593b9667b828504323b1401b81e102b236d409681a101963b3a76bc7bf1dae3b940228e869dcb011476f4ee39dc606940d18bfc9dc730640d38c4a9dc3013418582570f36207c3a38ecf0006017276fceb51dbb0864026803104f60c2c12b879710ca1e2c74f4edb8f2e219476cc78b006209ec74f4eab84a61e6c40f87471d560172767c04d03aa0c2c767817e9daf011474cc35919651e062bd8cee8ed701343c18781108e21dc3cc876b1d3139de73b8254808b00dc0ac80bd00891efe3df8ce11a2a328467d8c7b0ec63b561b08cba8ec7086406881d3009609e401887631852098c129879710ca1e2c1678e108ec709e401882cf1c221e344238763022e04dc7378c5a8f7f0d5464e8cdd19ee31dc02581d506160a1410c82d504ae1e5443b87bf06893a1e1ac8cb69c6b3a1c6368ed5016a04ec09b8e35191d3b5616a81d904f61e3c75ac359191d)) (q (ReplayFast.packedGroup 6 0x109c0334149823201a421287310e8904663988c7e804f027c717401380c2086413b80650052004c60c8bad04c6094c3cb8e811cbe1d1c11182c5004e1e9c3988c6f03d20354096402798323b8c0a48c4a802708640188277009a39545cc826310ba094c2de87971d0238ec72f874704460b1473a8e25173e074c06881190ea2131c1d0843717a60ebc1b2836f0026009c5e54e7597323bdc0a48b9a9cc71f343884e559b8202f471781591cae098c72a4e578e62302272ac21904ee094c74087470e6230e46048025034e0172722c29d1c63115c04e4b29842a27ce2ab81c68293009402e402980c201940148149175a02d471787a782aa1a0a0a4c1e3016e06e4106815f02a61cc45cf4029805205245d6475984ee1e9c1294149816a05223abc1d7199d1a0e3988c6e8053018405b86830e622e7c7278067037a00a43ab815b0e2a2f745cd84290c96193c5e584c5094e2ca23abc0b70eae1c52014cb9b019e0a9405b821904ee094c3cb87591cbe088c1788ee5034206f407c80291bbe2f2a341c0b700ca078c02880611cd6019c0de89f302b2059439886830486320464286fb0e2a192c327870716991a0e01a868304863212341c6830cfe31fc0758c869b9b075c6e4c4470ea11d163c38c7e8e630b3c395cddb1c4636e2264c80d10b10dd6182835285a71bfc2b18536859302ec72442a787aa372210bc2531d2a0102030c061042d095602e8e7504a5085e1b08cb2829339ac040c14900cd01860328081183e0294131806118a6069c012805d0e8a397410b8bb3028e010210bcc1f18a6009405281a700ba1d1471d8759019e3adc09a815901f231cc1788db880c3307c052826316ee2dd413b8dc11766007c10b813502a605840208c7319da1cdc39c873f03a6034439d875d1cca1d0c39882c905a6046412a825300c20a9c2648309043e19046c74217803e029413181e304ee38c40418085018a33ac3958c7301aa389409782e1042e068402e87451cba01040a883bd19da1364672421781aa373410882170926154c28a86cf097a0dd400e472b83a61cac71ac43d19dd38c600f820d042a068402e87451cba01040a8813d19da31cc2c780d5025e33ac26c83bd19c9020604082c5016e01940f182771cde314c0678e35026a38c405980ab19d62ecc6d4815919da31cc6dc875f1c36394c1518253000a39140d080fb094e338c724c42300cd391605b8e3780d23bb41094e31826a033c16280b700a2078c13b804d1c6e2ecc01080410e6e1ce43ae8e1b1b7231cc0ad8ced1c6206f40348555042538c609a80b71dca068471880fa9c870dd41b986ce885310a40334e37826a0b140f1803502b231cc01781d31b72175c3a78437069e027271ace6f18a602dc77281bd13e62ecc0a389bf0e29387e0eb843d1c9926fe3ab80670c960a944df49f3816e38ba3abc0670c9e192c4f9473b8082387c6dc408181022ecc032873b1cde314a39dc0ab016e033c010814700821ce470d873b1dca06840de80fb0eae31cc0ad8ced1c63129c6718ddf80ce10a438a4dc98b7233c239dc1e31dca06843ab8c73025a04c406f83250e751d5e01081470156010439c8e1b019e03e439b875d03a60bc408b473b86a60a740a1c6ef0e31020603281e31cde314c0678035016e014413b8e6b03421cec63981d3026e020403980b319d636a41218ced19e21d5c0a184cd899a04620a1c75f0eca38ac40f817f060a0d4c14e865b19e5019603282c51b92050c6ef4e15834e381a708c863105215fa0a1c1431d8e33ea6f7c0c508f937760f081a1034e31540a980d51c2134c63fa88629a2b122c3b1c38909510bb60d08db48287372413c814300ca0b1410c8763181e098c17682528ec7086413c82ed0ec51fde72f8dda8ec7095c129830b04c630a20a1cdc9028634547758c9c8287050c6ee474989063bb423f445d9de239bc62a41439b9209e43b1803100ca0b1402682191bde38c45e38b85170e328465d80ab10ca07340a18ddb18f6316c3c4878d1c2e00dc72987830e7e1d44129843708ba04d409481570fee34d41e08d3088bb38540d0814d01561d240fe80bb08ba34ca718c21904f20b146ed87891ca6095c1858eb49c2b03547348e119b9a04bc37b82e69bdf0b147088bc71bb6385c39f8e6f1bde316a708c2c5043209e46ed87891c2e394c39f825706162e9c7378c411bdf051c77847638ec637bc7628d149bdf1d8c6e48065058a37bc65b835919f537be6f78eb51941381e06788869bdf086413c8ddb0f12394c12b830b1da91d8e6e48065058a1d8c6efcd15193a33dc140830b0432095c176c7971cbe088a172c2e50d8e0bb23b1c7631bbb0d5467d4763816a38646e48e3518f61d8c6504dc99d9a33823a4c02d0e911f160ee87c49b8b0a047704d71806238526b7c0311c6d174601d85d08e570124395488785023b3a3e0c0310f8122160278e909107112c2b94881850a3a6a43ec0331cc521ee2218e4490ef17d46e4487580763aca436c1cf1d2521960e78e4290c3012474b485d84fe395242ac3d31b89010601680408c3b1c2430e461f8e12187a30dc7090c35186638486188a6f1c2c29b417f809605fa111c03104450186024806084a701341294181809606020c3c04b030d0176024805c87cb013c1f243a380660e8a0c1c04b030508a60188228844b) (ReplayFast.packedGroup 6 0xafc245830f043a17143ad4261817a01940308013192e09e4130826305db074c12a426383c639bc62a80cf00a202f40258b7b16fa00c419e82630446089c002821d04360bb473f8e1b1c563b9412181a11a1e06040bf80f901f61714195830f09161d6a176c035086e027414e82431a22170c6874263817a1e342eb811704a9098605e82cf04ab386463a401380c209e410c801304c6094c3cb8e5f04aa0bdc6ed425580c2086413c801304c6094c3cb8e5f1cba029402c87591bb60d8416282cf191e31b47128c4104c200945d382ed04a9004e3ac8c0f0f1e04d47488013029a1da45d34e91826a02dc7378c41028e39e67178ba68f1f0d843c74e7582aa38ba3c7c759181e323c03080650f1e02dc7278067037a39d473c478f8f1e02dc74881db19593a4e340865a8f1f39bc74980ab0f1e2e9a749cc41016e078c028804d04f200c43c78ba71de21cdc716882b1bb610dc1678c6d006e027414e8cb1089632b23c7c0b70f1e3a4670c8c6c8f1f09e4167878e9d1b16e461b49bf83d20354096812f058a13645ef8ddb137e2f4a743c2cf1b7138de159830e84ab098c12a4db38ca236ca030cc9300c2336270fc0bb0046392468c4c5f804207340258c5e99a333443a44dcd889e11f23a4c0b70e91334634b871498bf02b413f803100821cdc42e882a96c7205c29b4425817606fc212806896c31ecc43c486186de0e52009c013191d217621e8d288ff3133c08f479b813a0a74696475b8f7a1b023acc36100251d1e21e8bde8e5b0b141a944db89b60d4a10bc75b0e5900a61b783ae8027018410c827700ca004c0558029042e3064131801f04a61e5c72e8b710081085e01480130156018413b806503c6085c04480c50e8e04d416887370082098400f81531cad1d1e055821904ee1e6c42e87f916c2098c12987591d021d1c231886096c300c4026813d181238941628ddb186a27ce72f8e1e90bb086413b89f304c62174732825290bb1d040558263003e218402e8759034e118c632479b83c602ac10c82770f361d2c39b8e2d1cca088c12982c504c6389472b474b8082007c72b8c3101aa0f4c1de874b025d1e6e0f1827704c21e1e39b82d184323342130c0ab1de2010400f8bfc842f00a400980ab00c2086413b806504c20b4409a81531cae098c00f821685a3078c0558219006209dc0268e3705a2054409e8c331812389406a82c5025e376c26c8c351c2e373461742d18432078c71b80ab1cae389406a82e105b20b140978ddb1c2e1cfc02080231856390c1688c3309ae16cc36742d187ae0f4c1e08c37186230bc22784dd0ba10b1e1eb83d51866163c61842618052004c0558061043200c413b804d0f0e04d4398885d04c209941318b6116c62ff406780211de21cdc39c8e5d1c5a39943918e1b0446394412b859f05a20b1c3cd85bd06ca10dc1cf83a9185d1e6e72681750f35217609a821904ee217412985bd0f2e397462f478780521e1a71bc0ab04ee0134131801f1d5527ce0a38bfc8f0f01940f1821513e60832014c0130156018413b806500521e1c5b8c04d028e312c09a803102a204f46668c6f03d20354096812f058a13646678ddb1986075c4dfce171b911e1e01480130156018403289bf0e6231bc0f487870176332c5b8815707a63332668ce2d1cca0dd61118257058a0dd25b8c0bb1996035409682c51bb6385c39f8b708f0f1cc463780d5015633440ab8ccd1c9e06fc03383d30f0e332a668c1e9006e014409682c505c20b646ed8e170e7e01040118cbf16e7390c00e4b718082008c1ea8cbf0b7233423b7c17f0ede095a4dfc02900262dcc5b880ab00c208640188277009a312c0678ef100421cdc39c8e2d1cca1c8c70d82231ca2094c12b859f0dc20984132830d137e1e6a040c0811c9d16de123860f0b6e16c431a89f4937f06840ba8e4f105602ec665843d199d00a6009806100ca078c05b8029026a26fc62ec1b9041926fe0a38135016e078c0a88c671dca06f410a858f18ca1c5421483c918b90d0e22b8d9c805302dc0f189bf005206e40a981610e62320471b83d3023100a64df80b70686385c39f8ef11d0e019c3988423187231940ad8028868726fc05b8219006209dc02682231ca21b842de8731058e317c39b87391cca386c129825704c209943868e4f00ce06840de8e8d019e008407c872301f61b541a14e8d9872056c63383d30f0e319262fcef118be056c61c4c5f9de23a1c63383d3078231946cf8c5e937f078c4df4e8781563bc4020802318b90d0e2cf83429cf3194421585b9048d26fe05b89bf041a0854235c5570e2900a61e98c668027018410c8277002611ac73c8029183139e610c8277179600a45cc4bcb826a3ada3fcc21904ee30c4014c263005111ae009813508d61da45d6446b802602dc23580b31d0e2f2a26dc29d0e3111ae05b806500a2004c09a80611d0e39bc5cd8ee5037a019c09b814b173e2f743c380370806078c0188277009a2f6c26d82c51bb61e4470b87f91d1a2f8c340843f1cf211aa746c29d013a10dc3a88e8b83ae2f7a26dc12d0262038406f84db0ca21b3c2d9842a9d0f02dc7234e798aea085273bc5c7087635c2014c2530f2e397c17b822280270184009809f014a00a460c8b991c32395a5e5cbdb1796393a73ac1bd0f0d395632d8be2979706f43d3c7150743))) (q (q (ReplayFast.packedGroup 6 0x7c016804b17861cdc39c873d10561d0c3c1843700be07f4201857508b611f4675476d802633640138bb30f020a3c061876d050633cc1568695054f0a9c675476d8026009c2148c1f0eda1e023e7c6990e291db66498bb301860a3c0508bc30e6e1f3c15682410cfa33c41ea8ceb0d2a33cc3b6807d0cb51db65d9802d00961db44154bc38142007c02044cd8142007c0d081a5034e32cc62980c303c613341064781804e2ecc2148c1f014233646498ce10f021e6a153c3c9054e338a3c0cc9319b2009c5d98429183e028400f80130f020102436c533030d1e060d28cb3018633840ea8281014200b40258737105621b41568e3519d61a543c0486d85221e06679876d889633ba214c013017201440138bb3192633643b68cb301521da43cd8ce1051e1e04011802119c6314c7398429037e1c523c0c0a9039a00b402580410e6e1cf472e875d1d821e0c0fe878118e6034443681810ac233ba3c0c03703d2027421b8e4d050633cc052878119d52d8e2ac87148f371e3c39b804100060014443478f86160a047608e650f36003c12b476d8026009c66c8c930f1e1db467080eb851e02e40758e7290bb0194156476d81722ecc73981b918a6033c010879b0eda39740208067015a33ac211824119c60f3c678479b861607540bf478f80261da60d08e72899b05840a98ced18e603440e980410e6e1d7426646658c9e365a26bc5a90c69098e38389ac84c3199404e40eb80ce0ab40de80658c9e1c52022c0bf1c5d009e11f801380ca004c66e8c9d19ee00c413f804b008a04d40138bc3029a054409e81471972349c63b8c5703c639bc71280d5184a0b1409780a11bb634a426c8e1703ae372468e4027826a009c09a8cdd19ee0864025827f179632e40e68145029e04ec62b8d2718ee03540f4812f1a52090c26c8d2b1a3a171c2238d70808b004c64e804b19ee337413f803100ca01145e1873118ee07a40758cb9039a02a41308c25003e069402087370e721cf441587430f060b4421b805f03fa0224201857508b611f46924261815207340f4804b04fe00c413080bb1a4a317c1e98c571a4e03540ab812d058a2174730426180a202a40e681e9006e012c13f803104c63474130882b0e6e010470f83bd1a49098e02880a9039a012c13f803109ae349470f80a5008234b439b82631055135e05481cd03d2012c13f803118be217462b875101aa385c6ed82c507a604cc26c8d2681d733dc3988c7704fe03ac04f8073015a02846928c2500a2029469684d71a3a1d662e48e510f221f1c32f45b18e661f4226bc051014a34b467b827f089e135c2de8e510f221f1c32c867d0e91135e2278d9f075a346426c83cd1a4d03ae10c804b006203ac612801f00821cdc39c8e2d0e86386c6ed82c51c4a315c06781a70e4603ec02f8365094a100c1c383951a3103ae0f4803704fe00c469480b700a2012c0eb80eb086e112c3cd40eb90561cdc02080211cde315a052c1e9006e03aa022c013008a32e466e8cf7193a01943988c77014a027c0518c25010338bc0aa808085db16f41d440a599ba32743988c771972073402580a502aa057462b8d27019e068c26b81c10086055462b815d1a4e135c6128025006a09fc1218d2b0b620bb41df8d1c8b6300c473f882b1c361dfc07d850303f90bb66938d2b0df610dc17680191b6e22fa26bc03504fe00c402880b505da20ac3bf81fd0af234a2176c1e9086e027414e8d2d04c7112c6944261886e11243cd40a599ba32743988c7703d232e40e68219009609fc0188769184a0694717808b018234941218d2b014a39dc68e40a580c2217426c882b1a52349c3bf857903f90186097801b074d01160098cf719ba3274398804518ed004e03280610026029409a8261177605340a8813d028e32dc6858c7518aa078c71280d505c20b6409784d709b21b3c67f83c30b62343a130c135192e012c13c8bcb196e02bc0e68145029e04ec62a8d0b18ea03540f4812f025a13641628d0d19fe111c6b785c70486343a052c013014a0d8465b425596c20c3a052c0610026325c13c806503c6098404f80a50156308c5dd805104aa00d43ac82431a1e170c2e38d111c8a33fa130c06500c2004c64b826104c6308c3c782ec894f0dbc1d342ed9776007c02087391c361d0c39b8ec104f23b2c63a804b00620cf441582ed02b6054c6858c55019e069c0c0817f01f203ec02f805d09160cac15f84a70c8a0c3c3dc87bb0fe6205c207843d0a6d0bb6018827900962eec00f80410e6e20ac21b8e2d1d9631d40f182ed044e16f45b1812f00360ebc67f84471a192d8e2de8bbb1a1a10f42238d0919fe367c26c8cfd079a342a176cbbb003e010439c8e1b058a04b471280cb18aa069c17680f884c7004c0308c9704c22eec03282630f1f075c686475b85c20b6436745b784f2170c33f865888bb0db43e842ed85ea16da131c0b700a209e47658c75006e078c0258031067a11747378ee50e6e1ce462a81a11d8220ac70d80cf004206040bf843701f203ec245832b013a0afc14e830f1a221eec2258b6284c3004c64b80bd05da004c1308c2300c2325c032833d1d6e05640af8c7504c631523acc2cf1b7209ae711822684c700940d380cf16f62df413c82cf1b721d7c3b287431c3638ac70b824300ba03e407d818102fe088c1138d0f04d6) (ReplayFast.packedGroup 6 0x10dc167830918d9034e08c80d303ae072c147827f05a21cdc020801f1869046606980eb0ead034e069828f04fe013401881790232021c063839b070e007c0108c3117fa0f4c61981570e9630d439b843d10550e1e13f8386873709fc72b801f070f1e1c020411984fe0a3c1c38737023207a4168430d8f560b0a08cc27f070e1cdc7168e510e7a1e0c39c8743006201344158e57061a007c0d281fd00be0ab422d824102321a543988c850b86321a1c3c0410046007c6158e571d1a0db61e183d707aa30bc6198c3106de13643c9417981a60a3c13f80c303c60b441698737086e010400f80211cae2ff4452830881a703ac1478051017209fc018804d01a61cdc4158437061208647328257060a38b43ae8ddb058a0c340bc87470f0105e614780b9055a05e41a9430d9d9631ba184c03703d202720bcce69037e019403340d38082008c05c828f1ce60904033855d01a6377c6a340d380a20f54069827f1d961d12069c03703d210a2040c02501020a9c0698ca1181e007c02087371c5a2252069cca101a632841658ddb1c2e1cfc02080211cde31020bac6ef0e39020601282a704fe01340188013010202e406180c7099a05d46148d33003e010439b882b087a34da0bac4cd04fe0864185839b04ad020601282a704fe08640268031002602041cf81d5099a2e145c383091852007c02087370e7238b473287431c36376c7288257058a1b84186817502f2389402f872318b6167c07d848d070e1f44697836d0b8e16e469c430983aa2e1c5c284cd04fe08640268031053e01647378c5b019e008402087370e7238b473287231c36376c728825704a6167c370830d061205d407d848d0e5e1e741398e730c7211760de8714873f004c1538025010209fc10c804d006211741cd82570e1a0c2c1868b851852007c02087370e721cf4716882b0e86386c3c18ddb1ca210dc16286e1073e316c7128cbb034a017c0fe84030aea116c69984810d2a1a6c69d85c31a710e7e760839e873709fc02680310f2e394c72e8e5f1cfe010472884370046007c1cd85bd18563674617445d80260a9c012808104fe0134018845d0df632ec3a38c5b1c9e019c0df87690e6e20ac248829110b91da602080231bbe34ba3a3c0cf0042068c02087370e7238b470d8ddb05e203e23a0c64b0c691bee028803704fe013401881e11cde316c01080410e6e20ac21b809d0522124669d844b1a6d11763b4879a873f033c0d387230302017c07d859f073e12441c3845c84cf192c6cb408184fe08640408c7b06161e6c12b81a10f2e3974020801f04cd020613f8eca804b0a9c0098081004a060a2bec6730e31098e225843d19621a546544025851e009404380bf0186031c5d68bdb039a1d1c1694025847e1e645d681cd043209fc3988b9f03d200dc147874117320694214876b04822f8416882ad0efe00940fe815717ba1bec2be8bdb0d321a5431982628e8307343a04799847e3a2c13f828f047e1cc45cf81e905a208643cc803717960b4c21b809d114a090401248a583d20a3c0a98215041a22942ab87150c8e0ab2012c755173207a41478b9b019e00943b780f9055a0c141a982e10c9a1c0477782ff13592f2e1478051013a10dc5a9ce8b05a52d4633e86588f3307a40d0820d02a639cc77b478f8b4a16ea3c0ce8718711dae14788a5055a191c33186328eaf07343ab474180a210a604e843705a50dd60f183531dce037c19242d384fe086402680311c9a1d4472f8e8106e9099e7398c0881030a9c13f8219009a00c40098081017e02e406180c7174e2f1c5d68b99099a2f6c18581a50ed61dbc12b878f03fa000c72987411cfe116c02f4081802602040c1c23f174d034e1ab8c8e81030a9c13f8219009a00c40098081085213343c0823f16a22d4c5e38bad0616221c6e2876b04ae034c133826903fa1e647298e331cfe21e416981828f03069411f8bac885309fc10c8429047e2f1c18581d51c2a3a0c12b8b9b173e1e6471287c3058a0d12214c05904fe08640d08429178e3bdc18582570f2e38ec73e8b9f03c2054c106442988521cc46da8c7a885309fc10c830b04ae1e5c72f8db50f010206153827f043201340188429179613340408bc7175a0c2c3b5825703fa1e647298e331cfe060c2b18bde8103020461483571831020615380811db21cc463d4bcb88520a9c10c8027178e2e644438e83019e2e7c5cd81e11787054c62e4b7784321db61858b7704ad10a615384290eda2f1c1ab8bac8edb09fc10c876d034239aa5bbc7971cbe22561658dda885310a40d082a704fe08640268031112a2f1c5cc830b03aa014412b87971ca638ec73f8e7d086e2e7c5bac0371d752256153827f0432013401880351cd630a418581d504ae1e5c7298e3b1cfe39f421b8c0903c2056404e832311291e067618dda8edb30a4771830b04ae1e5c71d8e7d1cea3022266c1d5039a32ea214c01305221c7a153c013192633640138bb30852307c3c0828f099a1db465982a7050633cc5ba808b018e33ac1ea83c9077a33c46718ce506de174c1d44b75850633cc0e680a1003e2ddc5ba80410e6e1ce439e8ec10e861e0c02e81fd04ce09a412582ad02fe060c43c869501a61bfc675857b0a6d0a9e009802717662f0c06382a69787004c6498027176610a460f8781099a02843b68cb3039a)) (q (ReplayFast.packedGroup 6 0x53c07d82d3051e078c10a858f027a0a9c71282e10e320d7634a82ac85a7004c0128153004e03ec16981e11db20d72169c0c3026a08542c78ed902a234d2153c151190103ee009802502a6009c0a780c3026a0a9c14781e3041a08540dd813d01f6035409785910a2a042207dc1e301f6320c0eb82d286cf1a4438c435d827a31ea153c27f0062013476c8d33027a31ec71282c51a6e27cc6ed414f818604d40a781e3041a08542ab81c7054e0a3c0288309086e0d740eb814718d10d7614782d2854f04f40a38c38829f09fc5bb814718b503ee63f843d1905009e0a9827f00620134012813501f6009c5d38bad039a051402f814f02762f744df8b9e82f3156c38a4145975a05145cd40fb82a6009409a8013018603ec0bc8dc1174e0a9c10a8da10d32017c183c28f05590a9e13f8219006201340e581e303c22f1c5cf8bdf0616034416a87c51d0905e60618219026a08fc5d38b9b054e06840bc81e3042a163c168c14b17b90a9e0618135054e017a160c6f10e31033e16080cf110e052c69a40fb8026030c0a982190062009409a82d11b822e9c5ed80fb041a06ec02f828f0e2a0ab43488be3087e2d4a02fc27f00bd0b4600980c302a608640188025026a094c0138ba7173603ec09b8b9f006e0b440d0817917962ca2168c0fb01860832153c1e3041903ee0e581e3178e03ec5ef4253847e2f6a0a9c025004e2ecc0a9814d196506f61bd83790d9d054e00980c3004e2ecc0128135028e314c0a8813d19da31cc06a81e1025e136467283bd076e0f0c6758ce319e2163c34d820f08f606ec0a4c4210e2903ee21e8071809a0a041858e66804b004c012809f00e2009c5dd80a9015a028465b8d090736308a040c2d51cfa388c1114071804a01cc038809f054e004c04080a9015a028407d8c8f1952303c0288149051e078c43a8ca507860edc1e08caf194632ac34d84230b1e11ea0a4cca10596376c3c887c71c9e06f40a487cf0559052604d82910e923344658867d195e170c32c40fb804a020405080ad015201b4039806f00e2027c15380130292306461880fb04a630a40f18e5701aa38940a9812f058a08542638ddb0aea1e3461a82c7903a15c2129c2190616095c3cb8e3b1cbe39f40c28c0881f72ff40678b771852078c1478021043200c416887551cae094c0d0876f01f60c141a982c51bb61e24393838518560db41208c3684a7078c1478213058e30dc34d82ac8293009404080ad0152027c153825306ce05241838cca829306e41ae814886cf094c012808101520a9c10c80711cde1db465d4253804a0204153801304a60a3c02880ad015208640368071013e00c40758c4b1996033c010868303d2029443a8cd31986172472887890e4e0d9c7248cbe8733390c1ca4253804a020405680a9054e086403680710062094c65d8c4b19960c2c067802104ae1e5c72f872906ca39441cc85bd04d2330a129c025010202b4038809f054e004c129839b8742117473942c184321db462d4269889e0ea2129c2190eda34ca040c01303060094153801301020b04129823f1732028c5d680a717b60a3c3988b9f04d238921c3c1090ab607121bac49309790d760f48bc2860f10943d342c1851e0864037807104a608fc5cd8ef71732033c05380a30ede2f6c5d6830503c60d4c134c2c50fee086a129c28f00e601c404f8051047e03ac5d680b117b61cc45cf81e9014a21d45f1875917a5086e0398071013e210c156867d0d2a39520dfc37505c21c6433682ac830b376c1628e2481030a9c009802500e202020bccbc71c0e2e6a040c23f00bf08643b68bc6804b0a9c009829f004a2df45bd8c970102086c0c28c5502f206fc611801f00821cdc39c875d0e863a1c02e805f18ea19141298cb706ba361a129c28f0186389415688a505c20c2410ec66d0e3106fe0bc818518aa0a3c64b8051017239cc0dc81bf196e087402080231bbe33f210ec1cd009600c439b873d1cba1d743c18e8703fa31d418484371c9a0a1c68880a51a1215ec6864179830a315464b81a11ce6308c00f81a5008232dc39b80c303c608343ae815302f1061619e8c97053e033c01080410e6e1ce476087431c36087407c80fb05820afc1298c2300ba017c322826d0f3a1ecc37f830f02fe06140eb848b0a6d094e64b802100821cdc3ae8e8718ea3974147804b0062014405c80eb061232dc21b81cd1c9a0a1c156866d1a2108760d081a71ce6308a10dc081004a325c153801304360904687421b99f60a141658ecb18ea07545bd829f0436315410e8c23003e010439b87391d8238b43a18223001e094c02e817f0302017c1838d8884a7069465b8ddd1c490876737825284370a141658ecb18ea07540258b7b16fa00c414f80cf0042010439b87391d8238b441587431c36088c1138437043a086c2e185c51a220a441348c23034e017c0bf818100ba03ec3228307091609b43d286c084d300dc02880b9013a0784129c357196d05e67438c748233115c1d440d38aba1e2a040c025002608fc5dd4025854e004c012808101a60464607801f16da2dac19e827f0432010439b8e2d1cca376c12b8253065a0ad4188826916c1046605c80d3023205e40e5828f04fe0b4208cc0b900a20a3c08c81798e6e010401180671946108c65483d5048232ba08cc27f009a00c4716882b1bb6) (ReplayFast.packedGroup 6 0x27242ec64b0c61210e2a881c6819b03340688bec907b00bc71c47f78b561f6637a86ce8f8b079406e81328eb3114c3ac47bb839e38f408e47ab83ce0c6c14a83528f4f0c6c3ca41af830606ba3cdc0b900cd1e6623f85948e0f149c3834797891213bc25547878aa61c523c1c55309791e06375836c8eff126c2a1476f81ae06623b6c49509791dae2a883848ed302ec240475986ee0ea23abc64d0d491d5620e847a8e97217c399868c8e931e7c42747478176019a3a2c37107291cfe30587068e73200c43147318dd21c0a394c54d092a12fa391c49509851bee1c984c28d8304a434dc6f709d5130624984c08d33217c41d861e86e71b242dd837307291a4624984be8d071bdc09482e88bc3169431745c58a9e13361f985408923154422d448d8ef6218a22ec8250afd116e0c8854288531ffc25544258c821042153c83510f106e624a854082a306e41538151102a1e84024804d0c7219344ce831311a1108e38c82638d8a15020dcc263130e06e44be84218a961c520dcc2a70372267421189990c761082211c423128206e44ce864108431084468442384c6261c2aa8e9e8843054440a87a10092013418943a18aaa0e120dcc151102a20ec326881304c6261c1c285550aa625044ae848b07421c6436186d70dde1b944b789a109e606e21d0c04d0ca6198c6c58998873f19bc336809d04120e6e23c859485a719bc04e42098412080404e415184c6261c1698151070b193438a4313854a09ba10dc29d0cf505464ce8263130e0b4c0278049009a0c4c4be878b1282190410d85450a821b1438e87190ca605441c2899882a3079c14e8263130e222c023804f00920134339809d0e2a188c61180bb02a2165210dc78b12820e6c10d83670e310e6e4ce8641009e012402689990736194c1c2c61d107a1fd41c2439b84361c621c2c46308210dee33d83678c421c52189c263130e0b4c025804f030a14ec4ae8487091e25bc377851509c216446cf84bc85a7012c027854b0aa60d9a131c26305a61eec40b831311661dec0fb43138096013c2ad855106cd0b4e13182d3062622cc2ae89410c8a2342189c26305a6012c02781f70eea1bfc189899d0c8225042a7855906cf25f40c2895c86270b4c387821b009601341b3833d062624c41a4891f05f226841b6c60b0e010d9e10d871c861339c437e42d385a6098e131871485a7012c027804905a622cc2ad85510aba25744be8941030a20543f982d085a7012c027833503ee1de43ba877d0fe61bfc169897d0e1614ec355871085a7013c024854f12820b462308410858f0acc18a426384c619344ce42638c72098c16382530ca22502129c04f0092094a163c639009e01343f9864911a22664384861f0d520ccc42f42a786662342131c639009e012441e87f50ca22504129c465082107de025804903ed086e37289a10de20be448f41f7866a06fe0fa81ac837321ac3ff86fd095217d41c185ba830b122c29d41838fe61de20a9c0310fb21f5470b8e4d001608920a8c051016e02720a5c54f0a8d052641987d0828f0c2c1a24145805e133c43d8dbf023d05062d4862e826f155c0e440fb85221a54075c4510cf5033e0f280dd0331029e166811680bf169c00e40458936152c2a0403f81ae077c0d98198804f192477740258332067407285408027004c0128027007e2eec022814d196d011601f8bbb026a054409e81471a1631d462a81e101aa04bc26c8cff01860ef41e183b71a12343c67e869b0b1e11ec107855d029100fe09a8044804f0094013803f004e027c01281351cf2029c013807300de054c01281350026033c0758bad00be07dc09d8b9f01aa07a4096812f17be0b142638ddb058e1e32075c027013e391c01240cf847e0512053c0cf014e37045d340a7819e009c04f8153004a04d4009814b051e078c10a80a71b82163c5ee821b0282397c0c28b9e814f009c04f802502a6033c0a581e3026a08340dc8dc11732029c5ed40cf8026060c013809f02a6009409a801301d604dc07d81e1019e083410a8557038e06fc1688b9a819f04dc02f80fb04fe08646da81a1019d04de09a858f04c6078c10a40eb804e0094009813704a6029c15382d301d62e62169c1e1026a027c10682150aae071c0dfc28f00a206fc18442a78026054c131c23f00bd04de0138025026e02c409d8c7e826f009c04f8025026a04dc7178bac826f04dc013806f013e054c13f8219004a04d4009814b051e078c10681a1037206ec13180d10ede0c141a986f10e321c5434882ac826f0a9c01282d318de04dc62542d3804a004c169823f173d0b4e09b8dab17350a9e0138153004a03ec1538c6f02823332153c09f026a052c0f1820d0372098c0a08d61014e30ca131cc7f014e30220a5cdc100bd03ee07d8c67026e320207dc14b028230e2013c025004e03ec131814d191d098e07d802702a60094131802502a6009c07d814d1db232ea131c27f029a2dc20a7c5db0bc21b3a07dc02702a6009409a8013018603ec1538ca9029e08542c781511955053e061809903c607846508c6d195a04fc0a78cab04c63b4a153c1471882030c09a82a719420a3c0f1820d037604f438a8c6d1c4a0ab41708366854f09fc018804d0596376c70b8cad087a07743a8414f84fe00c402681d905aa398207dc0130186009c0a98025026a)))) (q (q (q (ReplayFast.packedGroup 6 0x15d423282530fda1fcc37f8e6b12e21c6431187689cd71b544bf870b0662217a3b4c04f0092013431086731a121da461149718dde192402789711aea25fa49ac6d50e1a0cac42f48c3926a0cac19b88c2926b1b5431c885f0e1a192449a4e698d8e0c7a455c339066e22aa451c2a7118e18e44c58e690c921fc6276804f0092118c1c484110fe21ffc2588dd301e625c428e88a29cd319244b0498b854e14842918649131525264a486fc931726ac18088a2929321ac3f849458c92262a153c331054d18760c88e18854f18e4027804d0c3a18e438486d5054d231e36a863900920134324864d0ca225144a488c70e120cdc733c2a51b0b36141374911856e0b9a475c9110ca223aa488c04f009218e4326891108c610443f688350c92242c32689110c72013c026861d8c3a319c3298c9302a139963298c929cc31fd442b47018bea1c0272bc1511cab18044504e51867a32da70ec2271c3a0102724c6cd05d538f605d80689c73115414b862b0cf532b610c8cac938b0c0c17f89c4992313cc24484d296530ce419d8a328347068c5948c909a6f154c25f4d27877a36d243bcd2710ed21566938be710aa2fa2693cd371a4d38d6711811c9c3f02d40344e1b8a96386624a85429c2b0dbc3c94e0d8ba60462703c285059635ba6f4c2c106a5377e32585ad07e218ba6eec04b01a2074c7134dc989ea13ec2808b24999b17246664dc5891612a26e0c7fd104a161a445c88b0b0d36fe2c487149b6f0b143d54c1191ea0e7448141a38352068c6084db59b6a0f241e78d589b6b34f41ea8d409b67153c2184bab8b761b242614ba997522ebc1d88baa9a4b0eec692486585aa21926c4c8210ecd1cd639a86fc8fc71f8c1ec4003815609e4415883d0e6e000c0204d47877e0f2c5e44d3b9a7634fc1eb8d409a770f341e78d5c9a730edc1e183c11a9934de1e083bd078635a269ac2191ae134ce13f8e5093e71bdc4f94d2f97b20ecc5e84d2b9cbe0892669c19119a533de3788cf68d631ac42e54d29812a021434b841b08fd32f665e83bd1981349e69383d307aa3572693cd5707ae3562692c3b517991f8e3f188708be30a1474e45ed8be21b0c2f64d1d8ab21a4237dc4930ab21bea68cc3f30c5d26760e9899c9a1f1bbc6874d118c9e191c1fd4b638c9a16ea4b5c4891bf125663278b6291431b94380489d891212a244cc899113a343c4ac48999142227468785031131227644e84ff0a1e25aa44ec8a109ee2272687c03b006e124c27349598a16143c4ac4d0d8452388c08f4d0b8dd61c0267ec5510322070a67dc5510e2933de01c803706920adc1774c718dca38325d0c037006a31c45d0813b175d31c60a6813d18e133be01d803919db168c2f744c98dbe13246fc4ce3891237e42bf88071045338613c8d7099bb04f47644cd984ba334e15b832099a315440e44ccd850e0892661c109020a156c25e4cbb9b7a0ea24dbc9b905fe26da65cc37107f132de378871a996714d40c3434583ba0a241a24cb183a6034408f4caf86fe1b3a656c27f045132ae0ec811e8a2b1154313837f07f513860a181750a2a30742c98c330b22389416c849309c212f46cf85db0d9d32961048c7e99470bfc5544ca19076205262fc05b0676317a64ec66919271bb438c4c8d8db21bf2643c645081d32162498c838dee1b3a640c1290dee31ea63fc5570b2931ee24d85410eb213aa63bc1e3110d31d63898067038931ce1f984328e8b1d142dd4c6f90be1fcc20a4c6d8dee1382634cd311095319e32a859d0c31317e0d88de9095d1ca6291872889af015c02a84d698bb14943814c5b80ae01446d94c578ab21e2a62ac6e10b3a363a629c55103890db6372836c988b118c3424c3f88ca384261ec88b0b0130e639c8796986b146c3984c178aaa305a619c4930dde1392617c859100612a2615c55d0861251e32289469853015c02a8026984b194c19e871a983f152c6094c178c9e305a46ac05700aa18f401388d4983b154c28a86909833111432e881f0ea1305e02b805108e610c2609c05700a615125e5c0551796304c0d281a71889304e5e5805100aa2fcc0d18c12928f015c02a863f128d30361f1861898130f8c29b4be3891612aa5f0c05700a615345f0438780a2005c029838703812f8624a85468c17182c3824bdf88b22f7642f87330d092f4e41d87b890a7214c42f4bcb80a201540298c0b191206a461e4bc78b461b3a5e1c2a70c350956386832d04a92ece42f87330d112eb602b80550c7619044a3c027128d2e9e02b805316c12e7e460863f12192e6e4cd863f11a52e66386825496c3126c2a44b5396c22d4c62481a7182d2e1e04680170266023c1a9817496c32d846464b858c82218a5bec48308612dee02880530aae081c0e248e385fe238a5bbc92d05e224625b8c735095510a6214887e96db1ce42544b6b8e1621025b0cc3f035230325a9c1a3034a2fda594c1a718391ac635886bd09a127ce094849309c9095631f825104a926fe02682770ea112060638480934311141b585c907452676068883c93330fec200854f0efd261e14281dd1c9915de2bb857092fb079c18d819892df030c4aec1e30139250622b83ac92630a2c12c445b8936116a48fc73310dd04fe600813f17d5234622b87189167031405b8bfe914b1794118488b9052218a443c055052a) (ReplayFast.packedGroup 6 0x275a300c28b04b516be17f855b13da130c0808103115616bc6938d308b5f0e1445584bd06963bfc789851711421c5430085af0cf6250422a83811b7927b679480d30ab60e1452686c506623ddc24382ff0daa0d2c1a68eff1e262ba438184b51142180433d808b042a070c0b989ed05e23dd27a6c38100390bbe15b83490de23d3417748ab856e3b241a486f1063e22ac3674f7786923ca27bac70915c62b3c7b9c8790dfe35fa7b8c37107f534c64f782f315d5321e36a8b47162a298c1f1833708c634c46434ae98ab62ba26f2c5f51bc911762b0845d1ae92936526863d0c7e18ec5274f258a1e3c92533ca670c7e18ec5354f6f9ede18f431f8a509edf29a43228b1a9edb18fc31d8a409ed71bd411785a30c0617aa7b4c4930a2e12f27b3c2ff1dfd3d962f785eb1b5f115c1d34ae98a4a2ba2304c6091b5d3d8e15b834906413d8615b8349063d3cd63858f349e2b0adc1a486f11e293d7e232805b08212c661bf85ba94cf2d343218a68949b293458c864514cd2936320864314993d76268880b10253d6e22a8f129eb31b641844ae9820613124f6cae905e627b27abc2fd13d53d56081852e9e2b3c5418f4f538ab60e127a8c303139d3d3e78183fe9e9b1efc18f4f4b866628b27a4c33314553d1e15b8c8486131b441844f4587a20f2c1df8d3c837f016c0df45ff8c9a168c2ff85ba9e8715341c24f4185e2290a3e5c7cb0df93c0e3268f029e7f18fc52c4f3d856e0c9a79dc48b1e231224597480f8712203a785cf110c9a3c2a79cc5f5114127e619a833313f1380e2ae8e029e6f166c2dd4f3589162db251ec2f5147928ee17a8a3a9e0b08bc7824f33857e363a798c33310c53cbe02d81b09e5b115434e4f1b8aaa3c6a785cf031e161002788c64d1e213cae2678c029e2337ac7884195832a0d342a18f298d8a1c72397c2ff14151b8615886e10e5d3c9e30686a49e4b07e44454f238dea0baa305c6e90c153bf62d186f51df914fe29f86ce96db1b4c5b646bf8d7e0b0a790c49b1e3f1bdc09484e49e3b11cc2ca4f1b88e6164278cc4730d393c5e15582a901393c563df89109e271b9438c4f119e063c2c1fd42a78aa20a9a787c489095532be1be8cae9e1b0bd451b4f0b889a1154784c60d0d393c1e31f863d14453c1637a891088271fd42094f0386fe0dc4780c60d0b7529be5378ee9154129be17f8a6e9dff0bc45754efd845e17ba77dc2f115a93be617c8a6c98db1a6c63681290a613a162268e849def128c0cb85429deb11341fd4ef386923bc6378871c9ddf1ce42584eed88c2222a3fbc2b70fed3bae1bb845307f53ba61788ada9dcb0bc45054ee185e22b9a734ce690e393b7637786ce9db711342c84ed98802113421a4ed781fe3ae2735c3311cd53b56233858693e73a0c4f94ecf8da21b5448a445d90221172766c01b021127d617e89f49d972a84537c2f914dd29ce17c8a7283ff07fc04e4ec9869232da35ec30313a11a6634c86a90d56187c650853a8d3321e434c86ff0d793a3e1bf8e8e9ca3194c7284ec78bee3232762c5fd0df93ace2d18eb29d870ba4760c1e501ba066a35fc6bf09553aee06284829d6b0be453a4eb38c0617a2755c34919653aa619a8a069d371ce42574e9988ce222a1a3c34705d13a5e00e82bb1d2b127c36748778dca087242ac87710a9203e2458185101e12a2748c49f02561a6a746c3170e393a2e12186a49d130bc45704e8588aa1a82163c32b058d3a0e17f8e8185e224a2731c3311cc60d8a73fc39d0b95371e31d8dc69b8313bc07a81f51b821e5a73ec8030db621c437e4e79900621c47004e7785e22bca73aca1d01ea2cb2739c6d10da62a82738c2ff16891eee01787ba8d331c2434c4e6f83ea222a735c335140537fe0fa81aa9b8f119c3a54d7786620cd44574d3b852e1a7a624c29304b9311e6238355189134e607a81f5189d349e372871c9a4b21ac37e4cb385f229e2648ca7b05f22b1a502c1f5140931ce4ea82f91385319e38687091505280628284ef155527ce48a82f911bd269619a8329140101c60ea8070930f00c44c34577887a15da4c5c51913e505160ed8144828f0a040a34081850a02024bfc2791d1125c636d8c9092df11646934961865e37fa44cc4ed113125161e18d2491d734e469d48d783ae32ca46ac54f18e5231e147896e814f0764053488588822212441c1dd110521f6141887c90f700cc43d47ed8aa21fb230ec54d0c39138637784e0918718ec63348a58536229222dc55108b5178632485e0916f191446a48ab8c5235da451c29304b1060e32481828fe3056c6e346bd8d7a14ea3f6c1910a890a9e0c885430d9a0c920c1c183054e19344d24623852e0272153c8eb0306193436a82a70e1218e446b885f009201343d08270854f0cdc32688d684a711942bf418391d6060c31182a7118e1c4c31c804f00921fb41298411128a116445185908fdb1fcc46141838c920a9c45588c70c7222dc3f6894504a6060c0fb47ed918e1c4c31c804b009e01243f685910b2611640f58411030606b23f6c2a7118e18e44c587f112c1188e46384030e26188c0c885430a8a1b1436684a1064a18941fd876988aa1c62311c649054e188c4a288c70daa1c4c31c804b009e01244bf870b0662217c43187f3102e10440c2845912c2262c2c84623854e19f446384030c72)) (q (ReplayFast.packedGroup 6 0x2e8e5d184cf17b1000e01880029f571acc2544d9188c2161a574cd9115d2143c5924c738c7a31ca7d4c6f7093e0ae43674fa78ab6126400e8101097d3e9617f8b7c893b04a478f84e3093a0ea27d1c12905c9343e5be82ff05e2343c56d420581b2036c36741ff840a07fa7d0c5510a8101c610c80709f3f128c2a14f9d8c820c227cdc4a107f53e6617f8a269f2b0bfc54a4f938de617aa53dc6f9060629ea7c8c36f07553e3e17a8a229f170be47c4c2ff14f12a5e17f8a96953f0bfc54f4f87840e164a7c2c6551cfd3e0e17e8aa09efb149c3814d7f8916123c590447588ea11b404e4ca1994235fa7bcce0b15853dce3848f729eaf0bf44f74f4989fa2a8a4e6c30313993cc66f68a9c9e4b0c0c4dd49db93b63e4a786cf571565381637b8e049e0f03a43cb4eff9dfe2aea539c2ff14e539de73b8ac49df73bec5494ee99dc22aca42cc6e30562216276ec3311e913b2e15886e3108d38c6232888a9c07040c29284be9be700ec7184d45837a0eba616c3891a9235142038c2c9b93118c2074c878e1218fc7984bb3813211f258fc39d1ab9120624080c701360ab2589c49d1db92b8e15283331765214e1528852959f0e2423085031be63712556c38916d91a1e152868685df31c41774a8b8b9a2136416884c947b0a8c150874e85df0bbc0c885510a861b346e74a3b8db61cd46e9470f8712374a10bc6530e3103e610b80f885df034c38781c705de2df451d8a3d15262a845598ac509162c7a51ec70f01a60bbc78a8a3b16fa28f453981c71df2122c1c48b131e6a0f8c7c54a3d8e1e0bbc78a8eca9477071c5be8a8b15322ab41c48f491e691c3e78a80d305de2b8c51e8acf0e1e0cdc51d8a5f14d22944639c48b07c62ce62818b13871211845894a3b866e28ec28283370e1e3c3417a848b147e2c7e1c4846107c62c4e254840f0fe62002567cae305fe3b847b78efb159e0bc46874acf87123cd251eca3d162629245678b15168a31cc1c48c9d190d2b3e5898a49159d2b8e17782ff1dd128f619b8a3d14c52b3e58f86d510c6200c17a8acf1a2a2b8a0e3cf071efa28ba0e1c1c3038e02dc0334b138e161c2459c4a618d662db23ecc5a30fb12926530863d0c7e2922530cb130c8a29826ccc331066628ca6c8c50b15d131ce6ca86d515d6298c5a18c73168a0ac419b8c549a1f140c5754b1f85ea141458f4c739676122c5924b7d96fa2aec2818aa096fb14342848a98963f142456b4ae993de140c4f14a7b93b631ca514c2a50e9513ee0288057010602445be435f89f6140c286835e929313ec281850d13c6372459044fb9292142427d49c383861f140b54949963e13f45924899874e17b230ec0c51c0513ee2788b3086bf13dc59042ef8ab60bbc68784fa85df13ec30e839107260bbc2ad838512921bbc6f68f7b06be22647bc435f93863dec7bc8cf706be24524e1c90111fe3de24a4c4fb0726156c30e838508f629341c883ff07060bbc4a48a290a5e1c542da8ae91386119c6b08d6914f62b1454983e3156529ee2fe89c294530e0c526894915d23e5c6c8817314f6270c2338a29158a2acc4f68aaa9453270c5268f151f2a17f45144949955a2a8c5458ab715762ae47bf83e30db613f42318949081d36462ad81031b32019c0e34a7b95122a1c2478a7a95d3143427b8aaa94f72a3c5498f8f1f0a3c1c3688d9089f731c427d49c395522a445588ac307c6118422e45119eb60ff227dc61d0ab60e141778f1501a613ec2498ded097a13b42888f9306bf0d7c2fe8f8886bf3e5c5268a7b13861b741af49c38da229b450f89c308ca0ccc792435f8dfa0c2443788710e6620a47c784650d1a0d7c2c34a7b94f63e1c7c844fb8ab60bbc27d8ae91ea928a67cb86fd061221a47c588111f0628a46ba83e31f1f0ccc5114a29866628a27c1c333144d144655d8a7505f6273227dc55b09da1314081851115762aac27d89d495d3156c1c282ef01a63c545748f8e9d07167432a861a95d33a0c5628ab3158e2a4c5748aaa9d071b342438f951d06373c02985fd1f053a0e3688f97149a1bf44348e8302e6373a7cbc70b0e122aba7cac6dd0db629c27c9c9d505ee29f27c8c6dd06113e3e75a8aba9eab12f47aa84c29f1b17f42fc8ac09f133e244e94f8b866628ba7c4c2fb14f5144628889cd0a022a8a7c3c3331461144628884f913953e165478a890a7235fc5434f83921e12627c0c5fd15853dfe2fe8ab89efb19145474e83902221041998a2f144635fc51445af86420c8c02a8f7685df16bc2ad82ef1a1f1c542da88a085df16bc1c883930ab63a0c7bd82ef1ef202140498d0f00ce085425c81c885df0bbc4ed4f7b8106023410a838685df3d8c0c682ee93cb144c27e89e485df3d8c1778189025d321e6438b3a9d07156c0818f690b5e0e4478a8e831ef33ddc6e7818d00393dde15d801c9ed3014c02881c68b5f156c2d784950322130c0818c711ec6276a2d7c55b0b5e3da46f68f768b5f31c42d78f150ab6130c08189da8b5f034c2d74f779e2a276e17f82f105fa276a698c4671af116be2438f150b5e1b546984f758386071c05b82149a630bfc19882f11a613b661528a689b2b1c2c3848b3e9a632b9c5708ad515e615846ca4ae988ce27b61f1845c93af1c2c3848ae491573b6421945af8ab616bc24a819109863d8c08182f105fa) (ReplayFast.packedGroup 6 0x31c447f88f509de129448a873517411f763fe87dc8b0b23d447f809518e2245436d84f919ee23941948ca7007200dc17582af0d9a0b9419e8c4b121e264c43488710f6a1ff4414831102e62e8447f858508c22564474458599922dc42c249938dfa38042fa89931205161601b80350b09312e47a89150db623fc27c8cf711ca0ca46538039006e0bac15786cd05ca0cf404a80351d8a119c43488710f6a1ff4414831102e62e846648b710b0b3cdc2c288af03d6312a5b8c56116e12e8647a809511fe00dc01a852911de3c1c0b6409591fe02540498085199e224466a88df042a0c0c48a8781121e120c5d04cd5999e224417d8c711229333e17e82ff18e2229a664c54d0afe158447d4ba188ce2e82634c64118d132fe3628490994f329c37289150de23a02653c2ff05f21bc446f4c5587be18ba625c10302cd30d6159832b062130662a685429747192438a4b718a8623ea578c3b71a952bb63da831086cf0d9c2a04ae58a9a1c5256fc0f509612b6601c80370d961b0c17549938dea33ba47fcc7113260bfc47f4ad18c1e342a504cb710df927e633185e093b30cd46ff497f86623aa20a3c1d5028d1ba6167897e8c131ba430449d78c8e3f524cec55b1c05249619889f891ab192c46a49238aa23e4a3b6c54d0ed913862a984e08f971bac7be47a98e1231523b1c04f183110be01787a8885b10bc389842c8cc317244d08e4b044d14463c6873d0082001411245018096267227ac4730cc20fea203c54b0b29041e802850109ea16543b1851b15be148456c848909da14043e5813509ea152c2ab8555124a2b945048ad10a22201407881ef066a0e243be81ab0362101c29a8c4b197e3744083440799aa101c66747638a0234da382c5ed0bd616ac1d34501a00a1404380c6e50e320a746934501a00a1b942808ad108da11cc38c8e550cf5140622c85010e022bc43828c3515e51c1632081430ca61f2c2fe85130d0a213c42887fd10d6276476284e10d661d8c56c47018a02050c37787cb0d26401c304c51b0e091406491840315be140423c90090d2619a457683ad073a22843e58adf09fe04d427a8af313ae35746af8cc90a5a18247e78c7d027238bc5d146099abe329c70d8ae507fa14d46a94501a012194c578864115be248c20184590f9611fc280808915e619ec37286090a422b6438788010e661c0434246098f962bc432086530a02182457945018bfa1a1448f86db0a021bf2804cf13200b2bcc18187ca924711643e5845108e211340a187191e26324c5788adf0d8a1b5c5798aed09fe17f41ce892310d221bc43387fd0fc2201c4ec83db0a822b94247813d09a5400e37686790e3527662a5855315ca345456c49d78bf6327457647cb93b2275c3e54f898bf62c7a69bc4f50b2d275e3728f7c924b1554254838915a1248e37e8e010bfa2bb464e8af089eb249449184f513ae1c6438e81e3053a3e245798f9d0b2234dc29389d89f3b03147364d3785fa29e251fc5231a6d275e37287cb9f122bca381c333054a0d8a350c70d065e2102169c66d05a513d62a98ad90da6155456885571412152c4eb858d0e2607ac19a8703067a13d4350821d15e2190438887cd06c60a9451f46a1867a1b5c38b86ed0dde1b945768adf15e613cc7ce8af10d421a7414f85f50f960d8a381c7130b1a152c4eb855315b21554568855714120cd48028925124605d438e871f1a4e2b7c36b86ed15e613cc576830313b2080c105809d0cda400a27ac7130b1a152c4eb855315b21554568855714120cd480289251246078c463809d0416276427a87170b161c0a803c30315e51c0e181870315e513d60a18f130e32324c3508adf15e61b5c5768af109ea3e72802d007051e0a740a18f130e32324c3508adf15e61b5c802500782ea1c7438f8d2715be1b5c376866f15e640162798aed20072bc47cec5f71f390fae1f58540a003114438c4f3783ea160215fc87f0ffe12ac5b682bf07063cdc6c74fff9ffe2d343208b1a9fff18ec31e8b1c9ffb014402b84329ff7014c02b85469f8b23ac5e78fc517d13fe609584e49fef1bd4117812b05d53fd609082ea9fe70bfc178892c9fe31b1436380e69fdf168c05a4cff84a233fa7f6c8a905fa2462449c30305fe224a05ac6f5045e3d92033c0b500cd3fae2d383910b753ad67b38eb493b729ec4ed4fe98d961b0c1744fe78bc61b3a7f2c48b095d3f8e30685a3045e21847f0c6f50bdd3f7e02182469ef7156c7b481031ef53f760f181c08b5f00740c685ae9fb7095459a426d84a209b2510c32914413f66326846a9faf0e4424b84c29fab19843184fcb80a601541924eed8c8a3bb27cfc0571f953e4e0c78f9e9907126c64148999f262262781cf0307f53f4e14582910c612ece0438bb29fa307940974fcf83ca03740964fcd83ce067a7e5c371003938de1958e369f933edc519437d86fa0fe27e3c499098539ce36a8e729a3f133c4ce4d1b87ee17825e2cbc51a360edc68f4fc5876a2f5a351c26902321a8a788c4a30aa23e842a183fb031e36f26bfcd7f1e222c8a7e1c18b0a853a1674283fc9f5f1a947d7869e9f831bd47d686ce9f7f059c2964fbd856609524f2c50d13c93eee1758fb981c21b3a7dbca8504a22b1274ac6f71d293ed6531850314b13ece09181669f63126c7d04faf88a211f27d6c2b90039))) (q (q (ReplayFast.packedGroup 6 0x251c45b8300803f007c047824f00ca057c4c281a51152265c5f089670a0e02340418017042a07e4084805100a6070462780f1117d06965f0805700a614ac26a854882bf093c032815f117e0e1c0478065011a020c10a415f849e0194454808f132e07c404680830342083c0af81a11152005c0298919020a03bc61d415f9152265c0f8808d01060684107815f002e14d448c810501de31420afc1a100ae014400b8053191e04147714065849e13ec0af855b117e1c4c032895117c226140478997003e0244041805700a2006402983a9074e11f423084d70a3226b41f18ca91ac230c41e581a71a8612ec632415f849e01944a884fb17c226140478997003e024402b80510032014c30483a708c214646f68691117e30a44d683e31952358461883d7034a2f6c0af8cca8c13020c6e6406589f618242ac808f0122020c03284828c13015c6ec44fb849e023c00f805700a6259c614860909f626142a7854489f7093c61489ad0e12023c4cb89670da6007c048805700a2006424587cf085a0e0c1d48503193a13ec25489b50aba200c5de88bf10c60ce448c47cf811e007c048808300320ea464e84828c1326b44a88997012200646398985174e0e9a20fc0830bfe193434e869f1b9a107c3e7424f803e006400b8de51975023e00f8091003217d40478609074d023e00f824f107e023a5bbc553070920fe04880190cd2050c1d3408f96ee30d449d883f067a30a44d68329136a023c041805511ba0ab4152825116f22e641598918907f007c048801902ea0e9a127c01f0032005c65d424d8d8e1b2c2f440a1845e091a00fcbbb0bea3bf45ce8f3911ba007c5dd8055134630a4050824d135a30d449d8251174a1a541e183d51a01093679c88dd046602865ce8f39134630a44d6859d0c7e007c3268bbb123217d461a893b04a21a7c329861b107e1ef471b835500aa0f0c67a401f97762e7479c802d0122023c041805700a2015402985f5136a237415682a51dfa268c61489ad0cf619546968d2319f2327c6138bb708820dac128824d049e028400f8ddd127631e416e8f3c977b18ec61489ac9773016c20a4bb58bea0f0c6da4bb1982a069c64544fb8ca213ea5cecbbb0bea342c5ce4ba599b6170c2e08cd6973b2ec45de8c290bea26b44d188dd0b3a18fc5ce8ba51276094466f864d0d3e194c30d883f0f4a1ef448c8e3706aa09b25d2cc3517752e765d888dd185226b45dd8c351276094411a805500a62e945dc8bb506aa2e7266fcbbd134630a44d68091011e015433d89b50caa336e68385c719b52ec62fa8bbb1a162ef446e89a3185226b402a8233047e2ec41288c3512752ef65dd85f51df92ec65dc85c717612eee2fa88a116ed2ede66f85c71a452e76162805700aa2eec5db844105ba2e745de80d103a6133c29a85731b121fe261ac2b71f9521ee3d98c348fa721ec3e988d69c071bb42d48e02857b006c15e4f078ca216ea782c63d0e121b5424783e31d9620e430c45f38be61d843174aa988ce2aa276dc73700813b5e17f8aa29d530bfc47c4e8185a6050a079ca1101e6281a725c66f0d3d2e1e7e58b8689d7046427543158566094418a4e3f8b5219c43184e1b88c61d2a067c549019e13aa70cc3491e0909b6196826c9a8718441f183ff1a8538163298bdc9c0719c42f4468b8ca61a2a6ffc559072612f26f1c64d1e11359e37686710bd5357e24d837c9aab17e47c24a81945a2a041288abc9aa71c4c0e24d37892a0adc0cb8ed699e7124c37b812909cd121636d8561090933c62a58557033533be44e84891bc530262478c088a7f14fc1924ce58da61b544e449d78b52275a66ac0d701b6150a261c55b0985333e14282269993113c1d646998e121a62635c591018a164a631c6d31081312e6258cf11aa617246b34c4b989633942e08cf29897171c2e18d549887300462181a5189d30660f3831b0049302e63583bd18c52e86043809908fd2dc6070813295df11347b84a6d809a012c6054a4f81ba3f42525c45306ee0eba4dec00d002235c24d8c44b087e15fa2c2c6490b0926a6225865e82970fcc0a5499f8a96150a4c9cedb0a81243e17c82ff14d92316094816e86033ce4528890f1e7229441808a230bea17ec525864d0bfe168c17a8a37016a3fac7f145818ac21602180cf3914a20c0437b8f8f146d0c0679c8a51144617d446288c90bf6292c17a8a37060208bc4de89298bde3eb4702490f8bfa293a2f7c5ab074a17ba0a4c1490b950afe24482be8fc71f8c37e48ff87ee150246fcaef05e22b0246cc1df00a6031471f481583be06623fcc1db0ff116162d286308b07198c34f452588ca160a04ac8df0a4a31c42c28095194e00e401b82f1125233dc17282eb067a0abc40a89a912721b5412a88d8902b00e401b82eb0d9a23fc40a89b111d3198c38c481599ee24e456c8039006e0b9401d88150bea17e47f0899e902b119c386833d06621b5448787b9102a30d471b8173049223a442789930c7221024c9c63507be35d460c8980921f1ccc474cd7911b1237e17f85248f2f198c31846e38a9a386204acc710a4a025465388ff007200dc01a852902da03a44f982eb055e161417f833112ca1e5c40287b10585161617f89748a4b025437188ef0b0a14946d345858b0a27ca371c5850dc622844f946e391ea161446f86e30bea) (ReplayFast.packedGroup 6 0x46c05e8bf702b308e432e411b926e090c60288f30486301408d83d117fd046e1218c0502360efc5fd411b82363adc0ac8beb026a2fc46218d9f1c2a2fcc2de84c71a66309c5ce411b97e2090c602801f006a301c2e1826b1b56300475b813502b22fac1678b9b07a20efc3c68bff17f6175c6cf8e15089e0dbc3798899098e1b2c08d80cb16e509ae1218c0517f236ac1e58c00817b08f460280bd17f6250c5ff8da9077e300205ec035017a078c00f8299013a113c5ff83d1126d0476135811c9887115c05e803518ee2fdc620c23f0cbb0d545fa4571803e171c2e18bfb1c8a301a059cc070d0210fc05985bd04ea026c263857117d600bc0ec822917e20a4c5f9865d137d08a60ec802f05aa002c7268e5b1cbe003c114400b8012002c6864571874a15c261dc04d0432338261cc2291c4632c2613c95b17d5305616e813301be3ee25edc3bd17fd2f2e09a8139177704b45f54bb78eba2edc16282dd17d604f408e4bb78dce1d345fd85d5174b0f0c6024b9f8c2209725cec78d0bae0b3c08e4b9b850e0b3c11340bf806a02fc04e4b9986ae2fda5bcc0c715de2ffa140c04d0502393257fcc0715d3112c60142e185c22e5c21b812915d22ffc21d8bfb094e2bbe1e48bf895d30b845cb807300fe10dc0948135138e278616284a719920e9c5fc85bd0dea06f401182db1c3a2fc221cc27904fe2fd47538bf285c304a40ac843917fe26245fb82d905c2266c4e3c95f17f5266e0de8792887304a421d843917f61d845fe498f887a300a4c4c35717dd25ce01c8041004600747218bf892db05746004963928622ca4afc4471805256e0ed8c0292ab09ec5fb4943877a0ee45cb89379b563002499c12505d124be0268d349243089c6b78e2d00023b6a0a8c2870b9211243298221072e090c0608c050bda05441df8e2f180236ac0ae8bef17d602bc0e782cf1add244e1dd8c05077a090c5cb4901882e2bba18bc279006235c43a88219103e2fcc32c87a70f2a184418b8dce91fb2fbc47cc1d1180513761bb8453007619fc2e18653003e09e44438bf31a661e343c885d70f8e19643088eeb082e2fe41e78b970f2638bc26e84c7026a2fac00e82cf0196046a0eec1dd18051ba63748bea91db0d545fb413f97d604fc74e481b877a2e5a32ec81f0cb918161b08bf48af30d845f74571851210fc1d383a9098e13642de8c031802077432e8577103a211226ecc0701821e4c2278d9b098e13642de8c031802112c26e8bf70512077432e8845103a15c42ba8579090611f45f786051a3a056445c44dd980e1e4c601844b09b230046cd85bd09ba131c22780c1006e07a44438bf3050623b429988f90bb217445f882d901be08647738bef03a215e42b68d2b103523e660381e90182113c01b888717e60a0c3c98c03089613646008d9b0b7a301400f809d05322fc444c82190b5208943c887c70cb2185c5fe8eeb082e23ce1e58bf891db301c0f480c1089e00dc4438bf30506300c2258d9b0b7a090c602801f013a0a641478bf111322fd410c85a9080208945fe87910c2e1f1c2db48d3843a0272460c8c1179e0ef46a448c187620edc5f248ad8e1222b245ccae90a12144c28689e0881b103417e8303152513ae24984ea916b137c36748b18aa23f0a456c70b0e1a2bfa454c55d085510364ef82ff138d10262068c6508122ffa206c40d080a2ff241fc1290a51107e19a8e6e863f0c940f3831e881f080c2cb421581c606620ddc3bd07622f420afc3c71aad023e31e8f7280cb07d44b0401f82be17d400f85a30cd21bb441f85e8803f107c10a801f0bf6019461481bb0e16023c36880570032005c65d88d31336250c19983e310be1fcc456840f07a20eec79a88a8915b06ec00f85fb1852266c1f1808f00ae0f2c1da838911533544291895e883f085400f85fb00ca057c61481bb0da2024404180570032005c2fa847d083e32ec469899b1312250c64383e308c21fd420783b51a9d085600f85fb00ca057c3268c2903761c2c29986d100a200642fa820f182e107c469899b1312257c199850d10f23cd417c87b3070624844558c350aba0852032c15f1852007c2fa8065182e17ec5cd841f8b4619a4376841f0bd1210e17f8b9e8c130bfc476438785fe23ca18ac6cb0649093e1598d8e842b085446988b5120a24cc0bb831483e307d46c841bb80a2005c029824f037618240858c53070d06ee0dd815f82be07c20ddc24f108606ec1c24843849e005c085860997c20e1a127c24f0c120e1a10ac84306720852421c8b106762302304cc1f0c111f3e17f89008c2b1c3438489368c130234041821300a2014c42145078a0e13cc282896c8a0f255427c895a89f711942c3424f849e0e1e0af88fc849f014402981c1003e1b445f08387185219340af88b111e624345e5824f174e13ec27988f889f718543848be111e6015c0288c1f174e240447c8489066a39bc5b68459080a36cc47644ab891213cc255438797c2014402981c1003e1b4461483871226269c45c896306721c245e5824f01ea185460f8ba7131e30e44b943878bfa007a107c651041d06ae431877b0355068e0d18c42849f015c02880531dc6093c64781a9181d093e02b805100a63b8c6204215866e22b2107c55907263ff20f8c01f0bfa244a0d2c70b0e1a24ba0afc2ff003d023e449801e80cb)) (q (ReplayFast.packedGroup 6 0x18122efcbff089207540658b5716b211345fe8c0306d614d40c0888307d215bc2658613083d08f611e881a8257033416e80df01c20b8c367812b0036177c5cd8720819b038406f8231019a2fec2eec5df0bce1b3a066c0e101be0334118428987d208a61828b9e819b09140668229172d03361cb80bd019a1812141c1d7180502c65ff80c1126d01fe0588bfb00fe09d63eb8229846e2e92058c22900fe17745fe8275180e0a240588bf684eb006c45285e50c4e0ae439e40b1802e09d400a80770bba2ff4229822900fe006c141827d01622fcc5fa862d118e1d9411885d90bce096474b88a1182a059c4ed47658bba2ff4229822905062fcc316801b0572314239ece95173517b600a801701823ac22eec07f07be006c2ee8c070bca04622eec2290473194c2f0422980fe01dc1148c0704fa2fd411d8239180a2e5c4a1856d87aa2ffa114c22908a2115c5ff891317f508a603f8275045209745f98277173908a600b8275002a01dc04e807f00363ddc1148245046219ec155834912aa2fd2122c5dd1fcd08a600d830500fe09d406580e1094603945f5840117da2ff411485bd0bca2fec3e98c02845308c41a48cd91e7901fe13a8bf104fe2fcc12d8c0317e209fc5f98287180e18ac5fe8611050a2fdc122831b17da0c1413c8bf5002e08a400a88c717de07945ff807f00f6032c00d857b0a6a235c3b987eb10420fa42b6836b098e36bc5fd424597e209e45fa8077002e09d411480bf172e0a145fb801503ca2ffc13f8bf3050e301c00d825d0c520d4c15c8e950ce22e6c44c422997e20a1c603827f17e609d4339825a83cb0a1c603807708a210e20f0c4550c4e26620e5c287099e172461c415d847605361ea8c0482370a4473640d182b63962066c245047217b2058c07704ea09f405f8bf481030b5471a8cce80ef300c0588b97010e391c0588b97017a2fbc03b8beb03d22e6203bc08117fe10f40588b97017a2fbc056811b17f603445f88099019a079c5fb828505aa01dc2de83ad0eb2131c5fe804f0f7503360688bf101622e5c066827909e903365f6804b019a02045ff843d015a03445f881cb059e10ba058c08117fe02b408d8bfb01a22fc404c83d307920f546008bf9180a367425385bd0ba6131c26c8c03180e2fac0f0814d050e08a42808bf703ce2fb203bc0d117e202045ff80ad00ee072c14282d51add01de0408bff015a046c5fd80d117e20264027804b00ee2ff45f6837703ca079c5f58bf70452131c1d340ad815a02c4632411b81022ffc40d811b17d6021c39e815d1c5d1cf60408bff0772300208dcf2b01022ffc08d8bef016210ec3b28bf703ce2fb439e813b0a011cf60688bf104f22fd40408bff077a1cf23b2c0810be32ffc1de85f0823702045ff843b01a22fc408d81df03c62e5c5f68c0317ee02b4267888089eb08fc5fa408189ea2fd4040873d847e2e5a2f8cc41172d13d60408b9709ab02f42bc41e1888e1cf45fd408181a22fc40f08bf703d2079c27a8beb17da02042eb8e868103020460281e117ee300c0f381e317de02a42f88bfb0e7a2fb402580d117e200c40e584d50e9d1cf62258443180e1cf45fe44d581a22fc413c84d48be307845fb81e717da012c60181e917d613d40408c0501a22fc40e58447099e000c26a41e18be22fac0f089888e7b0ddc706435986b22fba2f8c14d01a22fc40408c05039617c405584d584822fd2040c0d117e213540548bef03c2077c0f18beb17da2fdc16a814d18ee02043b285d7000a385c39e8c8b0b7a333a2edc6950905135626a857187862fea26ac14d09a913d60f181e917de04e45f544d5991e2ff402780d117e2300c27a81cb0132024c0468571180e0f5c6008c9f079e01045fc8005094e0dbc6cf86f309aa16f42ed86cf1ae233847bb827f17ea24c45f94c9f809e03445f887371cba1d744c38bf703d2079c5f58e8717d9323e2fa8c8f079e2fe2647c7610eb20ddc04c8087082e2ecc23f8eeb183a34442d4874489eb02640438ae9180e300c223844317f62ff41bb83cf0eb22fe420b8bb309ea11fa436c25d08020c144364c79815e02ac632cbef017a2e5a068c0d10faf1f5c5cb46058c0a2fba068c0d1046e3012068cc650132025c1e78bf907ae0f0c6008bfb046217942538c0709b203445f54c65845e31945cb8237180a0f3c5fc83d5078631e45ff4c8b808202b41e783c317fe321e5fc8c799b3e2fea63bc1e103be2fac6dc8bec98cb02f411c8bef17ea0d446294c43875a2fea3ebc0bd18862fba2dbc13d172d056640e87d6829b05345f781e1027a2faa068c0d103c62fbc2db813918862e5a068cbf702b20342627cc4f17dd03465cb813d172e2fdc1448b9917de077c5f68c03089608cc06880ab17e916de2db8c43847218122dbcc030896079c5f6804b039602645cb80a91886347c2db8bfa98a70d645fb4c519d2a0e9a627c35917e90346068804b03960b342174c4384fa2e761198bf48b6f012c2808eaf098e008c2538bf88ae300b414385c31ae220ac0028eda89bb00ec00f809d110e09d414c828f17e62fc45fa82190ae208943c887c707aa16dc5ff861709ba2ff25cdc457075d2dd60f481329287007c13a887517f608e449bc3c3172d23ce0618b7491330ef45fd465d85ba23b21dfc23b17e908f611e83bb180909ae1668bea817b) (ReplayFast.packedGroup 6 0x16f41d3849f098e00445f5807f0196076c21e8e5b0096002c5f68bf101c61772030c01117d6032c00d8061051a0a3c1458bf117ee2fcc1d383a9098e16f465580719c4632b2030c01117d601fc065801b002a005c03b809d10ea02fc04f80c317fe2e5c5f78139039e10bc0258bed01c603941ea85d1180900ce008826a80630b54111401180fe032c00d80dd01be03845f6804b006601c40088c0705220a7414b829b17ea2fdc5f98bf118f20c2c018807300c22fec601818117fa235c2218e2880c300cc0088c0705362fc414e8bf7052e2fcc44a80330022301c14d8bf1006203745f6829d17ee0a5c5f9830b04320a445fa8c7900e2026c025807f0196006c3c48e5f1ca638ac7268257030e1104308806080e700cc0088c0705362fc414b8bf304320a445fa8c79053a2fdc04d80dd17da038406f807f0b7a053c5fd81e10ee20892008c03300222fd4147828b051a2fdc5f98bf100e61e2409885bd059632b2098c0730f1200cc0088bf5051a2fc41478bf705162fcc0988bfb059621f2098c03301363b42039c0dd17da00cc0088bf5051e2fdc1458bf306160a345f8821900e2026c03f80cb0036394c7158257030e184430b80618a6610045fe4011806600445f8829911d9004663c80710066026c06e8bed009601fc00d8c03089600445cb806117f60bb463c892f17e60a547038bf680c3244c0a88bfe802301c401880dd17da012c03f8e4d0faa1d4470b807700c22fec2e48ccd1ade004400282c50746383c263813502610186019809b01c2037c00d807700e617440308c0509b203461eb8c0080e7006c09183a680e303741418bec806703745f68283002e005403b8073013a051c5f788b301a2301c4798bf50d0210fc04f807117ee00cc5f880dd17da012c0ac8316828f03446038ae901ba2fb40e68159028e2ff40688c07002e005403b8073013a027c0198bf10062012c03f80cb00361d3c3a88e33103e24bc32f8bf30c2221b20acc15917f601cc00d82ec82b3051c5fe80d1180e005c00a807700e6027404f803317e200c406e8bed0096038403f801b0b9211244b18bef039a1d4440f81f30c22197a0a3c0d1180e005c00a807700e6027404f803317e200c406e8bed009601fc0658445028e2fec2e4896317de07343a78751125e38cc40f8c0317e6235c114865e828f01cc00d83a701a2301c2228017002a01dc039809d013e00cc5f8803101ba2fb4025807f098e300c0eb85350e9e20742b940d1802e005403b8073013a027c0388bf700662fc401880dd17da012c07080df00fe032c00d87170d9e300c0eb80af17fa110c29a874f0ea21d4c719881d1c2e1fac46b8573060a131c068825d17e61cb46ed40d18c2216a41f48b9b06d62fea057c62703e501ce0198bf1015e01cc5f98219086e00c406e8bed0096038403f80d117f6114c22b8c030a922ff460381d70a6a185c3a88d710bc2385c2e18ddb180a183c55782f5167d0346068812b92262ffa068c0af00e62fcc21b808b00e22fdc0198bf101ba2fb403f8017089e02945fd8c07180617240eb892e815f01dc0568bff089e2fec0578b9701522fbc06883c1180102be05e8bef015e13d2039c0dd17da0a0c0398453089a2fec5ff808b077a0ee45cb896d1c5d01ce06e8bed009601fc21b803317e200c43a78e330ea61fac03980cb17fa178412e830511ae300a039c4370196115c22a8bfb18062ff429a88d706d60a22038c03317e200c406e8bed0096037c03f80cb067a075403980cd028e38cc038843708ae11543a98bfb18062ff43f5853511ae0dac185815907d101c60a38e3300e6033406e8bed067a00cc5f880e101be01c42de814f17f607840958bf283c3075403f80cb00360864185892f1a66061c22087890a662ff472984010c22095a095c671025501c603980cd01ba2fb4025807f03aa00cc5f880310036037c07081e10ea61fac0a38e33067a032c601807117fa14d446b830b17e604ac31486110d9e0fa41b58bfb09be2e6a038cbed00e207ce20083fb0a9e150a038c0310c2218ac0388bf283c3300c223844317f62ff40c0cb9b03c222d20a3c073019a03745f681d500662fc4018804b01c2037c03f801b0e9e300c2238bfb029e0462066c015002e01dc04f80ad013a11445ff407381ba2fb40ea833d00662fc406f807f0196005400b8077180e033404f80ad013a2ffc227844d17f6300c5fe85c90a6a051c2658c0100e621143f489a9110a0566308812b17e501ce0568bff180611345fe853500e638cc40e81810ade06842ba81f30fe22fba0a3c9a102b2220a066cc0701ba2fb40ea803317e200c4025807f028e2ba43a8874f1c9a385c40e87d5019a131c16e8bfb0b920e8c0088ea285bb131c06e8bed03aa006c26c8c03180215dc1348bfe819b03745f6804b00fe07540198bf100622ba43a8881f0036300c06685c907562fea066c07f1352184406641478dda051a066c0dd17da0cf40198bf101be04ac5f982cb0199051e07080df178d04ae190825c819b32b43c687c3028d00ce06682dd05c6005400b80770066027c056809d17fe1144390403382562fec06682dd17ee17c406e8bed019a0b745fb812b17f600cc6038015002e01dc7ce8988806700cc0ea804b00fe005400b807708921d3c3a98e33103a1fac11e8bff0bbe0274302c8b3018e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1843088b5081c704d40058077098e044c071400781622fc44898bff01ca02f45cb801104f2089c71687370f221f6c08f8c790782300400580770082001c47c83a317de131c613812b82b604ba08fc0b117e2244c5ff80e5002209e405e8b9718f2002c03b806f023a131c099812f058a04d449040e58b92039208ec95f12262ffc00880b117e209e463c80bf028e03962e38071180d01be00880b117e202f403740e3825e2faa058c0b105322fdc1aa801081bb01844eb8900816302c413a8bfa816302c45ff803900ee113c04e8019003e30142ec8268816302f45cb8237029900460088bf480c3105c23f401180220182019cbcb17dd004605e8b9700ee007c01980dd17e200e405880e317f6170460380110ad9038e05e8b9702ba04c206ec033003e01dc2e185c7180e2fec1488df2806700cc05e8b97007615c2019c0dd180e007c05e807701c62fc40728ea5013a2fcc019828f009a34cc5fb8e5f15d2261c60140e3817a2e5c0718570823704d409640e3817a2e5c146801f00ee038a072c01f017a2e5c03b809b07862fec071c8750ad9037600f80bd172e01dc008829117fe027422b889881a330545fb40cd99a2067a05ec4d509e902c603b8ea1015b031c0ae8bfe81532fac0ec813e81030f041e68c8680ff367c5fc407180c22fd422c8c0500e222cc2bc407197ea01c4600836117de02f45cb83cd07822fe45fd836f1c1901c6349845109062fd42c7857880df1ba45cb406184823012019cb970ae22e5c63c8bf5051a2fc41488c070b860a2c5f98d330f1a20743e1828f17ee02a45f7803300c2056c0684061801601dc097812d098e0b14601834511061f041828533005d00ce5f58c7917ea0a345f88291180e170c1478bf7015a2ffc037813d0102131c1e78e1517f100be0cf8bec8023031c08d400d85360a745f8886517ed002e0308bfb12be300c0588bed005e0034162800b17e20a6411880e501c60914649400d80162fc4017829900222fac0ed806117f6133c0588bed01ca038c03f80cb0ff21d9c3ed80331cb60134027800d17e62ff41d1831b0b7a3124118862d05be1b3a019c06117f631e406680dd17ea01c4603402f80162fc40308bfb002a005c03b8bf7006600bc04f80ad18f22ffc5fa811b051a301c06e80718b8208ec602402f97ee01845fd80cb00222fac01987f90ece1f6c71d800b17e2076c26780b117da038c017807f1cb60a040068bf307460a4c2de82310de20ba2005c11f023a2fd40308bfb0256301c2e4807100222fac0ed84cf00fe032c06e800b1cb501c60308bfb00222fac065828b051e2fcc5fb82d500e21fe2095c11d17ea00445f581db00c22fec26780b117da01fc065807705220334095883d1cb604ec09a82c505aa2fbc5fb80c306a60634106412b81622fb400d804d009e2fcc0958bfc827704745fa8291019a00445f581db00c22fec267807f019604ea08ec01117d6076c0308bfb099e01fc0658c79023a2e5c05e8bef029e301c0a2813b827620f20a2c04d009e2fcc5fe81450c5636320a7cc7900222fac0ed806117f6133c03f81478b9202fa0a2c0b117da0c6c629411d98f20472095c4550c5609740cb8400823b00445f5807f03b6337205fc153137a0e8a058c145023a301c0588bf100222fac0e9807f002e01dc14880cd025602fc66e8b9682570474603806117f61144095414580222fac0588bf1059e01845fd895f17ea31e40a8411d81622fc40088beb03a601845fd807f0b9211240a2814717ea31e40ac82d5023a2fda0a3c14500c22fec0588bf100222fac145828f17e62fdc10c82d50396300a0a2c06117f602c45f885c900222fac0a282cf01b905160088beb01622fc4167815881bb01845fd801117d6032c00a801700ee027c056809d17fe1134601814517f902c60308bfb00222fac0658015002e01dc05880dd013e02b463c8bff17ea0a34750811b046211346038c03058a08ec5fe8c050b82051206ec0dd00222fac0a3829917ee0b340a84147809600445f581d300fe00bc05880dd0e9e175c0308bfb019608c4162814681bb01844e340b182e6004403080b1046e0372058c18117fe053c14c806117f6005400b80770baa114460280b101390606030823d17f5053e0a78c05030231e41df418197ee053c60285d5180e00cc0acc06117f611240a8c06117f600445f5804b03a6032c03f8f2b1cb5053e5fb817300c22fec0088015002e01dc2fa80dd0536053c21b843b013a2ffc45980c717de314c5fa414f802201840b985f501ba0a6c0668beb03a6012c5fd802f00fe032c3a785d70066051e3fc8c0281bb3fc412685e90d92039a030c0dd00c22fc42f285e70e3104c62278bfe823f00441678bea823b0a3c14a8bf517e631e4497406180222fac167806081c32fdc4438bf281bb006c1d48061058a00445f5809b046201ce1678bf080c30184601801117d610dc0ed844f17fe02b4065807f08a62ff4027842f026a022c71785b680c300445f5807f003601dc1d383a9098e16f40398bff00c22e5c05e85ed01822fbc71781cf045a04d408e8bf080c301845fa801b074e127c26383a900222fac0658c0303b6047c2eb813d18f216f40088beb00fe14445f885dd0bca038c6038bed08961402030c07317fe005400b807700c2031c08d8afe80e7300c056801b0752) (ReplayFast.packedGroup 6 0x1c740c58c810cde0d4a019c4931bfd00c628c8690805f18ec74140298ca61612011c55b1ea900461f98740801f393c04480bb1bae096a006c0bb1c9d002e36586c305cd002614e895c800f079c7ee400585220d72001c41d0e8d000605e8b97000a0004003800917ea032413e8003180e2fec1e18070801300241198bf080130014000800b00ee0a1413f8bf717e600245f6831b019a25f2004c00d17d60b3c0008007010a07945ff80bd172e00145f78139013e1cec0118bf90b720532002c007116602f45cb80c317ea2264001c00104f62fdc13b8bf304fa301c13c8bf100f600345f58007013e022c04180bd172e002c2f286e705ae0b7c6a2813d098e25cc5db873680030004003898f0c0a2ffa000c00d17d602f45cb813d0002003461340018002000c5f88005000e027c05e8b97005a383c011802e800b01340258bf30f4e2fb2001c0bd172e00345f5813d000200345f5800f12b600245fa800d17d6001c04f808b017a2e5c0168e4d1c1e000c72f8005098e08941ce85bd1885003e0068beb000e027c05e8b97009a012c03a8bf317da36dc7104009801a2fac003809f017a2e5c0618bef039e3372000c007013e02f45cb802d001a2fac5fb81d90002393472f8e3b10561cdc008808b00122fe40198bf105aa35bc018806f0b7a003c1de8cab17f6131c0144033802200345f58bf703b202f45cb802d000e027c000882b0e6e0024017cbf9000e021404180bd172e002c00e836f046e2e945fd4009817a2e5c011802e800300445fb800d17d6001c04280bd172e002c027800100122ff47cf8bf9005e1cdc3ae813d014d00be003809f017a2e5c005807707920104459803280232fdc0038085001600bc5f88011009e2ff40398f9f17f101ce00380bd172e01cc5fa80c707922ffa039c00700e622cc1ac4073817a0f245cb406f800e2ffc45980c7189d00460068beb03b202f45cb82c500221c945fa40118022001a017c00d04420b92008c0bd015a2e5a006c0070022031c5ff800d017a2e5c1e98c0109b22262008c00d00222fec26c8c01017a2e5c1e98bff17ea001c062857880232fd40088bf1001a131c6018279000e111c01781d112c62fba017c007013e02f45cb802f017d00465fa801100ee002c32e812c8023003400380bd172e09d45fd84d918020f4c008402f81ca2f6a006c0bd172e00345fd83b707862fe42dc8c04801b002c03b8007011602f45cb800d0256129c0178b79019100be0058077025e04d40998007013e022c04280bd172e031c4f08bf50f26332421c827b0b561bd40688bf0801b002c03b812f000e02f40068011916605c2006cc01017a0f4c5cb4007817a2e5c0058077005e2ffc0068c0303a2076c5f78beb000e04ac0084007801a309c0178bff000e2fec05e8b9709b200461e98c00801b00bc5ff80bd172e2bbc0038bfb06de01bc5f98055005e2ffc0038bfb0076004403b800d0752221c04e83a717ee0a5c059400d802202c45f8827918f202f45cb802d001a001c5fd845317fa013c3a987c7005e2ffc22b8c070d02026c0378bf30cb6184412d406f805e2ffc006800717f600440588bf104f202f45cb8c79005a24bc4df85bd103e0f245fc836f0eb204645fe8c070c2e3a4a017c00d000e2fec01d801101622fc413c80bd172e31e403b844f005e01c400f809d052e2fcc037892f0b7a0f3c03f406f805e001c5fd803b089e01dc038801f013a0a74039402f800e2fec227803b017a2e5c00880b117e231e403b808100e6221c5f9802f0b7a367c5fc802300de1f9c72e8e5f0082038c6ed406f800e2fec227802f0b7a0ea41b2806f17fa301c03b803b010201cc4438bf30c2e01f4602800d07ca100c23f8dcd0d2e300c0e88da117dd00be0378bfd180e001c5fd844f00ee00ec0408073110e2fcc30b80b117e20864006801104f2002c69987890f22394c3f287c704ae1964182867d08fe100c1f3853302f600ba040c06f17fa013c0038bfb089e003401d801101622fc413c8c7900ee020449780a901c1020600880b117e209e463c806f17fa013c05e8b97005a00340038bfb00ee16f46cf8cc901022fe4600802309b2383c5f58135027239645f740a9801a00440588bf104f202f45cb8c79005a002c03b8d711ade001416282d51c1e046c5f5407d80de2ff4603800717f6113c006801101622fc413c80bd172e31e401680770cfe170c26e876300e707745fb406f800e2fec0378377089e370c390406f800e2fec1bb844f001a00ec05e8b97002202c45f88c7900ee221c5f987930eb216f406e8c3b17f20f3460084d9184d0036601801101622fc413c8c79017a2e5c037800d01522fdc0038bfb007601dc21e844b08862ffc6038bfd053a3902006c06f17d610dc0038bfb0076004405e8b9700ee2ba46038c03087a110c5ff8bfd1c821d64006866b1da62fba037c00717f602f45cb800b00ee01cc037812e80e7001c5fd80bd172e002c03b82e1026601be26c8c01180610f42258bff180e0f5c0384007801601dc003807d00de0474263812f05c204ca003c0bd172e002c03b83c11802047c00382c500e62fac096815b11f901ce00380b100e5038e162800b00ee04d40888bba800f047c4898bff017a2e5c00880b117e209e407283c300e2301c1db8bf9044e1e443e3800701c619845fe844d1202)) (q (ReplayFast.packedGroup 6 0x7b40208aaf1b8a0e243328a8e847b15fc29b822788b20f7c45441ed819a3274561418783aa03345618869039a061a0eac06f156e07d450181f913a231c456284f90a0a3cc455341cd839a31c42fd8ac483a704840b341cd819a2b0c6388ac5191a061a066c24d039a074c06681eb0496089a0e9c06f156e07b4066c0cd04b9073612b81cd18e22b140378ab703aa2a7428286d108be033412e857f136207e42b2856313a22a9c557823d17ba19040e98a8e849b31c4562806f156e075454e850508d207ec0668586849701bc55b80cd04ba07d45018257039a31c4562806f156e075454e85050da228bc0ae82ef0c860c243888a830d6a1ef41a0824b061d03361268abd039a31c4562806f156e075454e850512122434413886b05f21bf453c86db06062a9c06689d0844f093455e8c71158a0be4301822684bb31c4562806f156e075454e85051da9089e4858227049a2af40e68a791ade08bc65a422780de2adc0fc822704ba2a3c3208257039a01bc6388ac50da228bc0ae8a2884bb27440e9c651049a2af46388ac51212243417c81d314f109366388ac5039a01bc55b81d5153a1414646886f0e66119c1264257839a31c4562806f156e075454e85050d5e1ae47cb8c6714121bf4074887110523b540378ab703d607d467e8a02839b19f463881cc83ab19f46388ac51f0231c45628257154e124c0ea89d10a323c7c65941d598e2075212bc06f156e31c456284f90db631c456286fd10de1ccc113824d9af228ba122c467042e2f7211ece6b0652116c5414225954e1b6c0378ab71ef20be453c82250de2087211dc6f1045b0d4438e4225954e1b6c37c806f06060be44e88a790a520892114c5fb030d089e0378467156d08960378ab7154e089411385f50c0e1bf455e886710e20e74403882909a23cdc2438489140636ec54e42278de2089c334822f0e09089e5538abd075a3e22112c06f09ee2ada053c641014d088e36984288433040c0b841e58a4636ea0eecec10641076e3788f63056e0d2476141d38b46180c11786f50b7603341c78f64839b3e0456241818a12345208ac20718fd01be08a8ac3030201bc2a985570aaa16242c58a9d151e074c23181cc83a713b408a8ac30a4e14745628aa70bfa39f438741cd94062a744e8810d01e207bc626406f830204545618909121a01bc56285270a42349c3808f130a36274454e8653154e07340e981db151e11d41a882f714f1076e320870f10021ccc79c868483a707340c0806f158a146c5538521153a13b408a8ac303a604943c58abd151e17e4387838910021f846b541d38b2a07340c0806f158a148454e852713a21c0469381151586242448688c7194a280c08680f118b20a94517406f80de073608a8ac308c61e2c547406f830213b408a8ac300de29e437887190ca6074c55386db1d8a21bc39981cc80df0604037865303b5073608a8ac31f0207320edc6dd022a2b0c2768f811d8a21bc39981cd9bfa1a12037c6dd022a2b0c0c084ed120e242c0a18c93154e2af40378ec710de219c3f08733100e0bec4e88523153a0e746b5848907b613444b8838b03b628bc32186850d1a09f432b80ab1c1d06060c081cd0b22164c6358909121a07840ee8f13158907764868909039a31ac2c9859103ba078622880088303349c38e81811589073608a8ac30aa6155c2aa854b153a2a3c7cb86d30c8207342cb8da7158a39ac08a8ac308b20be453c86f10e32194c7c08bdc839b07346d38ac4839b045456185571406152c7cb8553153a1b4c2aa8a8f0c8207643ff886b039a242448681e103ca1c3c55341e582ea00240a141e1822a2b0c0928abd0a123b1a0ecc33510fd07362c68553153a152c557848b022a2b0c2aa8a8f0c821b4c7cb85571406022c10580b707fa27440868e6b01e2102474d4115822a073439f8ac4839b045464e8abd121224340e685fb18d6164c2c881d9154e332427e839d1aba1a4c0eec1810e3107660ba81e31d0104560ec89d1022a2a7429081d4822b07644e884ed193a2af41d08a8f03ba2b1428d8aa709121c3c36f839d0ff6201c26981150f0229e20eec6bd03b313b464e8abd07422a3c293851d0a462b145538a9d1cf21c3a0eac3031589074e28e86bc839f147427141cd8aa6155c2aa854b153a39ac5478aaf0a120e240e38f348397155478e4187993a2af20c0c6f1196505ee27e830880e301c46ab415d945e0cb419d8a8305de280a0adcc6b08fe16420accc9102a70bc417f8af482a311442ed414f8ce2228c31b414d85660cac1614147853208c20a2c3e31942186209fc54f190104f624d85c4827728e452e878114b504e612882c6826312e47a6412f89ee1584708412d892a1332095c7091b8d003e2d28011001e2352092c6ed0cee1c6208fc6df100e20b4358411d8da63bba08dc1bd074d044e05b806882231bb438e40e589b61c72017c251005d038e30d8bd3061d03862dd878f0b4e22aa06ec0d7033503460de83aa819b08bc37a8603125102fe75a8efe817b2c443228a5e81672aa455140b18c963462056c25904be0a5c6ef40a98a0a0c22053c4650d09027e6788714810b198c38d40818926125c05a407f8552392a03ec125056e0d1a03dc66704c101de3208aac80e7006c082407191820f245eb406f957a17dc56140418aa21bbc3bf845b0286) (ReplayFast.packedGroup 6 0x131600a8fa688eb005423a44c3802a3eb2256c0151eed082600a820883db00540f6409d802a027200ec0150039126600a8498894f0d240ba44a58b5a2c4a251cf63149e0ba2246c2b706921a0a239c99f1f361512130c6631cf61c6436286c30de2150c3d5826088d300942a2445f87163baa13bc22f04ed053e701827709d2053a1bec6c50afa0df2229cfd301720ab2227c54f07e6004460c8544889700541cf88ff003911262a586c90d8615043138718888f152c3238714854f1fb467d8625054d111617f803c88871b942a68521087d110600a8ede887f005460f836b0e3110f61a5843b8cea1c6a21cc249005110de32385828863090c0b3442f8a9e3a7a1c5c67119250da63858d9284eb0e34704421f9d8a17f448f83e682fb16746aa40f98912088a066c6511b05025631e8c0c81270edc662403f8a9a1c8a01dc65503c100e629983f8806f195401e40358e1621fa015c63f0f510056638803b007200dc4f980cd002a00ac01a8095194e139a01ac035006e31c448a8303112205bc0b6842f040e35dc47a84fd0db6224410388af03d603a401b8039019a33dc378803f11ca0bac4cf82af11f6024c4b085f51a4a1dda015c015006e00e463889f305ca0cf4066803505fa0bfc453816d02de03a40f58cf7086224e401f8207133e22ec4c0896102ee21ec3ba401598e227cc638803b007200dc0668015122a0c0c4488275112231c448a8cf711ca0ca43868889007200dc37882eb055e0b9419e80cd09da3b3c015842f0a4623d447786db0912024c2fa86fd10d21ed43fe885b06220c3c10f80f902e6267c47d40f9891212a42558369071605dc0be80f88127239401b803905ca0cf456c82c5007600d47f082471206304449885fb1c02341463e8ce910d21cac5764015807200dc37882eb055e2b642768c7106620bf417f88a7086210bc291897512ca122421b801505861ebc40184ad0e1e0e0c783894c802b259421b8cf7127200544c08be3100a1ec40a64015807200dc67b80cd012600544cf854b0a82066408a8d290e2910de01b803501d203d40b38207117510c663882ff05fa229c01c8037019a00ec13ac09504ea31b2217c0370072033401d86c08853154c2c8440b89120892204c63b0caa1a120ddc1bb17ce2bc46ac44058c5e18d414bc29704b106ee4b781bb17b1100e32883930ab22eaa1f4c55b09890f9e3208c4487cb0d440ba43b580b600020cfc1c105de067a0afc3b502bd0f666a68d5d076235a210ac21516a50f0e024804f181d0f060268049009e308a1dfc19d01cd0e8e367839f8946128400e40db81b6042a1b5c71d0b2603142c843658dd631721aecabb029a2c0a145c2ff05150d6604380891bd21c7a1a3c9f705fa2b1a13ec2ff156908561ab833d06aa2ec462340ab83ce0c6410a402d815600b413e84491c1d0d16044809b0f310d0620584050c310cee78581b8862f155423986a5086202e418b431b891a27620d5c33503550c5e727843085f713c46e987dd07b1047e08f88230afd0bde320887885db0d3c80142e789ee123c2b084c885c70ae475c42e18dde0dbc46883a885bf119434641418ce2050216ec5a50d9d0b5e0f180e485ab006c08542cb938a0b2a167c8e705fe24ea079c72f13fd03c66e8810a81df0b3c07980f101de2a82167c9e3137203d44ea42cd9dca281a165ca8505fa2772163cf57157506a663188250da60e242308503023a161c0d48c6e8347068c154c9b705520c0c50342a985fa26da14cc4730d490a563988293921e3bea147cb4703ea2872146c5150a810a2e18189d281bf037c5ba4289891e3d7460442858bfa1f8a141c0ff003907863218686829f16a40a740c5818a0782140c26705dd09fe3268f2683770eec0dd426d8c7e09b213dc54b132505460638150800b031c00242798a960faa0aac1551b9509de2d48d6684eb1464679426b8de617ba130c6470f2d06e62a681b884bb19243c7424d8dde0872125c04914d908a62a98fc6844b1b4c61741f98daa398a0f6c557073d075615c8fba839b190c57141bf866606fa0c3c6d51d9505a64498fec82bb18bc31a84570c4503465398ee880c3113403040cd8d8a3922038c07111820f041dc83b3179901c603880cd079a0f145ea40cd9a7a0f4c5e4407180e234fa037c6c30d96034201ec03d019a2b0c6388229158900f66388ac505f229e4378871d00de05746388ac500de2adc0b48aa709f21b6c37e88730f9a0334561833d039a193c01e8909121a0be41b18a79053e1bc41a8834f030e234a0e6c03d00de2adc6388ac502d22a9c27c86db0dfa21c44148d91151d05a66388ac502ea0be453c80cd158605a4486890906a21bbc10e8f170692319c1a7809d145e31c4562806f156e14340668ac3007a1b447768a8f0c9e061e23b8f2682d331c456283291d562a0a020ca61015100f60378ab703f2274401e8a9d03ea280c0818041154e033456181d518e22b1464e8abd039a21bc43387e1100e08a40b484c307060e4c6b98a8e82d301bc55b8487092a37e42b08aae807b07540668ac300822a9c0c387fd00de2adc44e83830bfe2af40e68867100e21bc3f08c71158a1294112857b095603a424486db03f227440f5852904520e7426983db021e00f40b44041830e1ff40668ac303aa01bc55b81f5140607e44e88ded153a))) (q (q (ReplayFast.packedGroup 6 0x72a35ac7350e1d1ac62ab82070206148c4e146a386620ccc4dd469786620ccc50f440988ce1022348c63f0c7a28da343c335066627ea341c59d0ced1a061ce8d048c6f18dc492467f983e13d210cc5230431169e377836a815f1b24057448589f212121b1c6c706c512d637788d084af1c2412b43c380363c420d1c5a703450b6602583c281bf0b6406f4131896a04c2273c709178501062828040825f1c2c097437f8dee139a0a2c63d0289038632880e0825b153c09640af86fe02ba33bc6d50dc119ae25988de8ccb19947da46678c8a3d7a0bec6df02f91996284850d14a90d8e3668363133d198622c874a85af0b5c38e465d86620ccc512463785de14aa27ac125192619e427a462d8dda10fa311c70901f1185e2b082888c2714142798aa2843705d410d81428c0f05c406a816e8bfb0cc44d242bb8462091a0c9c2bb069a064c19345d58baa039226dc6d909b517ee1998329146914ae19883331441144617f8a1e89b71b6c36e8adc8247048c6d8411b8a961b0c08d429f8bf60a7c06284b385fe0be453b43a780fe08c21bcc333066228c21b1c0ab0e390bae2d1865a85cb2ed44a28bc9078e2f5216dc01f0bea0b6a170c56d0316039214fcc9d018a1be42fe8158838f1ae4254419d85fe071a0abc2ff14e1031600f85f50de203140ab85a50c923fac26184990d9d055e0ab829f0c6d055e062801f0932055c17086f10df217d42d1822f1ed602d40ce84db0cb6375467686790cee006c3fb8713002a14bc3b080730412165428887471aa50a7e0ab8c9d06f106762d1801f0bea136c2dd4157818a0b8437886f90da2007c2fa82eb093206747f585a7072218e438986cf1baa07947eb82b70a4624940b181570c6e0bfc11780a118ce3dfc172829f10820cf43e483630bfa28120cec4990de2007426182830c5a0672175c6f1003e17d432682eb1fd6130c30984990506067609086cf05d2039c2d98351069200fc011819c851b16cc25940c58bea031413b85df0c6d046e364828d0e31031608d80c506f30c0c30b41c980ce0722062c0c505d6046c31b42eb84761bc400f85f50aee087416dc623013908b65cd871883470e3c78340c582361be417085290c6e1bc400f85f50582068c02f81210b5e3fa411982350eae03140b741a3858219b42fa86f1003e2d8c175860709be068c11682da85d70ae417542db8cda007c2fa82d30a023f7a0d1c233046a0b6c3ab8def02dd056e1a889328237168c378811b05c2068c1178f6b0cee17d464e86f909aa14b42dd8f070e26056a0d1cf6b0cf219dc00f811b047602742fa86f1045e33b42d1820b00860754050801d10ea0dbc2dd87130b29046e2fa86f1045e0b8426a86f90de217d42d185bb1ed619e412d8f610e263c1c1708379129214ac33b822f19da046c1d382b91d9a197477886f906a23f347ba821100d6068a32ec5a30bea3c1c1708f6b0cee1bc41178ced02361b342dd8eeb0e2615021bccf6b0cee19e42fa86f1045e33b42d182e10df2007c0ea801d06f214a477883510eb6027402180a1018605ba32cc3790a8117762c280270ce60fe226ac5a319da0dbc7b242e189aa0b8432c801f0bea19347f584c3190a16cc32e42e185c2135632c863685c3196437c85f50c9a0f942ee84d50cba0dcc1708c6c8cbf153463d44d5803e17d412684d50c47140423c8756839f04a40e7449f893e188a32ec01f0bea0f941268b630a02169c02f86a31d2115de1a7857689b70e4426d465b87263c1a32cc5a31f52007c2fa822f04d600720f2c1e50045195e37b801f0bea1694324825d0c4e131c26f82b7080918de2fe85fb0c6d193e24c862c8c6f0bfc55f44db8b46136a312c2ff0c4918b61418a3e8c4f16947d4462586062722175c12105d608d4102816c8c471bdc7fc44b389661b3a30ccbb31bf5185e2fd82ff139d181e00f85f50c0d184e00f85f500be137c5b14607803a017c1c78b628c0b1464019446f88ee11bc04e45f18116026410945ef8e1a2db22f6c3311e95179e17f8a808bcb0ce407a82228bbf198c16045dd8bea193c03f801f07ca0934280809d08ee1a922ebc5610bad176e17f8f508bb30bfc55245d7866a30f22eac49b1161174612c86328b93125436744db8932136a2e1c559093212fc25e838d0505128e15b84a287370274678839a8b83193c78c4219840e08622dec2ff157116de1058008887f152c21f45af85723fd22d5c641006916661a48cd28b1b19e433b809c8b13190471845718ae2368a14cc64f0531160e3278dea8aff111c19d45798cc61a722bbc66f196d0dae1b587188ae302246d2420d8116026410645118a221c722b6cfcd0e3914460dc8fcc87d33da404e82091d5a1442164c1030ab6081c29181c90b320b241f445638dca0dac78945378ce23632003c0e5000e1c72040c6c90101146e27a8209013a02ec09b4515811211fa288c5570b2101a605c8068802b00547e343a3802a0e8a1cfc015073d0dae00a836a85070054141415d802a0572062c0150189140600a8f168263005409844f5802a3292273c015125101ee00a807a89c7005472044df802a2dca004c0150011137600a88d289b700547e0405f802a017a26cc0151d2d135600a8e80899b00547ce44cb802a2362169c01505a5132600a85ae83ff00540ff44c7802a3e7a114c0150451) (ReplayFast.packedGroup 6 0xbe4538482b856e1722411c05b07c630da24bc0c108fd0576614815c83cb37b40f243f58b5a0fd2057c455015d09d624b827487d3190461f439b80a60e6a18dc55707d104c619a831a8203040409842e78e160b9a32fc6ef0cbd07964ce81e48897304c225481f89663bd240ec67b0e3a11543628fa090370af465747f98a1228ea3e0c2ff0f811fc6284838909691fb617f89cc8fd71b0c2d7805e8d670c2435986d905fe2a345568a9a8fd31544640434f8bb20c22115c34f04563e8a1e1c39117c2130c1e1805f0b9103ae38c80eb18fd1f8e1608ef1080e0d3c07540e7856e063407e81211af6039a1f3c3e71b92194c62a41db8fc60c240ed85fc8a2713f428982ff13951f9617f8c6683bb1bc415b8349186a0ba43f281dc8f6b0bfc3da47e5856e1f923f3cbad12951f9669b843a89471bc41a484a28edb1db401f82830a5d12d636881c710d21bf43578a60838f1ff40e3449d893a050a10dc7090889033e77980ce839f086c25a81ce8bb31b6c36c85d88fc70bfc7cb47dd8df23e923edc2ff0f751f5e1be862e8fab29342fe88408fa716743754511872214423e3c20502151f0e0b8883f02cd1efe15b8c828ecf1efc3b347c18f7600d4558423990de1ccc43487ef04711eee3dd8a310c8a2a423dfc6430c8228da3dec6630b091eee320864314451ed62868f488dcf0bfc37342038406082c03d47af8c921e1a0e3c1c7108108e642580a707be08e23cbcb0d00b62962349c50f0d2601c23c9c38919dd10ee02f83a284bf10ec12f479198521dfa3c7c475069e1c72260c51909811e3679f8b2a8f17114438f45f38b5217ca3c4c64509122ce2311ca6914ba188c52c477f8cea19cc04e477784a21dce12a8c2509cd1dc63b88b0b0c8a295a3b8c6430c82291a067c6ef0936050c38e829d0cf612d422a80ce8ecf29043228ad2828b05dc24781448e9f031c23e45d783ea175a172c75114a21904535409385ca0d8404945218a4237da398c6430e9d0b965e2873105c9056e378815a8ecb3cec2574763860e1c7a3aec7010cf51d6e590839d164d0ef65a78b8b077a2e221c0c381003917762ee8371004d1d5e3868709160d1d4e6c68e130e3510ee12c879508751d46322864316390fd61fa86730c5d127611d82d288d3115423444418a3a12721c0c39f070108de11982370d3d02b622080ad003910ae18486d90db60c0c4f3400d801a10aa2d3c51d0b4d1ad6385870d05f22b22227c4490b8a113c79443c98dda1ad206ecdcf063e0372049cba9197a0f24049431f812e096c18f474f8666214a3a0c05b1b091ad62d4885d114617aa20dcdbf083615021ecc94119921a721ebce2f047e11e435241338266059a1e2c55717450eee0c8855109420fdc2a343b996561ad457d42ad8b5a02b605683d685230a44156415f80e2090c0af43b38086082c0b7415f82be3d141d98d4b077235020afc3d902be35241dd8d3e87670f141d98d5887030fdc1c0473d928e22dc464473b91ba094449d441995fa3f6c52e41f38a86152438984191e5a07ca39bc097010e0ab22bec6ef0af91cd6385870d1601141e30087bf048d13be2838967132e13bc4bc43d787e21d021e9c4650e950f461f88026879f215443083cb87a60f3c1eb83cb07a22f320aec5a50c920572287cfc511d6351c287473187920ef468b43d3879e0f4c1e683c517cd0f4e5e883d31a950f560318482879f0f541e783c707922fa21e7cbe5079e35a2397c7611282178227fc9e509fd1cb62ac84328c6718c4319805708811cae338858487ab35346a483d5179d162e2c583848833106477a472392820e021d8c4db061105262ce865502910b965df83b1178106ee17281ba8a1f23ac69744ff89fe143c27b89e889ff27bc27f8b308e0b11ec03846eb84a2139a239c54b08e51ad61288a588d63118458e432f8e1a0cbc11146918fe6118c1c48bb88bab118c2ea46878bf217ee23182fb87120bea2eac389073a0bea2e0c6f1087d144602f84c3190913e611d86f10a963bcc38c846908aa0fec23984b38036066222dc6db09f20c2214cc70d0e9505ee22d85d482af3e2c17c829902ae05ec14f85110da21c2434b8f6d10fe1ffc37c8a6f052614241c48fab06110a6637c8a7b0966055c28e817b053e1c8c3828f4f14de0a54539860d07c614246b2415782f612cc38482f914f60a7c37c85c102ae29bc36d84f30d221a1c2fd8c1705311a460bd86f914de0be40ab84f30db612cc53d85c10e120a7c1038697039617ee7b683088b8305ec17c829f0df2055c53782930db613cc35a417b8966138417c8a7b0966148c2e086910bf61a1c384829f02ae1b6c0bd45fb9bda1ac2288c4b314f614742aa82f911c6169a259c5fb05f21c2414f86f90e5602fc3758a6f0c6e144418480410db20e0c25985a30c063c1a395c5fb05f21c2453d829f0df2181431b80bf02ae1b6c27c83090a2318fc28845fb853e17ec38486f9017e243c31e850d0da221fc435885f0e661be464684b3193a056473280a68bf70be434382ef0bf51c962a585928bab1bbc2ea47238a3a3c6a382cf0b00891bce28e85571f0d1bae37c80bf0a0a29ba374c11302e11b9e28484fd15291b8631f8a308d7b123c33b46138c262a5427c8a988d730d8c36745c1841e0c5e24c8dfe8533193430683170b820a6422a85010406)) (q (ReplayFast.packedGroup 6 0x1c2c404880b1022210441386390ea20e4c11e40598e1629ac1478a1d1dda2c743028011166e299c2eb403b83460a0c20140118b4a0044301865a8023181400a400b8ca21694397801107e6220c69088a302a2002c6154029805200ec36880c50fda016417f8a2b016a2ad4246822b14fe096438687310ca619542c2803c80b33b7406287b505fe2a8c51586db0c863b14184886f0e1a1ccc53f86f103c20d243298720802b16941c98559093200541c68282807700a45688abb058e016405a8b4300761c342468b02816b180c117837e8077298c55d83370c861b5433e8841109e0b1c02c82a50bf200ec3a587311ce217c4329848d0456169412c885c80b3298c32183370daa02d4294835f164a016470c8f6b0a6e1cac5818e71056621f202cc2a5166201642448643066e2d0c2fc839d023e2ab40708b14823f1c245c7872f1ce103861528643066e1b545b6874b0e620e0c22c86551bae39c202cc4890c860cdc36a8b3b0e163cd438885e5155a0e0c3d28a17162a09cc2ae865100b2038421a85f50cc102d63788b31016a1c2c386870916762c0c7388495056e0b7205ac6d50cfa02d45a186031ed60bac32985f1039902d632183370daa19f438887a51082213c41782a50bf205f40f0874b1ce2194c2f885a505462172059c10309323f5c00a84bf09860a32058c6030b46068c05a400d87de0032017c5f90ded00a633e8ad1005202c4321863b088a00bc31382ff060626ec08f87ba805f18ec22286390a1a031423385f30bb21bf443888290b0e031428686fd10de1ccc23386430cfa0bfc05983610f761a2c01740b18a1a0314368846701621abc36c81fb0bda0c3a0fdce191ed614ac70240b18a1a031423386fd10de21c439988290d1a0d842c3402988ce19f45688d990de200a470c86030b463dac11782771fc2194c29b81d514ce1d5c00e83a5034611ec05881fb0daa3f245bf41fb8eae19f453384671082213c34481cd14ba0c04095c36109ee1622058cb9317b900a656884670cfa00a432182e514ce214c53282a10bf202c452e8627023f123405640b1873a00bc329811f0ac23af41cf85c4805f16942f080b107be117475e402995a2119c6cc80291f1a2b0451982a51af2213c4288837106204ac0fd88410d4e1aa4739802f0c3212347a382210b4a173432a8872805f39cc519867d150a00bc01e86270a220974056824108f62e020fdc70b0e1a095c5598a850b4a1efa095cad1005228cc2338f8d1af2215c41488511062202c3ef8ac105322aac35386a90d5613dc1ce8df90b0e0f6c2e785cb09a6159c0fd828719b900a656886f11b321b5401485f910ea29940958657091a2d2458282b304aa077619e871c82571b542338b33025e2cf40958599143237040ee8b268257119c36a812f167a13dc5328b050e1a0acc0e68e990ca60d5c12a8565169100a636a8ad108ce1bc46cc802910ea2994152874b02561c2c3868b49167a2c142d28599056e123450c85c91666370459340298daa2b442338d990532131436a8d9908ce00a43ab874b17ba195476c40298daa3664233802906aa2f74342870d0e6a215c165813d10523c843f48af709da07c450643558ca6159436a8735145100a66cc8853148a08ac386825900522f7214ccad11b320a6478a84670cca1d5c32a8ed90e950a6656884670de236642d2872f06aa0a64262c619044213143298ec8898b2f7434286b70d5e2a2a14cc4670cca194c26284f7054a0a6457e44c58aca1312332c46717ba1a1435b870d0d5e214457e88311cfd15962d286f10b0a346c45181d50039131639a830e86ab36642338a5d09ee04bc1ce8ebd061e1c345c78a45105614a2187c467098a1d2a151c24910910a8627683170cc9099615986df09120a84151835504ca0c3c3db8de11016211c0a6896b0b3e168407680f70ace159471348838b4a02c2440c06f1f2216ea43ec2510e1a361c1aa825488330acc20c407b8c8e01ec34e487b94b203d44fe45d1894e128a27fc5d1021113161b08e9884eb0bf443a839d0a5e13fc16384c504ea084415483ab03ea331a17ecaab05fa27a243ac9f105fa2b02262c275098921ce4fa803c90a7270417e8a32909b3e0c4f145d1857203542e8483f86622462396c4f10e59073e42981ce86570cac519832d15090cae19b832b14891bde37b840887ab235443983d51bad1e3e2448f3301f11cb624486df04491c8e1f984048def21340be46b19576280455046198de221d21aecde106b917c66b686b1168d00362ac800d0e590c465808ab305660c422e8c22f1e450fb61f685d08af320fc0e7445f89361fa47d8845f18d9002e05c8453060e002a059cca305fe02cc6bc8a2684330bfc55a8a2d1a622afa0e4c553040e040c0e48218885b08ec378878e86a310b430440858de215dc042857906a211ba1dfc01d0932056e15c812101fe056c1df44e58dee14740948d8109c90fc629487c30c3217c41d6815e871b0e346ef83f10e4509e62aa8ffb04f2027243ac349122121ce325809b07da174432583ed08a222a2436c44d1d7521962ae83f303161512430c70d065621021d8c70b0761215638581d8879319c41e447d78d921f5a429c1290a3a0ecc41f48458a3a165a41fc23b0de21dfc38c45f38de219c411785f28d73125408d86b8907b14cc274482d85fe) (ReplayFast.packedGroup 6 0x1f446285190d6501f67ac85da807700542ef8f15002a3274326860d1102002c2ec85770bbe096c31b850d018a2b443f2807d010a14a46ae8d130bce0e7401d844501522be41288a52810b193430686f11e863fac1df855b016501f600a8c9d0c9a1834440800b0bbe18dc28680c515a2176c2978d5d073a00ec21540158016143406286d100520a2c1bc8015016a123403e87e500b2021454f80a910be1b643998218810b0164145848d0fca04a406286d11bda197c30281db0faa1b64427821880fb123411582590c4e009c2be8759015a357c360401580fa3c54378807d06920adc174810f0052002c70c80c50a1a328c36d86fd10ce201c437873310d6005454f8971073a086203ec00b0052328c1bc80c500fa1f9402c845a80fb002c062850d0052328c36d86fd10d21ff4435828b15a20e2c2d286490e5e00542948a9f0ff212ac1c180e904ba090c202815f10da1f0a00ac37905161b4407e80150f81019630681a30039016622282ff0dc100ee222863f1f31002e0148ad100162d1c531864d0aee32745a1860d00760b1c2ef83e5049a04a42468b45013a1404581863f0b3a010c13f869f04a21334329861b02ce20e4074835c8077002c5688029168e32745a18b310dbe15dc55d8a63066e1b5416385df04b62d14384863f0b3a00ec7a18058807732745a18b450b3a18fc384860d16620e7436f83370daa00ec02ccb2501c21e3a01dcb3b168a327432688811fd600ec7798b1507fe2c0c1f18cfe801b08bc13584c31fee0072005c02915a201640058a33158e32742ef8ac11b3200f42ce863f001a050c7788ef30ca60cf45428fb709ce1ab4071400d8c9a18342ef857704b632745608a331556220427b839d1e8614a46818ef31f6d002e02c86f115a2002c10e8f43001a126c1f28c9d18da3bcc3ac83a91f6212cc5b0400d80161dac00585771e8618342ef825b0de2087464e83ad15a2019400682b7069201f41748501013a048413f80430216137c23b83f0801b3664326852906be1d5c1c2854f1ede00340428b21142602c458740859ede1d5c36a8841104a021458b81f1143102163ab86d5073a1b7c68182bf0771003643d862280171b540148ad114d60cdc006800b09360d1c636822b016a04fc246825908be1d6401380ce801700a456886d514d60cdc0068b2d0a062cdc0058a67169a1c2404280f91612166473a400b966e14a4596850314d626cc4d786f10c9216942f98b4b0e5e0e7408185991612002c2f8847b1aad002e3978503073a2e3c24483370daa0f54005838304ca2db2081ce750f8e3182006c02915a200344c58346801b12540148ad10de2003459b83470be20b9427b80fd169a1c24445828f0786079207ec6f10c9216942f985c90e5e0ae415b84c307020dc420240bd8b4a1c8a058c6450351019645c85310205003624a8651062e0e4c29781e5001a1db202cc02915a20164563860d0c9a32740588b7d09ee3fac5558065003902c62bb8c9d0c9a183455980b1154202f41f2824d0a0209fc21b846f007a31cc54940bd95422b0455585291102158411040b1993a2b04378864d0c1a2acc7f58499003a130c36780650b4a2aac01e85610dbe0e741448a93007609d2042c2b3066e1b5431f887c80b31b545688059010a038405880bd1e190386276864d0c1a15dc45c835f07ca09340948501013a09fc34f8043099a05ba042cad100b23664326860d0aee327436a808514be3c3459e80bd01c212341f2824d04b22c0428087bd0d3e2cfc329863f0fa503865918b3d0c9a1b54597852911021b7c1ce8b8f057e177c31f8b3e817b3664326860d0de23fac01d8499003a0a0c26185df017a048417182e91b2a3bcc43c8173067a1ecc188408595a200a402c8d990aee1b5438580b102b604ec042848d07ca093412c8501013a07fc3de827f008611dc3e18f6f01d203f400e805f16260abc18640858c9a183464e86f10daa35fc2948881042202147788ef30e320cf457e8663083102162b08acf0442299458b8085044e0382108c70b164e2c8436f839d0ac2134440485df0f1a210209dc60d0aee04ec1f2824d0a0202741c2827f08ee157a09dc70b0c9a32741628d7f0a522204108823d142604ec2f286450c7e2c3c0428b34847b1c2c2b08acf0442299450c8b170bca0214113c63f1691088636f839d19c633bc1e38d5c84232c9c590819f8ac20e746ad415b8c9a18342bb8c9d15a214c4081815b07ca093424f85010212007413f84370d3e068c3a384cd033d056e43a88530c9a15dc17e888109460e7416582590f7a340c12888728207213410882a9021a34e2058c64d0c1a32743788feb0932007426186cf0b3601940588ef31ea6056a058c6d510ea0bf425182e705660b2a032c24d07523a4202ccad100522d041a380590a0613dc596898b166d01663858a6b066e1b5402c8b2d09160194058848d04560964081815185ca2ab458e4103961229ac0818a670c4e02b2081c2b3066e1b5443e8b4d0c4e0f4400e40e189161c2c79a8e1106d20e0c11340b1966e15845678b1d0ca203840588b4a81c3158424586df1bf20e74404880b19de2044413838304790196596828f143a39d45f188050ffa1df441280650b022c242468b3680b329ac02c855b020637b47eb8b370ac2123c0708df91696047e3018fee81c3)))) (q (q (q (ReplayFast.packedGroup 6 0x30a431b8919135a268c46e87090b3a18fc42f883b186a00a41674041800237d44c58c290122020c2418c350c2a02c43e78387059e0ca402c801f00ae014402087f107060d42058c0011bea30a461a8615131639cc00f89b5132e03b441f89670a060c3a01dc0b1193a0004073803b0f9602c43068c2901fa30d4071809100320ebc00f8055134625e4090868081fb00ec5bb80b18002006408f800101ce00ec3e58c29026a0b140588c35183e1854739804701c6223448c89a312f203b441f89671afe033c4c240e3803e015c02886e70bb23aa41c386fd10d221bc3fe87e10e1e18242aa865118b610cc22c83831ad60bfc48240b180021f2c614801f17c2083c5bd80e3186a02c42ec8ea909fa076a058c9b5135a268c4bc898512a222fc058893a807703f464e80010f0230a43068103186a13bc0488019075e007c02a85291aba344c090803b1d51048639d89ac820700043c08c29041e1cf461a8ef1067a185431b801f059e040c48c89ad11ba045e36a8fbc81fb039c0008019023e045c0008c2915a2007c048808300ae014424180fd1d520e1c3fc838307120d4208bc0010032047c0008be1003e30a410780e306ca30d40d28f7b0bfa03f4081c7b5069d03f64d189ad12f226d4017899681db2ef44da40e780022b440b440e3975a1f9c31e89a681c328443ad83b90f2e3082062c75d1e2502a62338ce2814318ec2f2409f8e121ce200ac39d1aad003626186f10d9d002e2b08ce2800302a40008129001614741d9849d0016000405481290a3a0ecc2728578800b0e743c9400180160054000800d0fb6003400580a901c2081c2ab809f0582101c491844b000a114424b87e30c06028204fc00b04761bc400680a901c2081c04f822f0c063dac2d18e190b5e13542c6856d008616ec6a9879b0141027e0068001001602a407082c90dce03142ec809f0a56038c17f80e706110166222863b00b1038605480010016003405686f101c21f6c3738925018a038c17f80e706121b6c3f88a8681cf1c2c3f88a8881c72a5c38583090db63e52070c11b06c60e8a056c5530a46193c24c8391097902a600080c50df2002c05480150516190c05684e10c4a0ccc06687f1081902b600580010a2602a437c80150516190c06286d1001a103423180ad0d5e07ec2ec40ad843e194c16040a985fe3c92006c0cd0015000600080a90c060032054c00100162b4427084a70286005473981cf0596194c1a3885310ea1c34040c5f90e6100060058001002b1bc411d821d0aee0274280847904fd000600a800b15a2020437a822f0c063dac2d18ced08ae075400e81a306de16ec389823b0b1a00041058043014200142ca400185da08ec27f80010a5a0c6a040c015001602045688ac115422aac5638a331ce603340564081810200540058ad11b3202a459b8b2d091213c4070809f16121c34069815081c32b4459b8b2d09e2122450e8e75019a0b941978ef3161102a6040801500162b447398d990152034c17280e3013e03845998b17160a122427883890bdd038656880e0813f081c2ab823b056e0d2478a832101ce192404f40e185ca17e40708a5d161e0a94231874b0e1a3bcc57e40e38aae29645908b27161a17e42318d7910a220c40be8ba31655033e1ce84f10dbe088c3c7887f01ee03b42d0859f10161c9c4b584d30ebe15ac08b40a9802a002c5688e73019e033417280a901c229745878a130bf20e242318d791cc22ee2054ca6501522c5c50c86911001038607080ad8de20e742fc80ad0bf61c347798af681c329441ce8686819f39cc6cc8a59164e190c15285f91de62bec066870d1c362c3205aca4b0cb20eaa040c00b15a200544298081068d0006206885305520434077800081031bc443a8e730a5a17e42e08f0d0e1602b200ac00b0a42005464e860d0c9a22047f5864f05fa21d41ce88530c1a1bc411d821d0bbe15dc2e8875310e60b6c16582511a0900560058521002a28cc563807d054a02d437a822f0c063dac2d184d50cb602047b2865304ba2a4c3c187f7007a118c29182cb0d121d2413640b58016148400a8a33158e0a9403e8aab1b322b047c680b50a460c5c54981c908c6281c6bc805b109e21443cf87ef106209bc208817d04920f7c013803c816b002c290801515562b045638f8d1466033454984631af22144418817d0f5e21ca00ac00b0a42366400a86f5045e180c2d184d501023d943ec825d04521e0c3fb82af01d2148c16582c3068e214c43987ad04a202ce3d08848802b002c2a986f1002a148c1b540158daa002c290834710ea002c2908853054a17e432186f11b3200542d2864901fa3c3424c870b0d9e1cc46c382b90ca6092431940b18caa16740a240ad842e1cc2000c05b00d60002054cb33164e1c3c58b40858e1615841f4407d9466190c56340298c7e1b54159825104aa394430d40158c8621cc25186550b3a1bac165400b802a002c06280290fda3b742de860d0c9a15dc64e85df00fa09341f28129091a140404e87e504fe1a7c02184cd08de05bc52484ed06121b6413e407d802a002c01485bd0bbe3c5400580151dae1fb401485bd193a193430688810f6a177c2bb825b018a2b4404285291aba344c01dc39d0bcd005600580150aee32742ef8637007609341f28501013a09fc23b80c11bde067410d850d018a) (ReplayFast.packedGroup 6 0x9420380d70e321144058847281af101c392854b0d8a1504039c0731de902c6012871d02be1c640f3839b0cf501ce039852305a9022e0128725080e152c04586c5197e1504226841b0e2a02c406b8359002e11fa06bc025080e152c3628541089a22c460f871703da145440e40b1880e11342a582610c420d6423f408b8e3a022c0f3819100020392045c025080e1c64228815f0e3a010407582a70116000402c408b8a96151438c802502be101c228804101d60fcc3cc4041888e072c2394025983e152c01280410366267c2a286c50ed205a2020c54b004a3354058808b05ae1b14020408b8a96022c3628541133e035c2c884cb06961c7c0d28e391cd1035e01280e702c2040a045c0250a96335421f815f0e320584106810d011615fc35c80d70cf5039e2a58c1f0ac6110c293810c8163009411d8ef301621dbc371810c81633bc41608ef30476307c2a5820708d216da012c0010049026e2db8102804b005c01280c305221d8a012c0170a9600940dc8045016215142a0858f03be1b14250871d01ca057c38c822d0f5606440138421019a19ec106852702ca038c0ac8293023e026415d838908c60e742da8d3c804b005c60f854b01ce3c4c0a187190e3e292c36281e3133e1eac2c2815701e21ca4103820b12fe009404d8279013a132c7ff827b0e2a13b415d85b50526047c04c838909120ef45b6409b840e026c1a58815003603341fd4025840e078c0b2859109960d2c066802481e3039c789810281cf005c2a5845506f611540af86c5133e1c0433a829d002e38e406683fb003639a440a82070205038622781cb0cf5037e0a68001159900de01b8ac681bb066c4ea88a10336183c4ea40d791aa125401f80d70295033e23d8b6680df11c4239802503ce1c7c3478714804b207c01240178c9a108400b4051873a2cd200cc05f0b75005e30681a7000219340378017003208cc11b829b0bc60aea00cc06f002e091c376864d00de1b0c1d0879b01ba0754067851d0a4616ec6e8839502ae149c7b78d99002e141c6bf8d9506de0e0c36384ed00a21c7c07d8c7f00322db407040dd83aa033c29183a10c9a01bc36185bb072a0dbc3a28527193a01fc38b823101c6312c06cc15701a20a4c1f18e7680df033c28e83a10c9a148c1b9806f002e01442dd8dd1072a3f6408581671d82075428386cf01be000419182bc80df033c1d086cb0a460e642d1851d00de033c00b864d1b7e06ea067c0510b26155c2a980170c0e042c0b840a58aa6148c2c940178c9a183411f86a508f207541d0806704061c1c34f8e8500a23f64107801702d63b04000815703f6029410a82cc802f1934306823f04061c1c028820f0b26154c7398fd9124a0e8403381d51d0a073c1e0869f0ca608d409a810b05aa036406e80f1002e22b42ff811901ce166c09187eb02ae038c6bf80e11ede08440688293013205141788927019d051601e81451509033e17880ce8423286c5098a07142a283c7828a0a841f1934306823f1b7e1a92101c60d0c9a0f5a0fec47905a507ce0848a7c80a318342c5864d03e601420fdc01f11ba22fc4d68951104626120f9c64d1b410146028869c83e30bc40008af283b7000414941d5874218344fc864d0b4a1e1c3a241cf84b6180469d41b5856a1dca0d4c42f15cd056e0ad81c4834f228408141a59cf63c2a0d1c6f9020906761c1800f84ce003a082c00102b1035e06b81b50209066e37c8102830f0e74509416f80022b5c1788a9882d308240afc719053a1c720adc4270e8d054630986b0827f1e140fe413b89e225aa094c60f0205048673a8ac68227123c0c340ef8daa2182028c5910e263c6c090842900a216e41e740518b2e3c6c2c887130aae03bc090842907961a4c028854b09d2044c37c811e8227044c2848c2d00020a52077c73f01dd048611f8e8a8213282c07a8ada81df16442a5855708523c6c2cb81eb0212281c5598a931542122c1c480ef18be28ca077cf1b152610a455083890b22152c559848b0e16155c50389191ce6165c077820312fe00f431e83e3011e218c0d38412821310a42c885571e36165c090810901de103c09480f50712283a094c20b12ce0b4a084c429023e3c6c21485910a96048409485570b2e0e244a88a0f067204244028be30a16277c207820b05a504a65918389162104862c8854b0aae10a478d859712fe04845918a1501ea042440284b1095e1d94285848713d63c7c7704121885216442ab8f1b0b2e048408f80f505e2000450541218aae04244028fe5023f0004537410983d61df43d882c300020ac40904099800220b47448aaa811712e4084405780ae0fdc141803e80f7015c326811f1d1e04a41ff83f90116026403d4129825214f41c241298252193474786c90b4a07ca094c64d15ca1d12090ca0b14863cbc56a411f8c9a047c12e844d0b4a32e47a18744823f3bd44808b188233193478041038002276a07ec00102ad039e08c82690d39038e000866a8163098c21f409196de044c5ae40898666190c6c340598112021c1a940518ba62502020c815133d00ee1e5899b0a1d00a66578ef480330c7c0cd8dce8003039c01d80190002139404884408033010464e80411bea04a44c58001185218dc306801f0032005c65d80290fba0e1c42187f1096a18241c18f070d921a6a014ce730002)) (q (ReplayFast.packedGroup 6 0xd042fa8f071525052e1528aab008a038c73985290e5e17e41ce8467171e1d2a03dc6e5154204ec3618119070601ea0a2c1a915e502865708af314161224050413f8dca01ba09dc6ef0dca0d7a09ac6410a490396121825c815f16740a240ab8792053a04ec02705dd0256638811e80f701e40008157002e18dc01e8a330e1218fc79a8b6d156612245558f0b0dde00045d3817502f6050c5b0866f03ce02ac1a98197087500ee3268ae500f2005c01d800102ae256404a824d1e0601ec041801f130a26b44cb895108fa0f8c230860d1ac5025628b860a80f700ec0578c9d00021934306807f1fd601ec15586a501820aea03dc24d02ea02740f484eb0e3100ee00b80950c9a183435289591f5e030404380830d3e19bc33480af00f637bc7f5836d003a126407286cf0b6600ec297813503a60aea072c4c3095a039204ac60d012904d67f58282812b1934572864d12b2005c057807b0e9e1a74334836d00f2038c000809480f719b403d40af8c1a01e4361865b1e861bb437286f101c61bbc00b809580de026406c800901a101ee800869c80f3198c4fc85a50c1a04646f1841700f500b629487048007000c0164075800628f2036c1670205016623286430666073442f86530f420252027c0cd15a9013643b847c809718fc159877680931b941958cbf12fd011e5498a0700b628ca001c001008e000c17f88e0808f0be4001cc71000500262b08d75091e1b7c1ce84f71eb9000e02380091366000c45e8049009a236c05887a30ef607dc0038994808f00244d9898311b6012402680b1008e1bfc3ce4009800622f419a804b002e26540fb87790eea1df441d86ff009e260c385853911b625dc00486ef11d226aa027c003117a005c4ca81f70b06253c3bc87a1000622f419a8049009a236c3228270808f1c2c025804f008e1aac29d4003800601640a5404786660124026804680b3000c17889168007057c00140478c86399a001cda70006156c0a6400389da000409a8003009e04a4023851f0502016403688cd12ae25a43c4893c80db012c027870b02b204ec40b86d50662218c0368645101e232a036c2f112350166025804f12f605bc407893e808f012c027888f0d46227c672889b0e1606141408817112e19144314009809e013431f861f0d521c42001c1a100da01e403a80470096013437281611eb605946938f13015e05a41258c9b0002016440d8009191205ac0018401193214cc2bd856f008a247441082f3027d05ae125804b009a1884331875508a6326464a857b119e0a944c641698c561d4a0b2cd270e02079c000835282c305840b2804f0096013464b87950096013c0268de702d20a5c64b416982c205960db814c82c3349c024804f009a308c3d382d882bf060c235413b82b2204c40588f711e2158409d8e5682b3012c02781851aea254a0a6c1830e29052e000892a826b060c67d40fb8b3a16c407d4129826a04a40d341458e161af2099c4f11e1d03e627880f88247190c122411b800203ca086c001105902c619980b08217000435a40fb8bf21022078c001121d03ae0008a7281cf00047b340e18a9e0faa06dc1a3158d034600080d081af1b4c0e340c58002343a05fc64105bd02c63218312813719041e9409585461612045c3df18d101ce2ce809480df000405f4045808a31c455d4061909210e40f0404585f2000453a40418daa0cdc321886280530af425240258052009458140298002183c014402580020092014cacb14fe0bd44508b02804b29fc17a8aca800f0334003802900c20094088862d192619e41c581250dda307c2a5847309f21ae40f3809d01ca3bdc037804516ea01042c780c11f7d010660f8025024a324c0888061008101be0128125071611cc08886ed000e13e40f380e50f56046c1b1853e8083026c2034007805200943768c1f024a05a467e867f008201bc216841d000d01be0128029192619e41c58111024a307c23981e70a35010601480250dda307c092816919fa248c2a580410a8900a660f854b00520e7c2a04029804a152c66a862d00e6148c0858025071618b40398161080e1bb403780d3005101be012862d00e6058420386cd000201ba039c061020501be0128c930cf20e2c088862d0dda307c4cf81e701ca11d4248807280c33954012404180020b82012cc1f004a101c05880610dca349c380806f08f213740f3804080df018401284070a9602c45d180c480c3036c01284070162018404b806f174219ec43280e080df152c0308195004a101c0588447039601040c5806e80c3036c0128407183e07f460f8025080e152c08185a7011602c406b80e70d8a1bc42a0899f0f8a10c403040e7983e009420381030a96169c04580b10e3a057c04e80c100020d4c77b813281af009420380b10d86112406b406182ce03043cc80611e0d036e78981030a96009420380b10116036c67e8359002e034c3cc40db804a1c7c38c86c5133e079c06d8de90332006c2a586c50a82101c058872508361c54688834481b7022c012871f05821c64362899f03ce050c3e2854b0a82101c1a584e30182059a058c54b089a1144211408b811602c424a80da8163152c07383670161039e05882c10e321c7c362899f0f561612058c025080e1c942a580b1039611b406b86c50835035e0af867b0e3102c6045854b19aa) (ReplayFast.packedGroup 6 0xdc21e86490df2132400e84ad09b20d3410286cf06fa1f5c0a086730efe2e6c0248067017202dc3a3804e80a321a443587fd095219743b88034809f0aec2dc8092809307040ff8102806f0eec25683a2805b00040ab82670002055c029802b031a06440b9800b0df2002400e87dd006e0394016831d004e0f7c08f80eb101e03c2016c02f0002055c00586f9001212940de802c806f390c18e85dc805700ac00081570c9202f400480010056055c3248c290b4a154420283f7003a063c10281c2805700dc37c800b005e00040ab806f023e03ac082810b0a0a01242fa802a809303ac37c825d01560e0c0718e791b8900ae245850503361be4614852b0c06038c03b84670db238040ed8485141221a401582ad021a03a43fe81ff1b8a0e0c0728fb3003900de0008157001219d412f8584805f000403c81568057192c33983ec8017002c00083c502ad002e0668925000e1be4368811f01d603c400b81050b561ffc0c04009806e0014003802b0012002c04a86f10dda1bbc37280170c92036c3dd80e30bee00bc2358924806f1b9401586ed012a001400480e30dde2aac549801701b63e342ea402f813203ac27983b080570bfc002801700121b9437786ed01c602540158099020a01fc0ed402b800a005c00486e505ca001c00586490dde35fc37680e3012a39cc12e838308d600ac07a84af0ffe2154068402b9426287450781870d0d00562788b1e80171bc40ab8005002e025400386e50de21bb437780e31afe36540058b4d01b62bd459b859d0cee1fec00a870f163900563728005002e001c3778b3701b6025437680e31afe1bc457a86770ff6040c7398859101a0ac436b86c309e20e74396813309a60e0c0748121021e3c1c10384308017001400386e51b2a002c00a8a33000a1b9437780071afe1bb407186f11486167473986d70562216c417817d14b900563728a688017001400386e51b2a1bb407180171ce6002c5598037007a03345498073106a366417b400b800a001c3728d950dda038c73986f1066e002c0838ae7009e1954039883505ed002e19b8005000e1b943778d7f0dda038c04a8e73056200240158b1b166a01443434009819a0016372811f0dca1bb409d8005002a002c43480090de200bc022804901e219041c480d6809301b40248ef880db17dc2f6404990de1ccc1ad80be805f0bfc0024015800a1bc400a4009800a1bc4004801582ae1b9403c810480173b1c0714009827e1bc4002815702961bbc14f810d0012119c242400981d6001609d86e51ce61bc437686ef0dae1b14071807b000a002c070814b002a0ac4017800900da1c242ce8049166212243e8883302f9012637286ed01c6195431d870908ce17e40248bdc80db19f42a78ffb01c62d1429480b500a2119c6ab84831d7615042a180c107de1f1400e8cd500d9002601780050016052c37286ed01c61bbc0b78009164100be372811f000a002c04f814b0dca02845a68709009200ba050c0050b06002a04fc14b0dca1bb4071859d0b062d32017c07b002a0ac4002800b029604ec37286ef0dae1b0c04f8b35005e2d3204fc07b002a001400586e50dda038c73986ef013e18fc2c18a6a813f0ac43d484890b062cda017c40b0706046200ac0050016052c299807b0dca04ec73986f115b6051400a858315e9005637286ed01c6167438486ef0de22b8424486d70c76028465f8ebf1599002e002807b0dca1bb4071813b1ce61bc40058adb15d62b5400a8af5148600bc35b859d00b22bca03fc5f50ba900be23286410dde1b943788ae109121b5c0248dc1141632fc566870d049d005637286f10dde2b843618331023201e41c18f6f15e6027c44e400b85e201ea004c02f1655001637286ed01c604ec37786c31afe01fc0028dad16422cbc587838918e612a459a88010c9201e43f98733166e19042fc83e6800b01fc37286ed01c604ec37886d700122b6c5758ae715aa15840024009802a01fc37286ef1afe04ec0058b23161a158437286ed01c61bbc36b875b001237e430b83df10162cac4fc882704a62cb2005c01500fe1b9437680e301522c44230839d05f617e45a080790c9a002a054c6e500f600542b082b100fe1bbc37680e3027639cc36b80a905ce167458d80510f2502a600a86e50dda038c09d86ef0a521cbc0cf401580f601fc37286ef1afe1bb4071813b0dae05bc59d8b15015216745a280790a521cbc23d85f1002902a638582b10712089203fc0a90ca2002e37286ef0a5236546bf807b0dda038c09d8e730de21b5c361800b029a183408c807f07b2047c1c1823109521fec4018807015e03ec5708683166903ee1ce8df91aba339c2b085bf10b22b9a057cb3115d62cec0578b44801736546bf85f900162cc45758b45073a0ac40a4400b9b2a35fc0058ae1166a0ac407d400b88ce00bc595800b167d05365a68b4715ea2cdc5a0859d05620b9a054c6e50dda038c09d86ef015214a43978079166e2d040cf8b4681531b9437786ed027602a40b78b2116461584294875b0e5e356a054c6e50dde0264372813b0dda038c03d86ef1afe14a4397813f01a602a452f8a15073a190c5c785e481531584054414b8d8a171203dc6e500f6036c55086ef1556122437680e3027639cc3618a3300fa36640a5803d04ae00dc2ce8b6d10f207343988383106a))) (q (q (ReplayFast.packedGroup 6 0x5c01940158066005400b80da802b00cc2aa8077027601e4003870b16d61f2400a81cd08b216542c881eb0e060cf4081871d0a46002200ac1190ca61c640048015020500f62ca80a508b2002410b81cc80670544036807d02b6030c09a803302321c2c384800b007a02c40968123006a046c00e413580da011403b813b00f2039402381bf0efa1c4400280db054a04d203ec04500ee05cc03e870b0e1200f400280db054a02c40728047026b1194090c00f170638f45af40b1801604b409a407d80fa01b400280db006701e402284670066107a03ec07700da01140fa807902761c443be885f0fe61e840b9815b0186039402381b1024201f412480b102a3001406d4121808a01e40178121013e04bc1ef82d08243011409d81510b12048203ec045027601e402380e510be1fcc03e4121800a048203ec173027601b403c82d107be0f8c29a803d00fa036c32383150c69056e0368077027601e438686a10e221f243be870d060a01140fa8079000a010c06d80e50e060a943a0830b037d00a604f8028827b14cc1fe40298a8600a209ac545005104c62a38028825f1524014412d87e600a2091c1970051046e250802881b3154401440c18a9a00a2059c54b0051027e24d8028812f1c4c0ad407d83ea04d203cc00500f900ce02284ed16fa13dc01980fa8087025c03c807d01860cb4386804310c6027c4018029027a04b407d8151017a067444e4043808639ca04fc07d01b6030c196870d008a119c7c6812f01f61bbc091409780f20f242fa86ed01b6030c196870d008a025c7398122812f01e4021c119008501e606d81590186025c19f8078812f02cc3dc408d88ca039203cc001017d01960e48102801f001439b806d008e07d4034800f0902306a026c6d5008e2d92025c173026100ee178811a800b183400280010095001600b800500763bcc13f82ab02ca1c6438e834d05a500ee000809f0099001601d8004809b01341a680650d2a1c7a032c437009a01e404b808d00ca096c0c94079809a005c5d9404d809a19bc1a5871e809b013421b89f9018e138a026c8a1009a01e4063824680f3019c03c846f002e327407182d309c637346258719000a0cec01483e303b5013600b807908de327406082d309c6373402687191de6038c0028c4b0676036203ccc35114201e20b2c36d00f33fcc08c404b86da012c03c80668097012c31f8161800601da025c161193a038c2ce861102ae00ec0048e73009602fc03b81590369012e01d8003193a038c73980090b3a012a0b0c0210185027e64e864d0c1a0e9a010c2f1013d000e0018020828b000c0a240478006011a0afc00303e5037e00180de8213000c084412180060482076c00301d905660018fc880fb000c03e415780060caa0a7c0031ce9053600185f08297000c172414980060a3a09fc0031b3104ee001897e8267000c59441298006254208cc0031231043e001892c821b000c45f410b80062642083c003136903f60018b3681f7000c55540f180062c32075c00315a903960018a9281c3000c58740d780062c72068c0031439030e0018a84817f000c53e40bd80062a8205cc00314d502de0018a62816b000c46e40af80062d1a056c00315d502ae0018af68153000c52240a180062c2204fc003159902560018a428127000c57a407f8006283203dc00314b901de0018a3280db000c5034067800607c401e40638daa21fc3ff8de10d7d015e491802880a31254014404f854a0222024c13d0051000e0008002807f00fc014403787be00d62a08028805f1b8c014402180023d02008c51906e9001e00380288017153c0144003805e055c614800300161be40568102800730a4094803705ea037400180110015000e005829f006e1b7417a80450a1a1bf443787330346119c3dd86850ca61784346847b10e220a43f0812901ba30a424c8e0b0b0e074401a804907060e442dc828507ba0a0c1cb80030042302a024c1e5124900d637e886b0da20c2401a8b95005216e402b40378df200dc286806e806f002c61486f9006e010e0088102806f30a424c81a3053e1be423d8767020601bc34b8467006e1c2c5ca80290b72153402b8540806f1b44187402b99f600a663880d0802b148c2e1400f8186084a005c5a5002a1be40058079005600243e38c29006e01bc08f819b020a038c28285f71d8e21a443887fd1052010c1c180e5001e119c0148587003a07ac7d9404390d21ff428280790df204146e28239113a03ac0ed813d0219005637c800b0056169400486490f8e30a400a8585004e01242dd8e8f098e136425681930d9e1e445b885290336010c0b64049802a161432986f9001601e461485a5006e00242fa806f023e041407185050db23234434821f0ffa076c00783d109b1005637c800b006e012426d835f002a17d437e88690ffa003e03c800b0df201bc08f81050132119c3878dd3090a076c1c1800f01d5005601b80490e5e002c37c852900f2047c08280e3013217dc00a40499852169400484d900123a342524037871603f2016c55d00c618740e2402b81a60004005802f0056055c0048c290b4a00dc016804f0b720dbc7018048809f002400081570b4a002c017802b185200dc12e860300931f7437c86d1023e03ac08280f101c60e2424580511d8d00b6004800102ae00ac614802d0b4a) (ReplayFast.packedGroup 6 0x414007806f02c2006403380070012094401a8935022e20ec19e80131b16076a00cc00700120c140ab8067006a01dc072815907c61a640bb806d0072040c004870d040e0724739803c8027194c32a80a70e35003e0378005009e2e8a004c009000e01bc02980190012001c0248035005604ec007885f0f4200540ed80030076016c012400f80920024003802b0daa003c0364009804e0024036804900aa0392004c0270076012404080670056004c0168161066e155c36a801b0062006401a80090082038c37681250222324c2d180870696194c019808d09ea16341b58209063202ec4cd84ed0d9e04dc243810101d2023c03180f080830124779808100ce058419b86d5003600c400c80350caa167442f887f107601cc06e4009809200ac020806500110106024808102e600ac2ab81610daa006c00c80050e321c74329834b0066023433d8451022a040a019c01f0e61006e0138049006200d400281070036035c06d80fd01a21b5424780810056155c77980670126023c15881730f52038c376808c804f0004013400f8aea068400286d500ee036c0238033054a07d40078090804f0684002802700ee036c02382a5008201f402280691c7a2e02022c00516ba013406383070f1611fa020c1a10029009e0998019006a001436a82f101d602540548093054a01043a087f5049201141ef83e3004e019a022c46308490096152827280331c2c3848067003203645d1401980d6006403f80a5000a0284055870b000e016401240198e16001c0158005003201dc06d8047008a00cc152812080b3119406740198e12019c38580070056001400c40558056001c00280db0102019c384813f1de602fc032809680a700140824049818600040104035800a052a018c03101020bbc3798102806300140828001006204ec36a801100a60154024815f012a03cc0568643006a07d415286bb055e06ac42f81f902e61e8419e82a3064d0126018800300620ac402a803b006b004408f864300a604ec01a870b023603142f240358c8601bc008811f01ea1b5404f8029006a05cc1ef805903b6012403387090619016602d81af0ccd015601882f10cfa01643858709001601540334059806200440048053015a03cc0fa8095054a190c0ee81f880a719f436a8011028605d40038653067a1c2c02980590aaa02540a582a5039a07e4081845903d62112029c2f1021e169c0814031802200767398014802335f4008801d0062040a00ecd7d0022156c37d81030a32007470f86e8803b00446be8c1d0df600142ad810309820e0c060870b011100466be8103092635f40388ded0c0a03fc0088391000a00742638dbd00d602d40298083185204a4086810708fe04c4033805b08c60f8c618408983b60414231814b027611ec026801518de00ec02d800280e302c406a84bb0e26000403885bb0d962e1c02f40718162156c0008e2501aa030438584b7097615642a98d7d092617d4035813b02aa330c30686030482049c0a6847b0296038c064804d00e202bc41e814902ba022432a8066816312dc61940af827e11ec0268cc1175e0f34445806e814f1bb4071404380ee0c140668042813b02f403c8b7d1559025e03383e3017a122c01c81191ce60bdc04787b3106a05cc46180e3001202340618159067d023600982ef06d613d42c78096810f02c464940818c92004a02cce7300720bc400a4055809e00e402a80db01ca0114019806b00ee011c00782a516ba2d7c02c40558072013c00cc06b0daa0004082806f00760bc400181f5003202a41528b5b0ae22d7a027c04f0b4a00e42a980090f8e01ac02a80d701a2053c1da80b880ab154c73980b30e1600241c5871901c6194c0408002809f154c7398039002900ce0198044807315740ed8005007219040824039809e00e406c805500eb0e2405740558ab6047a027c55700dd00e6389801302ad00ce04680da805b021c100818918e900ae009864905dd004e01580050026365c0a54013802609240bc80051ce61c2c082804f02c1006604a809301c202b2009c01307be11ac04e4013827e00640bc811b0e16044c2358e7300020bbc308800510be218c39988170a7605cc1918325028e1b2c00986310ca619cc6cb80391d1e17d40378105014e076a00cc13f0031006e00280b9066e036a00cc00102261d3402a817902361c2c2358e7305de001443188170a7605cc0918033003616b41fa862f0ca601d400c85f5011222a4016848281131c2c0a68bdd020901d6071838f0b720d0c23d814d1ac6353c2e38cea806711ac0bc811b0e1639cc43188170a760da40eb800905de0154124800503420c1438c862909b2007401980cb02fe38cc04c85610ad2042c05b80750111048e0bc80090226001471c87188237122c08f411388d60bbc338814102f20024759837705de16a426b84d90ec1038602c80ea81bb03ac08980e08163115409e40af8a063cd2054c09500b603aa052c0a900b602aa03ec0db08c60392019c0af1aea03f200bc0c10069005603b813b00f200cc00a80e5002e036c05887110f9a01f438181eb0206029400487190ca6118c0e6407d806602c4036833d00fa07ac0f780dd0e3a029400440b18e16001a03ec33d002e036c03b82a5002a011c09d806d00f21c446c2877d049206b40b9830b01860c9c363871c802f)) (q (ReplayFast.packedGroup 4 0x32008c0f50075000e002810500f2190c001400f801a001400385550a3a050c38585a70b22194c00f80ed17be041a006c00f00a6076c2328013002215d4004830502ae1c3401a800508f6006408c80fb09ee006c028801707be1d84012882509f6094c0fa806d005e015c011838318d22e34267837116d21f1402f800c804b119400885750fde21044258b91171a0e0c1db852f007e058c5aa40178026003c004830502ae014c0ed8011003203ec00b801b89ee119404289ed0ac2123c22e86a700ce094c1ef8649104e05044058df101c500660078575000a11ec02981db08ca004c0088009060a055c38680350daa03bc5c2884f102e006404d86890bea17e432980e30dda168c2f485eb0ec217840338c4900360f8c6ba8d0904a201ea00dc0110ec2005e0288016803300241828157001e1c340ed86d500260044029812b0131004e004830502ae00d4386800f0aea39cc029801301ca005405e809d007201d41c48487006e31a2009c0091ce600d41828157001e15d40298005029a004c03381db023e1c3443c87b310fe1ffc42f87f300ea140c1c4858907d2047456f8c69082a22745b681d1014603dc1ef83e10ae6121c40c812f0e8605cc09c805c8027076c739800f00a6002418281570e1a19242d2811f0712022c202400f800a) (q (ReplayFast.packedGroup 3 0x4006800905e205140028109023e000c385848b0662088c01884f10131002605e86d3000a0052003c005003a047c0028e73001a019c38480030012122424580070016003c01d809901ce012c014400f800a0042004c005002239cc00180670e12001409d82230206002400780c48013026400180670e12001409d80f8800b0004002830500110016009800502a6004c36a813f0006005c386885f0f42006400986d5027e000c386885f0f42019c178801b0492212404a401b801a192c386813f0daa217c3d08841109e38fc07180950bf2018200cc2f1012a094442440178042004e009800981a60022009c0050086) (ReplayFast.packedGroup 1 0x638800118ae0032000c003000a002401d86d5000e1844000800d05e2051438581d91bc2042406f80070c22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30156 : (runProg 6 (evenMask 217) (s30156,get4 s30156 0) p30156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h82 h84 h94 h96 h100 h111 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u84 (R u82 Z894 82) 84) 114)
  have u86 := (R u114 (R u84 (R u82 Z903 82) 84) 114)
  have u90 := (R u114 (R u84 (R u82 Z905 82) 84) 114)
  have u66 := (R u114 (R u84 (R u82 Z906 82) 84) 114)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30156 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,(R Z4938 u90 90),Z788,Z788⟩,⟨Z1923,Z6897,Z1923,Z1923⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z317 7),Z3877,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5335 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,Z7279,Z2080,Z2080⟩,Z2888⟩,⟨⟨Z473,(R Z4288 u90 90),Z473,Z473⟩,⟨(R u28 Z1410 28),Z5564,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2252,Z7668,Z2252,Z2252⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z621,Z4642,Z621,Z621⟩,⟨Z1706,Z6513,Z1706,Z1706⟩,(R (R Z2477 u46 46) u64 64),Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5194 u86 86) u90 90),Z917,Z917⟩,⟨Z1962,Z6975,Z1962,Z1962⟩,Z2748⟩,⟨⟨(R u7 Z335 7),Z4022,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1184 32),(R Z5380 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2126 121),Z7364,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2928 u128 128)⟩,⟨⟨Z522,Z4352,Z522,Z522⟩,⟨(R (R Z1496 u94 94) u125 125),Z5759,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2280,Z7714,Z2280,Z2280⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨Z1782,Z6759,Z1782,Z1782⟩,(R u57 Z2522 57),Z3531⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3818,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R Z5219 u86 86),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u7 Z1990 7),Z7062,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z4192 u86 86) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1300 28),(R Z5410 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2186 u122 122),Z7463,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u28 Z556 28),Z4535,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 Z1555 32),Z5835,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2342 u111 111) u125 125),Z7801,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3372⟩,⟨⟨(R Z699 u94 94),(R Z4782 u86 86),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1827 36),Z6832,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2619,Z3609⟩⟩,⟨⟨⟨Z270,Z3840,Z270,Z270⟩,⟨Z1078,(R Z5294 u86 86),Z1078,Z1078⟩,⟨(R u36 Z2041 36),Z7154,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2852⟩,⟨⟨(R u65 Z428 65),(R Z4255 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,Z5479,Z1386,Z1386⟩,⟨(R Z2236 u111 111),Z7599,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z3033 57)⟩,⟨⟨Z585,Z4575,Z585,Z585⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6077,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2402,Z7833,Z2402,Z2402⟩,Z3425⟩,⟨⟨(R u71 Z736 71),Z4861,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1874,Z6872,Z1874,Z1874⟩,Z2656,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z799,Z4962,Z799,Z799⟩,⟨Z1931,Z6911,Z1931,Z1931⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z321 71),(R Z3911 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5365 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z7295,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2902 u64 64)⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4298 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1455,Z5584,Z1455,Z1455⟩,⟨(R u36 Z2256 36),Z7673,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z628,Z4656,Z628,Z628⟩,⟨(R u36 Z1723 36),Z6603,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2491,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R (R Z5200 u86 86) u90 90),Z943,Z943⟩,⟨Z1969,Z7003,Z1969,Z1969⟩,Z2758⟩,⟨⟨(R u7 Z339 7),Z4044,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),(R Z5387 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2157 u46 46),Z7383,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2935 57)⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5783,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2289 u100 100),(R Z7720 u111 111),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3321⟩,⟨⟨Z663,Z4714,Z663,Z663⟩,⟨(R Z1814 u100 100),Z6785,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2544 121),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5261 u86 86),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7073,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨Z386,(R Z4212 u86 86),Z386,Z386⟩,⟨(R u28 Z1344 28),Z5423,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2193,Z7472,Z2193,Z2193⟩,(R u121 Z2961 121)⟩,⟨⟨Z561,Z4543,Z561,Z561⟩,⟨(R u127 Z1592 127),Z5864,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7808,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3382⟩,⟨⟨(R Z704 u94 94),(R Z4789 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1831 36),Z6856,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2632,Z3615⟩⟩,⟨⟨⟨(R Z297 u86 86),Z3859,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1086,(R Z5308 u86 86),Z1086,Z1086⟩,⟨Z2050,(R Z7160 u111 111),Z2050,Z2050⟩,(R u127 Z2856 127)⟩,⟨⟨Z440,(R Z4270 u90 90),Z440,Z440⟩,⟨(R Z1390 u92 92),Z5490,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2240 u111 111),Z7616,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z3047 121)⟩,⟨⟨Z594,Z4591,Z594,Z594⟩,⟨(R u1 Z1669 1),Z6213,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2412,Z7844,Z2412,Z2412⟩,Z3441⟩,⟨⟨(R u71 Z748 71),Z4874,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,Z6879,Z1897,Z1897⟩,Z2660,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u96 96),Z5019,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1948 u46 46),Z6928,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2719⟩,⟨⟨(R u71 Z326 71),(R Z3986 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5370 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z7303,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2908⟩,⟨⟨Z499,(R Z4303 u90 90),Z499,Z499⟩,⟨Z1470,Z5730,Z1470,Z1470⟩,⟨Z2261,Z7677,Z2261,Z2261⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z635,Z4665,Z635,Z635⟩,⟨(R u114 Z1746 114),Z6673,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R Z2501 u111 111) u128 128),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u81 81),(R (R Z5205 u86 86) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1974,Z7022,Z1974,Z1974⟩,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z4060 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R Z5394 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),Z7387,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2939 57)⟩,⟨⟨Z544,Z4403,Z544,Z544⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5800,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2294 u100 100),Z7776,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3326⟩,⟨⟨(R Z678 u46 46),Z4722,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1819 36),Z6806,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u114 (R u82 Z2590 82) 114),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R Z5266 u86 86),Z1032,Z1032⟩,⟨(R u71 Z2013 71),(R Z7079 u111 111),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u1 Z398 1),(R Z4235 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1350 28),Z5460,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2210,Z7477,Z2210,Z2210⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4548,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u127 Z1598 127),Z6005,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2384 126),Z7819,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),(R Z4795 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1835 36),Z6861,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2642,Z3627⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1101 u18 18),(R Z5318 u90 90),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2064,Z7197,Z2064,Z2064⟩,(R u127 Z2862 127)⟩,⟨⟨Z453,(R Z4275 u90 90),Z453,Z453⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5503,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u36 Z2244 36),Z7621,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z598 u92 92),Z4607,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1692 65),Z6325,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2426 u63 63),Z3447⟩,⟨⟨Z771,Z4896,Z771,Z771⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,Z2664,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z5049,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1952,Z6940,Z1952,Z1952⟩,Z2740⟩,⟨⟨(R u71 Z331 71),Z4010,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5375 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7338,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2920⟩,⟨⟨Z515,(R Z4308 u90 90),Z515,Z515⟩,⟨Z1485,Z5747,Z1485,Z1485⟩,⟨Z2272,Z7706,Z2272,Z2272⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z646,Z4695,Z646,Z646⟩,⟨(R u36 Z1768 36),Z6725,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R Z2506 u128 128),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5213 u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z7047,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2772⟩,⟨⟨(R u71 Z363 71),Z4112,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5400 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z7438,Z2177,Z2177⟩,(R u57 Z2943 57)⟩,⟨⟨Z551,Z4414,Z551,Z551⟩,⟨(R u62 Z1519 62),Z5819,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2318 u46 46),Z7785,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3352⟩,⟨⟨Z689,Z4749,Z689,Z689⟩,⟨(R u36 Z1823 36),Z6822,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u114 (R u82 Z2602 82) 114),Z3594⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5275 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2030,Z7123,Z2030,Z2030⟩,Z2848⟩,⟨⟨(R u65 Z421 65),(R Z4246 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5469,Z1379,Z1379⟩,⟨Z2224,Z7572,Z2224,Z2224⟩,(R u57 Z3020 57)⟩,⟨⟨Z577,Z4562,Z577,Z577⟩,⟨(R u32 Z1614 32),Z6031,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2391 126),Z7825,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),Z4809,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1839 36),Z6867,(R u36 Z1839 36),(R u36 Z1839 36)⟩,Z2649,Z3649⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3873,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z5323 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z7247,Z2076,Z2076⟩,(R u127 Z2869 127)⟩,⟨⟨Z461,(R Z4280 u90 90),Z461,Z461⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5542,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2248,Z7642,Z2248,Z2248⟩,Z3071⟩,⟨⟨Z611,Z4616,Z611,Z611⟩,⟨(R u65 Z1700 65),Z6449,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3455⟩,⟨⟨(R u32 Z777 32),(R (R Z4921 u86 86) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1919,Z6893,Z1919,Z1919⟩,(R u36 Z2672 36),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R Z4948 u90 90),Z791,Z791⟩,⟨Z1924,(R Z6898 u111 111),Z1924,Z1924⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u71 Z318 71),Z3878,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5336 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),(R Z7280 u111 111),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2897⟩,⟨⟨Z479,(R Z4294 u90 90),Z479,Z479⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5570,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u36 Z2253 36),Z7669,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z623,Z4643,Z623,Z623⟩,⟨Z1712,Z6515,Z1712,Z1712⟩,(R (R Z2478 u46 46) u64 64),Z3472⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z5197 u86 86) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,Z6976,Z1963,Z1963⟩,Z2749⟩,⟨⟨(R u7 Z336 7),Z4035,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1196 32),(R Z5383 u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2128 121),Z7371,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2929 u128 128)⟩,⟨⟨Z523,Z4354,Z523,Z523⟩,⟨(R (R Z1497 u94 94) u125 125),Z5766,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2281,Z7717,Z2281,Z2281⟩,Z3317⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1791,Z6762,Z1791,Z1791⟩,(R u121 (R u114 Z2535 114) 121),Z3533⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3821,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5220 u86 86),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u7 Z1992 7),Z7064,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z368 71),(R Z4199 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1313 u18 18),(R Z5412 u90 90),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2187 u122 122),Z7468,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨Z557,Z4536,Z557,Z557⟩,⟨(R u32 Z1559 32),Z5845,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7803,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3373⟩,⟨⟨(R Z701 u94 94),(R Z4784 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1828 36),Z6833,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2620,Z3610⟩⟩,⟨⟨⟨Z288,Z3841,Z288,Z288⟩,⟨Z1079,(R Z5296 u86 86),Z1079,Z1079⟩,⟨(R u36 Z2042 36),Z7156,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u65 Z430 65),(R Z4256 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z5481,Z1387,Z1387⟩,⟨(R Z2237 u111 111),Z7606,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z3034 57)⟩,⟨⟨Z587,Z4580,Z587,Z587⟩,⟨(R (R u32 Z1630 32) u64 64),Z6079,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2403,Z7835,Z2403,Z2403⟩,Z3427⟩,⟨⟨(R u71 Z739 71),Z4866,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z6873,Z1879,Z1879⟩,Z2657,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,Z4964,Z802,Z802⟩,⟨Z1936,Z6920,Z1936,Z1936⟩,(R u114 Z2703 114)⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z7296,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2903 u64 64)⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4299 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1461,Z5714,Z1461,Z1461⟩,⟨(R u36 Z2257 36),Z7674,(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z629,Z4659,Z629,Z629⟩,⟨(R u36 Z1727 36),Z6611,(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2493,Z3501⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u84 Z948 84),(R (R Z5201 u86 86) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1971,Z7010,Z1971,Z1971⟩,Z2761⟩,⟨⟨(R u7 Z340 7),(R Z4055 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z5388 u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2159 u46 46),Z7384,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z2936 57)⟩,⟨⟨Z535,Z4363,Z535,Z535⟩,⟨(R u62 Z1507 62),Z5784,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2291,Z7721,Z2291,Z2291⟩,Z3322⟩,⟨⟨(R Z675 u46 46),Z4715,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1815 u100 100),Z6786,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2547 121),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R Z5263 u86 86),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z7076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2806 126)⟩,⟨⟨Z387,(R Z4215 u86 86),Z387,Z387⟩,⟨(R u28 Z1346 28),Z5424,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2194,Z7474,Z2194,Z2194⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z562 28),Z4544,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u127 Z1594 127),Z5866,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2377 126),Z7810,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩,⟨⟨Z705,(R Z4790 u90 90),Z705,Z705⟩,⟨(R u36 Z1832 36),Z6857,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2634,Z3616⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3860,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1090,(R Z5310 u86 86),Z1090,Z1090⟩,⟨Z2054,Z7165,Z2054,Z2054⟩,Z2858⟩,⟨⟨Z441,(R Z4271 u90 90),Z441,Z441⟩,⟨(R Z1391 u92 92),Z5492,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2241 u111 111),Z7618,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z595 u92 92),Z4594,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1672 1),Z6269,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2414,Z3443⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨Z1899,Z6884,Z1899,Z1899⟩,Z2661,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u96 96),Z5027,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1949 u46 46),Z6934,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2722⟩,⟨⟨(R u71 Z327 71),(R Z3988 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5371 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z7326,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2910⟩,⟨⟨Z500,(R Z4304 u90 90),Z500,Z500⟩,⟨Z1471,Z5734,Z1471,Z1471⟩,⟨(R u36 Z2262 36),Z7683,(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u126 Z3207 126)⟩,⟨⟨Z637,Z4666,Z637,Z637⟩,⟨(R u114 Z1755 114),Z6681,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R Z2503 u111 111) u128 128),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z5206 u86 86) u90 90),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1975,Z7023,Z1975,Z1975⟩,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5395 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z7417,Z2164,Z2164⟩,(R u57 Z2940 57)⟩,⟨⟨Z545,Z4404,Z545,Z545⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5809,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2295,Z7782,Z2295,Z2295⟩,Z3335⟩,⟨⟨Z679,Z4723,Z679,Z679⟩,⟨(R u36 Z1820 36),Z6812,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u114 (R u82 Z2596 82) 114),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R Z5268 u86 86),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z7101,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2825⟩,⟨⟨(R u1 Z405 1),(R Z4236 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1351 28),Z5461,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2213,Z7478,Z2213,Z2213⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z573,Z4555,Z573,Z573⟩,⟨(R Z1600 u96 96),Z6007,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2386 126),Z7821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z4796 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1836 36),Z6863,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2645,Z3644⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u18 18),(R Z5319 u90 90),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2070,Z7221,Z2070,Z2070⟩,(R u127 Z2865 127)⟩,⟨⟨Z456,(R Z4276 u90 90),Z456,Z456⟩,⟨(R u28 Z1397 28),Z5504,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2245,Z7622,Z2245,Z2245⟩,(R u121 Z3058 121)⟩,⟨⟨Z599,Z4612,Z599,Z599⟩,⟨(R u65 Z1694 65),Z6327,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2427 u63 63),Z3449⟩,⟨⟨Z773,Z4898,Z773,Z773⟩,⟨Z1905,Z6889,Z1905,Z1905⟩,Z2665,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z5052,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1953,Z6941,Z1953,Z1953⟩,Z2741⟩,⟨⟨(R u71 Z332 71),Z4011,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z7340 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2923⟩,⟨⟨Z517,Z4327,Z517,Z517⟩,⟨Z1487,Z5748,Z1487,Z1487⟩,⟨Z2274,Z7707,Z2274,Z2274⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z647,Z4696,Z647,Z647⟩,⟨(R u36 Z1771 36),Z6742,(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2507,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),(R Z5214 u86 86),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1984 7),Z7053,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2774 62)⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5401 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z7455,Z2180,Z2180⟩,(R u57 Z2944 57)⟩,⟨⟨(R u28 Z552 28),Z4416,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1520 62),Z5821,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u46 46),Z7786,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3353⟩,⟨⟨Z691,(R (R Z4768 u86 86) u90 90),Z691,Z691⟩,⟨(R u36 Z1824 36),Z6823,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R u114 Z2607 114) u122 122),Z3595⟩⟩,⟨⟨⟨Z267,Z3835,Z267,Z267⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5282 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2032,Z7139,Z2032,Z2032⟩,(R Z2849 u63 63)⟩,⟨⟨(R u65 Z422 65),(R Z4247 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,Z5471,Z1381,Z1381⟩,⟨Z2225,Z7577,Z2225,Z2225⟩,(R u57 Z3021 57)⟩,⟨⟨Z579,Z4564,Z579,Z579⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6043,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u126 Z2393 126),(R Z7827 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3417⟩,⟨⟨(R u7 Z723 7),Z4811,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1843 36),Z6869,(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z2651,Z3651⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5324 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),Z7259,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2874⟩,⟨⟨Z462,(R Z4282 u90 90),Z462,Z462⟩,⟨(R u28 Z1404 28),Z5549,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2249,Z7654,Z2249,Z2249⟩,(R u28 Z3091 28)⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨(R u65 Z1701 65),Z6469,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2463,Z3456⟩,⟨⟨(R u32 Z778 32),(R Z4922 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1920,Z6894,Z1920,Z1920⟩,(R u36 Z2674 36),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,(R Z4949 u90 90),Z795,Z795⟩,⟨Z1925,Z6899,Z1925,Z1925⟩,Z2697⟩,⟨⟨(R u71 Z319 71),Z3879,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5338 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z7281,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z2899 u64 64)⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4296 u90 90),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2254,Z7671,Z2254,Z2254⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z624,Z4644,Z624,Z624⟩,⟨(R u36 Z1714 36),Z6577,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R Z2479 u64 64),Z3475⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z5198 u86 86) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,Z6986,Z1965,Z1965⟩,Z2755⟩,⟨⟨(R u7 Z337 7),Z4036,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1197 32),(R Z5385 u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2136,Z7377,Z2136,Z2136⟩,(R Z2930 u128 128)⟩,⟨⟨Z525,Z4356,Z525,Z525⟩,⟨(R (R Z1498 u94 94) u125 125),Z5772,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2284,Z7718,Z2284,Z2284⟩,Z3318⟩,⟨⟨Z654,Z4711,Z654,Z654⟩,⟨Z1805,Z6767,Z1805,Z1805⟩,(R u121 (R u114 Z2538 114) 121),Z3534⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3822,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u84 Z1015 84),(R Z5233 u86 86),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1993 7),Z7070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z369 71),(R Z4210 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R Z5413 u90 90),Z1341,Z1341⟩,⟨(R Z2188 u122 122),Z7469,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z558 28),Z4539,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1579 u63 63),Z5848,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7804,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3375⟩,⟨⟨(R Z702 u94 94),(R Z4785 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1829 36),Z6834,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2622,Z3611⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z3854,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1080,(R Z5305 u86 86),Z1080,Z1080⟩,⟨Z2044,Z7158,Z2044,Z2044⟩,Z2854⟩,⟨⟨(R u65 Z431 65),(R Z4258 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u92 92),Z5484,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2238 u111 111),Z7612,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z590,Z4582,Z590,Z590⟩,⟨Z1659,Z6081,Z1659,Z1659⟩,⟨Z2406,Z7838,Z2406,Z2406⟩,Z3428⟩,⟨⟨(R u71 Z742 71),Z4869,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z6874,Z1894,Z1894⟩,Z2658,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u96 96),Z4977,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1937,Z6923,Z1937,Z1937⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u71 Z324 71),Z3966,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5368 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z7298,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2904 u64 64)⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4300 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1464,Z5715,Z1464,Z1464⟩,⟨(R u36 Z2259 36),(R Z7675 u111 111),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z631,Z4663,Z631,Z631⟩,⟨Z1743,Z6633,Z1743,Z1743⟩,Z2495,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5203 u86 86) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1972,Z7012,Z1972,Z1972⟩,Z2764⟩,⟨⟨(R u7 Z341 7),(R Z4056 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5390 u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2160,(R Z7385 u111 111),Z2160,Z2160⟩,(R u57 Z2937 57)⟩,⟨⟨Z540,Z4364,Z540,Z540⟩,⟨(R u62 Z1509 62),Z5786,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2292 u100 100),Z7722,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3323⟩,⟨⟨(R Z676 u46 46),Z4716,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1816 u100 100),Z6787,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2550 121),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R Z5264 u86 86),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z7077,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R u1 Z389 1),(R Z4223 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),Z5429,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2196,Z7475,Z2196,Z2196⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z563 28),Z4546,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u127 Z1595 127),Z5869,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2380 126),Z7813,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R Z4792 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1833 36),Z6858,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2635,Z3619⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3861,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u18 18),(R Z5316 u90 90),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2058,Z7182,Z2058,Z2058⟩,(R u127 Z2859 127)⟩,⟨⟨Z450,(R Z4272 u90 90),Z450,Z450⟩,⟨(R Z1392 u92 92),Z5499,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,Z7619,Z2242,Z2242⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z596 u92 92),Z4596,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1680,Z6271,Z1680,Z1680⟩,Z2423,Z3445⟩,⟨⟨(R u32 Z768 32),Z4885,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1900,Z6885,Z1900,Z1900⟩,Z2662,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),Z5034,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1950 u46 46),Z6935,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2729⟩,⟨⟨(R u71 Z329 71),Z3996,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5373 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z7332,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2914⟩,⟨⟨Z503,(R Z4306 u90 90),Z503,Z503⟩,⟨Z1472,Z5736,Z1472,Z1472⟩,⟨Z2269,Z7699,Z2269,Z2269⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z641,Z4667,Z641,Z641⟩,⟨(R (R Z1760 u66 66) u100 100),Z6683,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R (R Z2504 u111 111) u128 128),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5208 u86 86),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1976,(R Z7024 u111 111),Z1976,Z1976⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z361 71),Z4104,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5398 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z7421,Z2166,Z2166⟩,(R u57 Z2941 57)⟩,⟨⟨Z546,Z4407,Z546,Z546⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5812,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2310,Z7783,Z2310,Z2310⟩,Z3337⟩,⟨⟨Z683,Z4724,Z683,Z683⟩,⟨(R u36 Z1821 36),Z6818,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u114 Z2598 114),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5270 u86 86),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z7112,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2826⟩,⟨⟨(R u65 Z415 65),(R Z4240 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨Z2217,(R Z7480 u111 111),Z2217,Z2217⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z574,Z4556,Z574,Z574⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6009,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u126 Z2388 126),Z7822,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3412⟩,⟨⟨(R u7 Z719 7),(R Z4797 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1837 36),Z6864,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2646,Z3645⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5320 u90 90),Z1129,Z1129⟩,⟨Z2071,Z7232,Z2071,Z2071⟩,(R u127 Z2866 127)⟩,⟨⟨Z459,(R Z4278 u90 90),Z459,Z459⟩,⟨(R u28 Z1398 28),Z5506,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2246,Z7636,Z2246,Z2246⟩,(R u121 Z3059 121)⟩,⟨⟨Z602,Z4614,Z602,Z602⟩,⟨(R u65 Z1695 65),Z6425,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2454,Z3451⟩,⟨⟨(R u32 Z774 32),Z4899,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1909,Z6890,Z1909,Z1909⟩,Z2666,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3754,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u1 Z827 1),Z5054,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,Z6942,Z1954,Z1954⟩,Z2743⟩,⟨⟨(R u71 Z333 71),Z4014,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5378 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z7347,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2925 u128 128)⟩,⟨⟨Z518,Z4343,Z518,Z518⟩,⟨Z1490,Z5750,Z1490,Z1490⟩,⟨Z2275,Z7712,Z2275,Z2275⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z649,Z4699,Z649,Z649⟩,⟨(R u36 Z1773 36),Z6752,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2518 57),Z3527⟩⟩,⟨⟨⟨Z141,Z3808,Z141,Z141⟩,⟨(R u84 Z1006 84),(R Z5215 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1986 7),Z7056,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5408 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2183 u122 122),Z7461,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z554 28),Z4523,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,⟨Z2330,Z7798,Z2330,Z2330⟩,Z3355⟩,⟨⟨Z693,(R Z4773 u86 86),Z693,Z693⟩,⟨(R u36 Z1825 36),(R Z6826 u111 111),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2613,Z3596⟩⟩,⟨⟨⟨Z268,Z3837,Z268,Z268⟩,⟨(R Z1073 u86 86),(R Z5283 u86 86),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u36 Z2035 36),Z7146,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u65 Z424 65),(R Z4248 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨Z2230,Z7582,Z2230,Z2230⟩,(R u57 Z3022 57)⟩,⟨⟨Z581,Z4571,Z581,Z581⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6057,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u126 Z2394 126),Z7828,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3422⟩,⟨⟨(R u7 Z725 7),Z4824,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1844 36),Z6870,(R u36 Z1844 36),(R u36 Z1844 36)⟩,Z2652,Z3653⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5325 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z7276,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2878⟩,⟨⟨Z467,(R Z4284 u90 90),Z467,Z467⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5557,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u36 Z2250 36),Z7661,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R Z3092 u64 64)⟩,⟨⟨Z618,Z4631,Z618,Z618⟩,⟨(R u65 Z1703 65),Z6471,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2472,Z3458⟩,⟨⟨Z780,(R Z4935 u86 86),Z780,Z780⟩,⟨Z1921,Z6895,Z1921,Z1921⟩,(R u36 Z2683 36),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,(R Z4950 u90 90),Z797,Z797⟩,⟨Z1928,Z6900,Z1928,Z1928⟩,(R u84 Z2699 84)⟩,⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5364 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7282,Z2083,Z2083⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z488 u66 66),(R Z4297 u90 90),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1450,Z5582,Z1450,Z1450⟩,⟨Z2255,Z7672,Z2255,Z2255⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z625,Z4655,Z625,Z625⟩,⟨Z1717,Z6579,Z1717,Z1717⟩,(R (R Z2480 u46 46) u64 64),Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z5199 u86 86) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1966,Z6991,Z1966,Z1966⟩,Z2757⟩,⟨⟨(R u7 Z338 7),Z4042,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R Z5386 u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z7381,Z2151,Z2151⟩,(R u57 Z2933 57)⟩,⟨⟨Z526,Z4361,Z526,Z526⟩,⟨(R Z1499 u125 125),Z5781,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2287,Z7719,Z2287,Z2287⟩,Z3319⟩,⟨⟨Z657,Z4712,Z657,Z657⟩,⟨(R Z1813 u100 100),Z6773,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 (R u114 Z2541 114) 121),Z3546⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5258 u86 86),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1995 7),Z7071,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z370 71),(R Z4211 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1343 28),(R Z5415 u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2189,Z7470,Z2189,Z2189⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z560 28),Z4540,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1591,Z5850,Z1591,Z1591⟩,⟨(R Z2346 u125 125),Z7806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨(R Z703 u94 94),(R Z4788 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1830 36),Z6850,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2623,Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z3858,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1084,(R Z5307 u86 86),Z1084,Z1084⟩,⟨(R u36 Z2047 36),Z7159,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2855⟩,⟨⟨Z436,(R Z4260 u90 90),Z436,Z436⟩,⟨(R Z1389 u92 92),Z5486,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2239,Z7614,Z2239,Z2239⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z593 u92 92),Z4584,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1663 1),Z6083,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z7842,Z2408,Z2408⟩,Z3430⟩,⟨⟨(R u71 Z745 71),Z4871,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z6876,Z1895,Z1895⟩,Z2659,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,Z5010,Z806,Z806⟩,⟨(R Z1945 u46 46),Z6926,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u71 Z325 71),(R Z3983 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5369 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z7301,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2907⟩,⟨⟨Z493,(R Z4302 u90 90),Z493,Z493⟩,⟨Z1469,Z5723,Z1469,Z1469⟩,⟨(R u36 Z2260 36),Z7676,(R u36 Z2260 36),(R u36 Z2260 36)⟩,(R u62 Z3192 62)⟩,⟨⟨Z632,Z4664,Z632,Z632⟩,⟨(R u114 Z1744 114),Z6639,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2498,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5204 u86 86) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1973,Z7016,Z1973,Z1973⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z342 7),(R Z4058 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5393 u90 90),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z7386,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z2938 57)⟩,⟨⟨Z541,Z4392,Z541,Z541⟩,⟨(R u62 Z1510 62),Z5794,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2293 u100 100),Z7770,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3325⟩,⟨⟨(R Z677 u46 46),Z4721,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1817,Z6788,Z1817,Z1817⟩,(R u114 Z2587 114),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1030,(R Z5265 u86 86),Z1030,Z1030⟩,⟨(R u71 Z2010 71),Z7078,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u1 Z392 1),(R Z4227 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),Z5457,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2207,(R Z7476 u111 111),Z2207,Z2207⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z565 28),Z4547,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u127 Z1597 127),Z5999,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2382 126),Z7818,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R Z4794 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1834 36),Z6859,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2637,Z3620⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1100,(R Z5317 u90 90),Z1100,Z1100⟩,⟨Z2059,Z7196,Z2059,Z2059⟩,(R u127 Z2860 127)⟩,⟨⟨Z452,(R Z4274 u90 90),Z452,Z452⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨Z2243,(R Z7620 u111 111),Z2243,Z2243⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z597 u92 92),Z4603,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1689 65),Z6305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2425 u63 63),Z3446⟩,⟨⟨(R u32 Z770 32),Z4887,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1902,Z6886,Z1902,Z1902⟩,Z2663,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u96 96),Z5040,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1951,Z6937,Z1951,Z1951⟩,Z2735⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5374 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7337,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2916⟩,⟨⟨Z514,(R Z4307 u90 90),Z514,Z514⟩,⟨Z1484,Z5745,Z1484,Z1484⟩,⟨Z2271,Z7705,Z2271,Z2271⟩,(R u127 Z3255 127)⟩,⟨⟨Z644,Z4668,Z644,Z644⟩,⟨Z1765,Z6713,Z1765,Z1765⟩,(R (R Z2505 u111 111) u128 128),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z5211 u86 86),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1977,Z7025,Z1977,Z1977⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z362 71),Z4107,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z5399 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2175,Z7428,Z2175,Z2175⟩,(R u57 Z2942 57)⟩,⟨⟨(R u28 Z549 28),Z4408,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1518 62),Z5814,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2316 u46 46),(R Z7784 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3351⟩,⟨⟨Z687,(R Z4735 u90 90),Z687,Z687⟩,⟨(R u36 Z1822 36),Z6820,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u114 (R u82 Z2599 82) 114),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3831,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R Z5274 u86 86),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z7122,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2831⟩,⟨⟨(R u65 Z418 65),(R Z4243 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z5466,Z1378,Z1378⟩,⟨Z2219,Z7571,Z2219,Z2219⟩,Z3018⟩,⟨⟨Z576,Z4559,Z576,Z576⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6029,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u126 Z2390 126),Z7823,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3413⟩,⟨⟨(R u7 Z720 7),Z4806,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1838 36),Z6865,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2647,Z3647⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5322 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z7242,Z2072,Z2072⟩,(R u127 Z2868 127)⟩,⟨⟨Z460,(R Z4279 u90 90),Z460,Z460⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5540,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u36 Z2247 36),Z7637,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u121 Z3060 121)⟩,⟨⟨Z609,Z4615,Z609,Z609⟩,⟨(R u65 Z1698 65),Z6427,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3454⟩,⟨⟨Z776,Z4901,Z776,Z776⟩,⟨Z1914,Z6892,Z1914,Z1914⟩,Z2671,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z830 1),(R (R Z5193 u86 86) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1961,Z6965,Z1961,Z1961⟩,Z2744⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,⟨Z1182,(R Z5379 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z7352,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2926 u128 128)⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z5754,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2278,Z7713,Z2278,Z2278⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z651,Z4702,Z651,Z651⟩,⟨Z1777,Z6758,Z1777,Z1777⟩,(R u57 Z2521 57),Z3528⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3809,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z5218 u86 86),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u7 Z1987 7),Z7059,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1291 28),(R Z5409 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2185 u122 122),Z7462,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨Z555,Z4527,Z555,Z555⟩,⟨(R u32 Z1554 32),Z5833,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2339,Z7799,Z2339,Z2339⟩,Z3357⟩,⟨⟨Z696,(R Z4780 u86 86),Z696,Z696⟩,⟨(R u36 Z1826 36),Z6831,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2617,Z3608⟩⟩,⟨⟨⟨Z269,Z3839,Z269,Z269⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5290 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2038,Z7152,Z2038,Z2038⟩,(R Z2851 u63 63)⟩,⟨⟨(R u65 Z427 65),(R Z4254 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1385,Z5477,Z1385,Z1385⟩,⟨Z2235,Z7587,Z2235,Z2235⟩,(R u57 Z3032 57)⟩,⟨⟨Z583,Z4572,Z583,Z583⟩,⟨(R u32 Z1620 32),Z6059,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2396,(R Z7830 u111 111),Z2396,Z2396⟩,Z3424⟩,⟨⟨(R u71 Z733 71),Z4857,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,(R Z6871 u111 111),Z1871,Z1871⟩,Z2655,Z3654⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5333 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),Z7278,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2885⟩,⟨⟨Z470,(R Z4286 u90 90),Z470,Z470⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5562,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u36 Z2251 36),Z7667,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z620,Z4635,Z620,Z620⟩,⟨(R u65 Z1704 65),Z6473,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2475 u46 46) u64 64),Z3469⟩,⟨⟨Z785,(R Z4937 u90 90),Z785,Z785⟩,⟨Z1922,Z6896,Z1922,Z1922⟩,(R u114 Z2693 114),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30156 ok30156)
