import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25481 : Store4 := (node (node (node (node (node (node (lf 872488965) (lf 8855491092258906521644) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 8560181056392919564330) (lf 16040583343) (lf 16040583343)) (lf 745557) (lf 3424615)) (node (node (lf 116560313385109) (lf 1080962874669400116) (lf 116560313385109) (lf 116560313385109)) (lf 12752216234) (lf 127558718357668) (lf 8043555118842196099096)) (node (node (lf 10671579287) (lf 1035940072535146572) (lf 10671579287) (lf 10671579287)) (lf 119860593524939) (lf 7584211023) (lf 8043591149838238384156)) (node (node (lf 3288670247) (lf 7305793433487435923464) (lf 3288670247) (lf 3288670247)) (lf 1761367) (lf 3195149) (lf 8264961092519480180776))) (node (node (node (lf 614411) (lf 8412553066105004310580) (lf 614411) (lf 614411)) (node (lf 1080961229026328744) (lf 8191246185913173721150) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6376054815) (lf 3424627)) (node (node (lf 5972893717) (lf 954863184614424630) (lf 5972893717) (lf 5972893717)) (lf 401441) (lf 9076843046387410583718) (lf 819738703118647320)) (node (node (lf 123705863954585) (lf 1008922872817385556) (lf 123705863954585) (lf 123705863954585)) (lf 1695823) (lf 62129856716849) (lf 8855256896282189807644)) (node (node (lf 1044931881915957412) (lf 8560181039900245147660) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 122609976533143) (lf 3227943) (lf 954855488033030184))) (node (node (node (lf 1433759) (lf 8412670159695316156468) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 8781695123058330501190) (lf 12148048020) (lf 12148048020)) (lf 6510288977) (lf 3473791)) (node (node (lf 972861642219094152) (lf 1035927977907241014) (lf 972861642219094152) (lf 972861642219094152)) (lf 15436792007) (lf 66527500738601) (lf 8412697165899917639704)) (node (node (lf 1351717) (lf 8412724223781565628506) (lf 1351717) (lf 1351717)) (lf 7583965261) (lf 811091) (lf 8486484144393913319452)) (node (node (lf 129205167055019) (lf 7969741125347505913888) (lf 129205167055019) (lf 129205167055019)) (lf 66526426882073) (lf 3473723) (lf 8264952087519248678956))) (node (node (node (lf 11879587985) (lf 8855419039062914973748) (lf 11879587985) (lf 11879587985)) (lf 434217) (lf 15772475619) (lf 7895909108658213191704)) (node (node (lf 10477894764999764770828) (lf 8855392030659290234956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 5973254153) (lf 61030076604459) (lf 7822176177757792567324)) (node (node (lf 125906229469349) (lf 1080990362460094566) (lf 125906229469349) (lf 125906229469349)) (lf 14698586323) (lf 7986667575) (lf 6715425583125804515368)) (node (node (lf 96768634470540) (lf 8781541981979301953572) (lf 96768634470540) (lf 96768634470540)) (lf 119311374647448) (lf 3424599) (lf 7822338316140471222316)))) (node (node (node (node (lf 73735) (lf 7527091336166825705524) (lf 73735) (lf 73735)) (node (lf 62125695672361) (lf 8191210149419573297200) (lf 62125695672361) (lf 62125695672361)) (lf 794701) (lf 3441003)) (node (node (lf 84022336846697872777953286) (lf 7822338321638029361206) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4228341815) (lf 108203214782563847118798886) (lf 7527082313574408159256)) (node (node (lf 14966579351) (lf 8265105231896812109908) (lf 14966579351) (lf 14966579351)) (lf 1679437) (lf 132507192090831) (lf 8633886960198017777692)) (node (node (lf 26940786647049) (lf 7674737322161552801800) (lf 26940786647049) (lf 26940786647049)) (lf 103367511432038939215151126) (lf 3211535) (lf 819747499211669544))) (node (node (node (lf 81000834017446539126980612) (lf 7822338320538517733428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 7674737355146901635140) (lf 3691421747) (lf 3691421747)) (lf 123710025162959) (lf 3408249)) (node (node (lf 88520954929301) (lf 963870383869182006) (lf 88520954929301) (lf 88520954929301)) (lf 5704884293) (lf 62129454243941) (lf 7896161310237346398232)) (node (node (lf 123705863905425) (lf 8855473099850629562452) (lf 123705863905425) (lf 123705863905425)) (lf 14966989007) (lf 1657386792259289136) (lf 7896125283639350624284)) (node (node (lf 1400875) (lf 8191093040436098662420) (lf 1400875) (lf 1400875)) (lf 8191327264458147414166) (lf 3375405) (lf 1008898683561574440))) (node (node (node (lf 1140957193) (lf 954862085102796852) (lf 1140957193) (lf 1140957193)) (node (lf 104465886920854) (lf 8560289163674697580624) (lf 104465886920854) (lf 104465886920854)) (lf 123710025113761) (lf 85769960259595)) (node (node (lf 50031738724379) (lf 954865383637680186) (lf 50031738724379) (lf 50031738724379)) (lf 5973270597) (lf 7584161833) (lf 8634085116382599184408)) (node (node (lf 55528894341157) (lf 1053962167626055770) (lf 55528894341157) (lf 55528894341157)) (lf 132505178595533) (lf 2023651) (lf 8412724189696705167388)) (node (node (lf 26941055131685) (lf 8191147090228696973344) (lf 26941055131685) (lf 26941055131685)) (lf 8120901717) (lf 3473729) (lf 810742498980167724))) (node (node (node (lf 1220629) (lf 8634085131775761973300) (lf 1220629) (lf 1220629)) (lf 8120606745) (lf 55531981545509) (lf 6715371531134182948888)) (node (node (lf 88521223348365) (lf 8265123241897275113548) (lf 88521223348365) (lf 88521223348365)) (lf 7047094281) (lf 1630361895557480490) (lf 8633832917002489233436)) (node (node (lf 10846928735012546469894) (lf 7969660047360073564168) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 5704933397) (lf 135805122822326) (lf 7896017203845363302440)) (node (node (lf 3288719399) (lf 8781623046772594769956) (lf 3288719399) (lf 3288719399)) (lf 6376087627) (lf 3178845) (lf 8043735273822407524396)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8264961099116549947444) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318524526761) (lf 7969876242132420296752) (lf 97318524526761) (lf 97318524526761)) (lf 630813) (lf 3285391)) (node (node (lf 100066162573463) (lf 8412634131997808754742) (lf 100066162573463) (lf 100066162573463)) (lf 105015911309487) (lf 135805726957799) (lf 8264952076524132401176)) (node (node (lf 6509830175) (lf 963886876543598676) (lf 6509830175) (lf 6509830175)) (lf 114912724082829) (lf 131407411994831) (lf 7527091322972686172188)) (node (node (lf 7046766601) (lf 7969930263337716285448) (lf 7046766601) (lf 7046766601)) (lf 119311441748167) (lf 3277079) (lf 7822338313941447966760))) (node (node (node (lf 112711552966797) (lf 8412634130898297126964) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 8560262135479863541828) (lf 1482805) (lf 1482805)) (lf 1008928926708973774) (lf 3539321)) (node (node (lf 119307817394327) (lf 981884782378696758) (lf 119307817394327) (lf 119307817394327)) (lf 14228750533) (lf 7584161895) (lf 8855392002071987912728)) (node (node (lf 1008894837821472912) (lf 1080980466855444564) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16040714443) (lf 16175194289) (lf 8633995046589074866204)) (node (node (lf 11745468587) (lf 8781695095570539806740) (lf 11745468587) (lf 11745468587)) (lf 9076798001593970114710) (lf 3375413) (lf 8855473075661373751336))) (node (node (node (lf 5436088337) (lf 8486466143189543338036) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 8781695136252470034526) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1013431976446263456) (lf 1053941275965161479)) (node (node (lf 120409073885339) (lf 1026922977675739194) (lf 120409073885339) (lf 120409073885339)) (lf 7047094343) (lf 132506789404841) (lf 1026904285978066968)) (node (node (lf 11611218085) (lf 1035951067651424352) (lf 11611218085) (lf 11611218085)) (lf 1080987069898670284) (lf 2023543) (lf 8634112140179386712092)) (node (node (lf 1351106279510458404) (lf 8781541979780278698016) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6510288921) (lf 3457353) (lf 819749698234925100))) (node (node (node (lf 46732801187861) (lf 8634103146174271488052) (lf 46732801187861) (lf 46732801187861)) (lf 11511308763640348606488) (lf 1603338648727093284) (lf 8264898033328603856920)) (node (node (lf 87971467526284) (lf 981896877006602316) (lf 87971467526284) (lf 87971467526284)) (lf 12101532535097922191368) (lf 130857656139946) (lf 7822194192156302082076)) (node (node (lf 15503532199) (lf 6494001586253917896712) (lf 15503532199) (lf 15503532199)) (lf 119311307530437) (lf 210014640521278) (lf 8486313014205142695976)) (node (node (lf 4228243495) (lf 7969876236634862157862) (lf 4228243495) (lf 4228243495)) (lf 122610245066907) (lf 3375461) (lf 8043744281021662281772)))) (node (node (node (node (lf 11275468937) (lf 8855256909476329340980) (lf 11275468937) (lf 11275468937)) (node (lf 132503030833321) (lf 8781541988576371720240) (lf 132503030833321) (lf 132503030833321)) (lf 6510338139) (lf 3457393)) (node (node (lf 1677910037) (lf 8412670160794827784246) (lf 1677910037) (lf 1677910037)) (lf 105015844126878) (lf 131407143526599) (lf 8855247886883911794712)) (node (node (lf 6509830161) (lf 8634058127770183745620) (lf 6509830161) (lf 6509830161)) (lf 936861435992506508) (lf 1080995317913600174) (lf 8264961085922410414108)) (node (node (lf 97318121808009) (lf 8781623031379431981064) (lf 97318121808009) (lf 97318121808009)) (lf 135804250415255) (lf 3195173) (lf 8043735271623384268840))) (node (node (node (lf 81605370723245044590002182) (lf 918833288083767348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 8560262136579375169606) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1004422578034032798) (lf 3359103)) (node (node (lf 119307817394313) (lf 8486529194683838267446) (lf 119307817394313) (lf 119307817394313)) (lf 1630279) (lf 66528037642341) (lf 8486466127796380549144)) (node (node (lf 1859749) (lf 1026938370838528086) (lf 1859749) (lf 1859749)) (lf 8781650092566125297862) (lf 16174948529) (lf 8412670146501176623132)) (node (node (lf 15772000427) (lf 7969876230037792391194) (lf 15772000427) (lf 15772000427)) (lf 6510288983) (lf 3309881) (lf 7527082324569524437036))) (node (node (node (lf 14026940557) (lf 8265123228703135580212) (lf 14026940557) (lf 14026940557)) (lf 450601) (lf 7181492323) (lf 116556286296071)) (node (node (lf 119859250954395) (lf 8043735291414593568844) (lf 119859250954395) (lf 119859250954395)) (lf 7047012361) (lf 128108541542568) (lf 6346436651858344083484)) (node (node (lf 15369347237) (lf 1035953266674679908) (lf 15369347237) (lf 15369347237)) (lf 1728595) (lf 974951) (lf 6641602578033813061672)) (node (node (lf 95119232770189) (lf 7969759141945038684196) (lf 95119232770189) (lf 95119232770189)) (lf 119311441764505) (lf 3391829) (lf 8264979109117012951084))) (node (node (node (lf 117110136316053) (lf 8855473082258443518004) (lf 117110136316053) (lf 117110136316053)) (lf 1414164371814629402) (lf 127558718603460) (lf 6641602569237720039448)) (node (node (lf 10805829787) (lf 8634103159368411021388) (lf 10805829787) (lf 10805829787)) (lf 120410416455883) (lf 1957999) (lf 6715425576528734748700)) (node (node (lf 12282355879) (lf 7674638242969750470664) (lf 12282355879) (lf 12282355879)) (lf 118761551708356) (lf 3482023) (lf 7527091329569755938856)) (node (node (lf 16040468655) (lf 8560262118987189125158) (lf 16040468655) (lf 16040468655)) (lf 122060489244826) (lf 3506533) (lf 8486511174787770613804))))) (node (node (node (node (node (lf 2483101701) (lf 1053936878858616876) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 8560262121186212380714) (lf 1450033) (lf 1450033)) (lf 745549) (lf 3457383)) (node (node (lf 116560313417877) (lf 7822257256844736544822) (lf 116560313417877) (lf 116560313417877)) (lf 12752216218) (lf 1892455) (lf 774702706844860440)) (node (node (lf 12819095707) (lf 1053954471044661324) (lf 12819095707) (lf 12819095707)) (lf 128656686547147) (lf 7584210991) (lf 8264952078723155656732)) (node (node (lf 2751782921) (lf 7674728314962298044424) (lf 2751782921) (lf 2751782921)) (lf 52232775721043) (lf 3244301) (lf 8412535045109425029160))) (node (node (node (lf 1155085) (lf 8486340042399976734772) (lf 1155085) (lf 1155085)) (node (lf 1080961229026328720) (lf 8781541996272953114686) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123710025195735) (lf 3473779)) (node (node (lf 2214797321) (lf 8043744286519220420662) (lf 2214797321) (lf 2214797321)) (lf 175926021586976) (lf 9076870068535266164902) (lf 837753101628162072)) (node (node (lf 88521223381137) (lf 8486529211176512684116) (lf 88521223381137) (lf 88521223381137)) (lf 6376005711) (lf 1657386792662138960) (lf 819740902141902876)) (node (node (lf 1044928033423917192) (lf 8781695091172493295628) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135804653068439) (lf 3260711) (lf 963862687287787560))) (node (node (node (lf 1695903) (lf 8486457135990288580660) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 8781695125257353756746) (lf 1499191) (lf 1499191)) (lf 123710025179345) (lf 3506559)) (node (node (lf 972865490711134344) (lf 1053942376416755766) (lf 972865490711134344) (lf 972865490711134344)) (lf 126458200178887) (lf 7047258153) (lf 8634058094784834912280)) (node (node (lf 29140078370853) (lf 1008926171352268890) (lf 29140078370853) (lf 29140078370853)) (lf 7584096337) (lf 811059) (lf 8634058096983858167836)) (node (node (lf 15772115115) (lf 7231916398394055458848) (lf 15772115115) (lf 15772115115)) (lf 6510288981) (lf 3522875) (lf 8412526040109193527340))) (node (node (node (lf 14027202705) (lf 981883682867068980) (lf 14027202705) (lf 14027202705)) (lf 434201) (lf 1892579) (lf 8043483061248158040088)) (node (node (lf 88521223397525) (lf 954875279242330188) (lf 88521223397525) (lf 88521223397525)) (lf 7046995977) (lf 1630363545429098570) (lf 8043537106642709839900)) (node (node (lf 125906229502117) (lf 1080992561483350122) (lf 125906229502117) (lf 125906229502117)) (lf 14698602707) (lf 16577781975) (lf 6862999535715749363752)) (node (node (lf 95119165653132) (lf 7969903257133114802212) (lf 95119165653132) (lf 95119165653132)) (lf 123159866687640) (lf 3490135) (lf 8265060173910305767468)))) (node (node (node (node (lf 188423) (lf 7822239241346715402292) (lf 188423) (lf 188423)) (node (lf 7583703085) (lf 8781505959779352690736) (lf 7583703085) (lf 7583703085)) (lf 794653) (lf 3457387)) (node (node (lf 100615985504407) (lf 7896125297933001785398) (lf 100615985504407) (lf 100615985504407)) (lf 516155) (lf 108203214755541699262988326) (lf 7822230218754297856024)) (node (node (lf 14966841503) (lf 8412679184486756958292) (lf 14966841503) (lf 14966841503)) (lf 5167947789) (lf 132507192090799) (lf 8855247889082935050268)) (node (node (lf 2751766537) (lf 7969885227341442498568) (lf 2751766537) (lf 2751766537)) (lf 103367511405016791359471638) (lf 3244303) (lf 7822257249148155150376))) (node (node (node (lf 95118293082253) (lf 7896125296833490157620) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959857203) (lf 7969885260326791331908) (lf 3959857203) (lf 3959857203)) (lf 123710025162911) (lf 3424633)) (node (node (lf 84122774184073) (lf 8265123229802647207990) (lf 84122774184073) (lf 84122774184073)) (lf 6778626117) (lf 66527500755045) (lf 8043735262827291246616)) (node (node (lf 725166411895472272) (lf 1035944470581657684) (lf 725166411895472272) (lf 725166411895472272)) (lf 16040730831) (lf 16175194345) (lf 8265060165114212745244)) (node (node (lf 32438747504683) (lf 7969930269934786052116) (lf 32438747504683) (lf 32438747504683)) (lf 9076798002144061571222) (lf 3391789) (lf 8486529186987256873000))) (node (node (node (lf 2214731789) (lf 8043744285419708792884) (lf 2214731789) (lf 2214731789)) (node (lf 135252682399910) (lf 8781695128555888640080) (lf 135252682399910) (lf 135252682399910)) (lf 15101272273) (lf 819747494782369803)) (node (node (lf 50031738740763) (lf 963872582892437562) (lf 50031738740763) (lf 50031738740763)) (lf 7047012421) (lf 8121032745) (lf 1008889887468552216)) (node (node (lf 55528357404677) (lf 1080983765390327898) (lf 55528357404677) (lf 55528357404677)) (lf 132506252353741) (lf 2023635) (lf 1008892086491807772)) (node (node (lf 26941055131661) (lf 8781442900588476366880) (lf 26941055131661) (lf 26941055131661)) (lf 5973385241) (lf 3522881) (lf 6863008545114027376684))) (node (node (node (lf 29139004497941) (lf 8855446060660679245876) (lf 29139004497941) (lf 29139004497941)) (lf 335897) (lf 1603338648727339076) (lf 7822176175558769311768)) (node (node (lf 87971467575444) (lf 8486484170782192386124) (lf 87971467575444) (lf 87971467575444)) (lf 7047159817) (lf 131407411765419) (lf 756690507358601244)) (node (node (lf 88859811120685952419553286) (lf 7969669054559328321544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5973385285) (lf 1693419988264484952) (lf 8043591156435308150824)) (node (node (lf 3154468903) (lf 8560289139485441769508) (lf 3154468903) (lf 3154468903)) (lf 6376087579) (lf 3195229) (lf 8265096202707324796972)))) (node (node (node (node (lf 92919001391241) (lf 8412535051706494795828) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030849709) (lf 7674737344151785357360) (lf 132503030849709) (lf 132503030849709)) (lf 12839366270349736509468) (lf 3375473)) (node (node (lf 117658348617879) (lf 918834387595395126) (lf 117658348617879) (lf 117658348617879)) (lf 105015911309471) (lf 131407277777095) (lf 8412526029114077249560)) (node (node (lf 2214830105) (lf 8265123246295321624660) (lf 2214830105) (lf 2214830105)) (lf 112713566560397) (lf 131407411994799) (lf 7822239228152575868956)) (node (node (lf 128104447402149) (lf 8560226073697495678984) (lf 128104447402149) (lf 128104447402149)) (lf 119311441748119) (lf 3391773) (lf 8265060171711282511912))) (node (node (node (lf 94568470151309) (lf 8486421107193269551156) (lf 94568470151309) (lf 94568470151309)) (node (lf 3557187621) (lf 7969930297422576746566) (lf 3557187621) (lf 3557187621)) (lf 1008928926708973726) (lf 3187075)) (node (node (lf 119307280507017) (lf 8412724203990356328502) (lf 119307280507017) (lf 119307280507017)) (lf 15302492357) (lf 62129454243881) (lf 954846691940007960)) (node (node (lf 1008894837687255184) (lf 981902374564741206) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14966972615) (lf 16175145169) (lf 8855355975473992138780)) (node (node (lf 102816082665643) (lf 8781442895090918227990) (lf 102816082665643) (lf 102816082665643)) (lf 1777753) (lf 3391797) (lf 1035920281325846568))) (node (node (node (lf 9731940489) (lf 8634040095779488186420) (lf 9731940489) (lf 9731940489)) (lf 450613) (lf 1859683) (lf 1053941275965161483)) (node (node (lf 120409073901723) (lf 1035930176930496570) (lf 120409073901723) (lf 120409073901723)) (lf 5436399625) (lf 132506789388457) (lf 1035911485232824344)) (node (node (lf 12148088997) (lf 1053965466160939104) (lf 12148088997) (lf 12148088997)) (lf 1080978823360118928) (lf 991351) (lf 1035913684256079900)) (node (node (lf 1351106279510458380) (lf 8560262115688654241824) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66526963769369) (lf 3162443) (lf 7527109346167288709164))) (node (node (node (lf 83418980840616371656237060) (lf 8855464075059188760628) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1531963) (lf 128108474425541) (lf 8412471985918548705304)) (node (node (lf 1302559) (lf 8412724216084984234060) (lf 1302559) (lf 1302559)) (lf 1663051) (lf 130857655943338) (lf 8412490002516081475612)) (node (node (lf 100617059377319) (lf 8560036922513145774088) (lf 100617059377319) (lf 100617059377319)) (lf 119311307530389) (lf 210014103650366) (lf 8633886966795087544360)) (node (node (lf 11879702699) (lf 8560181054193896308774) (lf 11879702699) (lf 11879702699)) (lf 122610245001371) (lf 3391845) (lf 963864886311043116)))) (node (node (node (node (lf 11275534473) (lf 819754096281436212) (lf 11275534473) (lf 11275534473)) (node (lf 132503030833297) (lf 8781587024572645507120) (lf 132503030833297) (lf 132503030833297)) (lf 6510338135) (lf 3482023)) (node (node (lf 1677910025) (lf 8486457137089800208438) (lf 1677910025) (lf 1677910025)) (lf 105015575691422) (lf 9076870068535266394310) (lf 810731503863889944)) (node (node (lf 87046200935750735069642768) (lf 8855419056655101018196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114362968260748) (lf 1080995317645164718) (lf 8412535038512355262492)) (node (node (lf 128104447385737) (lf 8781695088973470040072) (lf 128104447385737) (lf 128104447385737)) (lf 122609976631495) (lf 3309861) (lf 8265096200508301541416))) (node (node (node (lf 1302673) (lf 7896161325630509187124) (lf 1302673) (lf 1302673)) (node (lf 1482916) (lf 8781623065464292442182) (lf 1482916) (lf 1482916)) (lf 1843297) (lf 3383707)) (node (node (lf 720660063086346376) (lf 8855464076158700388406) (lf 720660063086346376) (lf 720660063086346376)) (lf 6912925767) (lf 7584161893) (lf 8634040080386325397528)) (node (node (lf 1400999) (lf 1035945570093285462) (lf 1400999) (lf 1400999)) (lf 1712209) (lf 1085498367650955440) (lf 8634031075386093895708)) (node (node (lf 129205167038635) (lf 8781695098869074690074) (lf 129205167038635) (lf 129205167038635)) (lf 66526963769431) (lf 3359035) (lf 7822230229749414133804))) (node (node (node (lf 10805715081) (lf 8412697181293080428596) (lf 10805715081) (lf 10805715081)) (lf 450585) (lf 15504023779) (lf 6198808653873847435288)) (node (node (lf 119859250970779) (lf 8265096220299510841420) (lf 119859250970779) (lf 119859250970779)) (lf 5973352517) (lf 131957033582760) (lf 6641584557038233780252)) (node (node (lf 15369412773) (lf 1053967665184194660) (lf 15369412773) (lf 15369412773)) (lf 5839167571) (lf 974935) (lf 8043555127638289121320)) (node (node (lf 97318390243469) (lf 8560081973902582349860) (lf 97318390243469) (lf 97318390243469)) (lf 123709622509721) (lf 3424597) (lf 8486340038001930223660))) (node (node (node (lf 117110136348821) (lf 1035926878395613236) (lf 117110136348821) (lf 117110136348821)) (lf 1414164371814563866) (lf 127558718603428) (lf 6715389545532692463640)) (node (node (lf 10805829783) (lf 8855464088253328293964) (lf 10805829783) (lf 10805829783)) (lf 129206509478091) (lf 62129856929895) (lf 7527082315773431414812)) (node (node (lf 15503646887) (lf 8560081958509419560968) (lf 15503646887) (lf 15503646887)) (lf 118761551708308) (lf 3178761) (lf 7822239234749645635624)) (node (node (lf 12819226795) (lf 8781695105466144456742) (lf 12819226795) (lf 12819226795)) (lf 122060489179290) (lf 3539301) (lf 1008900882584829996))))) (node (node (node (node (node (lf 1409392645) (lf 1080958476622889004) (lf 1409392645) (lf 1409392645)) (node (lf 7583703087) (lf 8781695107665167712298) (lf 7583703087) (lf 7583703087)) (lf 745501) (lf 3359083)) (node (node (lf 954862087519273109) (lf 8412553067204515938358) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550750362) (lf 61029808136231) (lf 6715425574329711493144)) (node (node (lf 14966579355) (lf 1080976068808933452) (lf 14966579355) (lf 14966579355)) (lf 128657491853515) (lf 7449960551) (lf 8412526031313100505116)) (node (node (lf 7046766631) (lf 7969876220142187741192) (lf 7046766631) (lf 7046766631)) (lf 48934106488855) (lf 3293453) (lf 8486322021404397453352))) (node (node (node (lf 80999653353768227677749252) (lf 8633913994989921583156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961229026295952) (lf 7969903271426765963326) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123710025195727) (lf 3252619)) (node (node (lf 5972959257) (lf 8265105215404137693238) (lf 5972959257) (lf 5972959257)) (lf 1613893) (lf 9076870067985174806694) (lf 7896125281440327368728)) (node (node (lf 123705863938201) (lf 1026937271326900308) (lf 123705863938201) (lf 123705863938201)) (lf 14027448523) (lf 1657386792662138928) (lf 837755300651417628)) (node (node (lf 1044931881915957384) (lf 5903633724897170210836) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 135804116066455) (lf 3309863) (lf 8265123222106065813544))) (node (node (node (lf 1695919) (lf 8634031088580233429044) (lf 1695919) (lf 1695919)) (node (lf 3691307031) (lf 8191327260602071187536) (lf 3691307031) (lf 3691307031)) (lf 15101321433) (lf 3539327)) (node (node (lf 972865490711117960) (lf 1080963974181027894) (lf 972865490711117960) (lf 972865490711117960)) (lf 126458200178887) (lf 8121098345) (lf 8855419023669752184856)) (node (node (lf 55528357437477) (lf 1026940569861783642) (lf 55528357437477) (lf 55528357437477)) (lf 7583965201) (lf 679987) (lf 8855419025868775440412)) (node (node (lf 1053944579064430763) (lf 7305703374689027883040) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 66526963769429) (lf 3408193) (lf 8486313016404165951532))) (node (node (node (lf 7674638256168252833928) (lf 8412724202890844700724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 991285) (lf 1925347) (lf 702645112806801432)) (node (node (lf 88521223397517) (lf 8043744298613848326220) (lf 88521223397517) (lf 88521223397517)) (lf 7047159889) (lf 1630363545429098538) (lf 8264898035527627112476)) (node (node (lf 1026919682631073957) (lf 5534689829625983565832) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 119861130461395) (lf 16577781943) (lf 7527082322370501181480)) (node (node (lf 96768634421388) (lf 7969930278730879074340) (lf 96768634421388) (lf 96768634421388)) (lf 123159866671256) (lf 3391835) (lf 918828890037256236)))) (node (node (node (node (lf 319495) (lf 7896026217641687826484) (lf 319495) (lf 319495)) (node (lf 7583703081) (lf 7305793455477668479024) (lf 7583703081) (lf 7583703081)) (lf 696397) (lf 3506539)) (node (node (lf 118209782161559) (lf 8043699250522946633782) (lf 118209782161559) (lf 118209782161559)) (lf 516151) (lf 108203214782563847118569510) (lf 7896017195049270280216)) (node (node (lf 8191210140627843104918) (lf 8634040113371674230868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12248998395249496195084) (lf 132507192058063) (lf 810733702887145500)) (node (node (lf 3288670217) (lf 8560181037701221892104) (lf 3288670217) (lf 3288670217)) (lf 103367511432038939215052822) (lf 3260687) (lf 8264979106917989695528))) (node (node (node (lf 112710479126669) (lf 8043699249423435006004) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873587) (lf 8560181070686570725444) (lf 3959873587) (lf 3959873587)) (lf 122610245099727) (lf 3449251)) (node (node (lf 119307280507029) (lf 8412697182392592056374) (lf 119307280507029) (lf 119307280507029)) (lf 6778691653) (lf 7047274597) (lf 8265096191712208519192)) (node (node (lf 1008894837821505688) (lf 8855491114249139077204) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 13893198023) (lf 132507192074417) (lf 8412634117704157593628)) (node (node (lf 58827831877675) (lf 8191327227616722354196) (lf 58827831877675) (lf 58827831877675)) (lf 9076770979996205891734) (lf 3440941) (lf 8855464068462118993960))) (node (node (node (lf 3288473613) (lf 8265105214304626065460) (lf 3288473613) (lf 3288473613)) (node (lf 135252682399894) (lf 8560289168072744091736) (lf 135252682399894) (lf 135252682399894)) (lf 15101272225) (lf 92367030124555)) (node (node (lf 102815008792731) (lf 981886981401952314) (lf 102815008792731) (lf 102815008792731)) (lf 4765294601) (lf 132506789404901) (lf 8486529178191163850776)) (node (node (lf 10773132750418941878276) (lf 8486529217773582450784) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 123709085556881) (lf 1859795) (lf 8486529180390187106332)) (node (node (lf 24741897609229) (lf 7969849211738563002400) (lf 24741897609229) (lf 24741897609229)) (lf 66526426865689) (lf 3547567) (lf 7822239236948668891180))) (node (node (node (lf 46731190542357) (lf 1008905280631341108) (lf 46731190542357) (lf 46731190542357)) (lf 991273) (lf 1603338648727339044) (lf 7895963151853741735960)) (node (node (lf 87971467575436) (lf 8634058123372137234508) (lf 87971467575436) (lf 87971467575436)) (lf 12101532535098593296452) (lf 129207851638955) (lf 6641602571436743295004)) (node (node (lf 11745435815) (lf 6493974564656153624584) (lf 11745435815) (lf 11745435815)) (lf 5704818709) (lf 210014640652382) (lf 8264952085320225423400)) (node (node (lf 4228243499) (lf 8781695104366632828964) (lf 4228243499) (lf 4228243499)) (lf 6107521051) (lf 3318163) (lf 8855392013067104190508)))) (node (node (node (node (lf 92369178460297) (lf 8486322028001467220020) (lf 92369178460297) (lf 92369178460297)) (node (lf 132503030849705) (lf 7969885249331675054128) (lf 132503030849705) (lf 132503030849705)) (lf 1826911) (lf 3408241)) (node (node (lf 117659959279767) (lf 8043735279319965663286) (lf 117659959279767) (lf 117659959279767)) (lf 105015844192430) (lf 131407277777063) (lf 8486313005409049673752)) (node (node (lf 6509830173) (lf 8412697198885266473044) (lf 6509830173) (lf 6509830173)) (lf 114912724033677) (lf 1080995317913796814) (lf 7896026204447548293148)) (node (node (lf 128104984289447) (lf 8191327221019652587528) (lf 128104984289447) (lf 128104984289447)) (lf 135804653084887) (lf 3178785) (lf 918826691014000680))) (node (node (node (lf 112160656195725) (lf 8633995059783214399540) (lf 112160656195725) (lf 112160656195725)) (node (lf 3557187605) (lf 8560226107782356140102) (lf 3557187605) (lf 3557187605)) (lf 1008928926708908190) (lf 3219847)) (node (node (lf 88520954912905) (lf 8634085132875273601078) (lf 88520954912905) (lf 88520954912905)) (lf 15302557893) (lf 8121032807) (lf 8043744270026546003992)) (node (node (lf 1368229) (lf 8412724221582542372950) (lf 1368229) (lf 1368229)) (lf 16040714439) (lf 16175145137) (lf 918820093944234012)) (node (node (lf 129204361732267) (lf 7969876227838769135638) (lf 129204361732267) (lf 129204361732267)) (lf 5973401685) (lf 3424565) (lf 1053934679835361320))) (node (node (node (lf 10805715085) (lf 8855401024664405458996) (lf 10805715085) (lf 10805715085)) (lf 3691421737) (lf 6913040483) (lf 98964099989515)) (node (node (lf 102265185861787) (lf 1053944575440011322) (lf 102265185861787) (lf 102265185861787)) (lf 7047159879) (lf 131957033582820) (lf 1053925883742339096)) (node (node (lf 15369314469) (lf 1080987063925211232) (lf 15369314469) (lf 15369314469)) (lf 1080987069898670224) (lf 8121147495) (lf 1053928082765594652)) (node (node (lf 1351104630041640972) (lf 8781695102167609573408) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8120901657) (lf 3391821) (lf 7822257251347178405932))) (node (node (node (lf 99516339658901) (lf 1026919679140855860) (lf 99516339658901) (lf 99516339658901)) (lf 34638576050203) (lf 125909316706469) (lf 8486258962213521129496)) (node (node (lf 2080595991) (lf 1008918474770874444) (lf 2080595991) (lf 2080595991)) (lf 58829979623499) (lf 129207784521898) (lf 8486276978811053899804)) (node (node (lf 127005338443943) (lf 7231916385199915925512) (lf 127005338443943) (lf 127005338443943)) (lf 117112149942421) (lf 1974497) (lf 8855247895680004816936)) (node (node (lf 11879702695) (lf 7969930279830390702118) (lf 11879702695) (lf 11879702695)) (lf 120410684874907) (lf 3424613) (lf 8265123224305089069100)))) (node (node (node (node (lf 106507) (lf 7822257255745224917044) (lf 106507) (lf 106507)) (node (lf 132503030800529) (lf 8781623053369664536624) (lf 132503030800529) (lf 132503030800529)) (lf 6376087639) (lf 3359091)) (node (node (lf 5972893719) (lf 8634031089679745056822) (lf 5972893719) (lf 5972893719)) (lf 516145) (lf 9076870068535266394278) (lf 8412535036313332006936)) (node (node (lf 88521357631641) (lf 981901275053113428) (lf 88521357631641) (lf 88521357631641)) (lf 112713499443340) (lf 1076488969238724782) (lf 8486322014807327686684)) (node (node (lf 128104984289417) (lf 7231979437793722482700) (lf 128104984289417) (lf 128104984289417)) (lf 122609976631447) (lf 3162407) (lf 8412670153098246389800))) (node (node (node (lf 1433745) (lf 8043735278220454035508) (lf 1433745) (lf 1433745)) (node (lf 1482900) (lf 8560289158177139441734) (lf 1482900) (lf 1482900)) (lf 6510338137) (lf 3408255)) (node (node (lf 7969714099905612644488) (lf 1026920778652483638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 14362984647) (lf 62129454227497) (lf 8855401009271242670104)) (node (node (lf 1859755) (lf 1053959968602800214) (lf 1859755) (lf 1859755)) (lf 7583965263) (lf 974947) (lf 954848890963263516)) (node (node (lf 12550791339) (lf 7969732118148251156512) (lf 12550791339) (lf 12550791339)) (lf 8120901719) (lf 3391803) (lf 7896017206044386557996))) (node (node (node (lf 11879456905) (lf 8486484157588052852788) (lf 11879456905) (lf 11879456905)) (lf 991287) (lf 15772459235) (lf 6641530511643681980440)) (node (node (lf 1286173) (lf 8412670172889455689804) (lf 1286173) (lf 1286173)) (lf 5436383241) (lf 131957033566376) (lf 6715371533333206204444)) (node (node (lf 99517413531813) (lf 1080989262948466788) (lf 99517413531813) (lf 99517413531813)) (lf 6107619411) (lf 974903) (lf 8633850937998068514856)) (node (node (lf 792728653582860428) (lf 7231979450987862016036) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709622493337) (lf 3490133) (lf 8633913990591875072044))) (node (node (node (lf 98966516727957) (lf 8855491096656953032756) (lf 98966516727957) (lf 98966516727957)) (lf 1414162721943142426) (lf 1044961022799544484) (lf 7822194189957278826520)) (node (node (lf 12819112095) (lf 1026932873280389196) (lf 12819112095) (lf 12819112095)) (lf 129207314784459) (lf 7584211051) (lf 7822230220953321111580)) (node (node (lf 1384489) (lf 7231979435594699227144) (lf 1384489) (lf 1384489)) (lf 117112082825364) (lf 3227913) (lf 7896026211044618059816)) (node (node (lf 16040452267) (lf 7231979454286396899370) (lf 16040452267) (lf 16040452267)) (lf 120410617757850) (lf 3359079) (lf 1026915281094344748))))) (node (node (node (node (node (lf 4630814725) (lf 6863008549512073887796) (lf 4630814725) (lf 4630814725)) (node (lf 3288703017) (lf 7969849220534656024624) (lf 3288703017) (lf 3288703017)) (lf 794709) (lf 3391851)) (node (node (lf 1237015) (lf 837769594302578742) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 108203214782563847118798918) (lf 6862999526919656341528)) (node (node (lf 12819095703) (lf 8043744303011894837332) (lf 12819095703) (lf 12819095703)) (lf 128657491869899) (lf 132507192090855) (lf 8486313007608072929308)) (node (node (lf 3288670245) (lf 8560172030501967134728) (lf 3288670245) (lf 3288670245)) (lf 103367511432038939215151174) (lf 3162383) (lf 8855256902879259574312))) (node (node (node (lf 81000833945388945089052676) (lf 837768494790950964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961228892078224) (lf 8781695118660283990078) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123710025195679) (lf 3375481)) (node (node (lf 5972893705) (lf 8412679167994082541622) (lf 5972893705) (lf 5972893705)) (lf 6778560579) (lf 1908841) (lf 918817894920978456)) (node (node (lf 123705863938193) (lf 8634112170965712289876) (lf 123705863938193) (lf 123705863938193)) (lf 14027448519) (lf 1657386792661942320) (lf 7822338307344378200092)) (node (node (lf 1044931881915941000) (lf 7969714097152671875092) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 9076798002144061571270) (lf 3195179) (lf 981877085797302312))) (node (node (node (lf 113261375897744) (lf 8855392017465150701620) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802505322647) (lf 8560262142076933308496) (lf 135802505322647) (lf 135802505322647)) (lf 15101321425) (lf 85769960259591)) (node (node (lf 1269787) (lf 918836586618650682) (lf 1269787) (lf 1269787)) (lf 5436399685) (lf 66528037642281) (lf 981868289704280088)) (node (node (lf 55528894308389) (lf 1035947769116541018) (lf 55528894308389) (lf 55528894308389)) (lf 123709085573325) (lf 1666396739890462770) (lf 981870488727535644)) (node (node (lf 1417261) (lf 7969786161343779700768) (lf 1417261) (lf 1417261)) (lf 53332287332377) (lf 3440961) (lf 8633886968994110799916))) (node (node (node (lf 1812127763) (lf 8486511179185817124916) (lf 1812127763) (lf 1812127763)) (lf 8120606761) (lf 1876069) (lf 6641584554839210524696)) (node (node (lf 86322065875085) (lf 963882478497087564) (lf 86322065875085) (lf 86322065875085)) (lf 5973352457) (lf 1630363545428901930) (lf 8412471988117571960860)) (node (node (lf 1368103) (lf 5903624711100845686792) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 16577650871) (lf 7822230227550390878248)) (node (node (lf 3288719403) (lf 8191327236412815376420) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3490139) (lf 7896161321232462676012)))) (node (node (node (node (lf 1122313) (lf 8043600170231632674868) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 7674728336952530599984) (lf 7583703057) (lf 7583703057)) (lf 696349) (lf 3539307)) (node (node (lf 118209782210711) (lf 8265060179407863906358) (lf 118209782210711) (lf 118209782210711)) (lf 4228341815) (lf 131407277777123) (lf 8043591147639215128600)) (node (node (lf 1318945) (lf 8855401042256591503444) (lf 1318945) (lf 1318945)) (lf 114912724082885) (lf 132507192058031) (lf 6863008536317934354460)) (node (node (lf 7046832169) (lf 8781541966586139164680) (lf 7046832169) (lf 7046832169)) (lf 122610110882003) (lf 3293461) (lf 837761897721184296))) (node (node (node (lf 112711552868493) (lf 8265060178308352278580) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840787) (lf 7969930296323065118788) (lf 3959840787) (lf 3959840787)) (lf 122610245099679) (lf 3473785)) (node (node (lf 88520954929289) (lf 8634058111277509328950) (lf 88520954929289) (lf 88520954929289)) (lf 125908377247941) (lf 66528037642343) (lf 8634031073187070640152)) (node (node (lf 1008894837821505680) (lf 1053958869091172436) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14966972619) (lf 16175194321) (lf 8486421093999130017820)) (node (node (lf 10994736874783114616842) (lf 8781623037976501747732) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 9076798002144061472918) (lf 3522861) (lf 1026913082071089192))) (node (node (node (lf 3288473609) (lf 8412679166894570913844) (lf 3288473609) (lf 3288473609)) (node (lf 135252212498582) (lf 8781695132953935151192) (lf 135252212498582) (lf 135252212498582)) (lf 15101206689) (lf 819754091852234763)) (node (node (lf 120407194837147) (lf 1008908579166224442) (lf 120407194837147) (lf 120407194837147)) (lf 5973352519) (lf 128108608659625) (lf 8855464059666025971736)) (node (node (lf 10773348923201055662084) (lf 1026943868396666976) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 132505178579089) (lf 16510632146) (lf 1026906485001322524)) (node (node (lf 26941055082509) (lf 8191210140623480274976) (lf 26941055082509) (lf 26941055082509)) (lf 8120967257) (lf 3424585) (lf 8264961094718503436332))) (node (node (node (lf 46732801155093) (lf 8486529193584326639668) (lf 46732801155093) (lf 46732801155093)) (lf 991257) (lf 1603336999258325028) (lf 8043537104443686584344)) (node (node (lf 86321998758028) (lf 8855419052257054507084) (lf 86321998758028) (lf 86321998758028)) (lf 12101532530699875680264) (lf 130857656139978) (lf 6715389547731715719196)) (node (node (lf 12282306727) (lf 7969714090555602108424) (lf 12282306727) (lf 12282306727)) (lf 12544182333624451366932) (lf 210014640652350) (lf 8412526037910170271784)) (node (node (lf 7449468971) (lf 8560081975002093977638) (lf 7449468971) (lf 7449468971)) (lf 12765570287405265141786) (lf 3514795) (lf 954857687056285740)))) (node (node (node (node (lf 10201727113) (lf 8633895980591412068404) (lf 10201727113) (lf 10201727113)) (node (lf 97318390276241) (lf 8560181059691454447664) (lf 97318390276241) (lf 97318390276241)) (lf 53332690034775) (lf 3441009)) (node (node (lf 1253401) (lf 8265096208204882935862) (lf 1253401) (lf 1253401)) (lf 105015844192414) (lf 128108608413863) (lf 8633886957998994522136)) (node (node (lf 6509830169) (lf 8486484175180238897236) (lf 6509830169) (lf 6509830169)) (lf 114362968260804) (lf 1080995317913796782) (lf 8043600157037493141532)) (node (node (lf 128104447402121) (lf 8560262102494514708488) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415303) (lf 3211553) (lf 7896161319033439420456))) (node (node (node (lf 112161729937549) (lf 8855355988668131672116) (lf 112161729937549) (lf 112161729937549)) (node (lf 3557072917) (lf 8191327255104513048646) (lf 3557072917) (lf 3557072917)) (lf 1008928926440472734) (lf 3416479)) (node (node (lf 119307280490633) (lf 1008906380142968886) (lf 119307280490633) (lf 119307280490633)) (lf 125358554316997) (lf 7047274537) (lf 8265105198911463276568)) (node (node (lf 1400997) (lf 1008923972329013334) (lf 1400997) (lf 1400997)) (lf 16040845519) (lf 132506789224625) (lf 8265096193911231774748)) (node (node (lf 12550774955) (lf 8781695096670051434518) (lf 12550774955) (lf 12550774955)) (lf 66526426882133) (lf 3473717) (lf 1080956277599633448))) (node (node (node (lf 11879456909) (lf 963869284357554228) (lf 11879456909) (lf 11879456909)) (lf 8120623157) (lf 7181475939) (lf 100063611633675)) (node (node (lf 119857371906203) (lf 1080966173204283450) (lf 119857371906203) (lf 119857371906203)) (lf 5973270537) (lf 1080992019110461608) (lf 1080947481506611224)) (node (node (lf 12148121765) (lf 8855473108646722584676) (lf 12148121765) (lf 12148121765)) (lf 1080987069898653840) (lf 8121147479) (lf 1080949680529866780)) (node (node (lf 1351106279510409228) (lf 8191102056431446442020) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 123709622509781) (lf 3490125) (lf 7896044227642150830124))) (node (node (node (lf 117108525703317) (lf 8634112153373526245428) (lf 117108525703317) (lf 117108525703317)) (lf 1414164371814629418) (lf 128108474179749) (lf 756688308335345688)) (node (node (lf 6375858207) (lf 8486529206778466173004) (lf 6375858207) (lf 6375858207)) (lf 99739700883462732043010058) (lf 1071985919098699946) (lf 774704905868115996)) (node (node (lf 127005875314855) (lf 7305703361494888349704) (lf 127005875314855) (lf 127005875314855)) (lf 119311307415701) (lf 1966304) (lf 810740299956912168)) (node (node (lf 12819243183) (lf 8191327237512327004198) (lf 12819243183) (lf 12819243183)) (lf 122060489244874) (lf 3457381) (lf 981879284820557868)))) (node (node (node (node (lf 352267) (lf 8264979113515059462196) (lf 352267) (lf 352267)) (node (lf 797232803100295312) (lf 8781695110963702595632) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376054863) (lf 3391859)) (node (node (lf 1677893641) (lf 8855392018564662329398) (lf 1677893641) (lf 1677893641)) (lf 516129) (lf 8781695141208057757862) (lf 8855256894083166552088)) (node (node (lf 123705863954589) (lf 8412724220483030745172) (lf 123705863954589) (lf 123705863954589)) (lf 114362968211596) (lf 1974385) (lf 8633895967397272535068)) (node (node (lf 792726454291169416) (lf 8560172032700990390284) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211661586583) (lf 3211559) (lf 8634031081983163662376))) (node (node (node (lf 1695889) (lf 8265096207105371308084) (lf 1695889) (lf 1695889)) (node (lf 12148048020) (lf 8781650087062056714310) (lf 12148048020) (lf 12148048020)) (lf 53332689952801) (lf 3441023)) (node (node (lf 972865490711134356) (lf 8855473083357955145782) (lf 972865490711134356) (lf 972865490711134356)) (lf 15436726471) (lf 8121032805) (lf 963853891194765336)) (node (node (lf 124256223805604) (lf 1080981566367072342) (lf 124256223805604) (lf 124256223805604)) (lf 6510223437) (lf 974899) (lf 963856090218020892)) (node (node (lf 15772016811) (lf 7674593220167616217120) (lf 15772016811) (lf 15772016811)) (lf 5973401625) (lf 3440955) (lf 8043591158634331406380))) (node (node (node (lf 14026940553) (lf 8634058110177997701172) (lf 14026940553) (lf 14026940553)) (lf 8120623129) (lf 1876195) (lf 7822122132363240767512)) (node (node (lf 18143888187405) (lf 8634031101774372962380) (lf 18143888187405) (lf 18143888187405)) (lf 7047159877) (lf 1925227) (lf 7527028272577902870556)) (node (node (lf 125905692598437) (lf 1053968764695822438) (lf 125905692598437) (lf 125905692598437)) (lf 14430150867) (lf 7986798679) (lf 774711502937882664)) (node (node (lf 96768634470564) (lf 7969849213937586257956) (lf 96768634470564) (lf 96768634470564)) (lf 123159866687700) (lf 3359063) (lf 837764096744439852))) (node (node (node (lf 116558702772373) (lf 1053941276905127988) (lf 116558702772373) (lf 116558702772373)) (lf 105015911211163) (lf 125909249589412) (lf 7895981166252251250712)) (node (node (lf 14966595743) (lf 8855473095452583051340) (lf 14966595743) (lf 14966595743)) (lf 129207314800843) (lf 7584211047) (lf 7896017197248293535772)) (node (node (lf 2751782949) (lf 7969849198544423469064) (lf 2751782949) (lf 2751782949)) (lf 118761551593620) (lf 3293449) (lf 8043600163634562908200)) (node (node (lf 12819226791) (lf 7969849217236121141290) (lf 12819226791) (lf 12819226791)) (lf 794715) (lf 3408231) (lf 1035922480349102124))))))
set_option maxRecDepth 524288 in
private def p25481 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4a5c2c45708dd2e0e2928b818af218ba012c57d00492dfe0fd804696fb15942a74b7b807e00f428c4b79805e07825bbc10101292dd619982c296e713945b8c28703520a02113c53d0ad90886113803d0441296e52d857096df00c40784b6d88aa11b25b5c48916d317ac2f8474d88aa1d325b3c28d15412d96260856a96c70d8c1fc4b6189fa15ba5afc1fb05352d76212830296b70d841bc4b59894e2d5e23585d50c112d5601881e496a7050411d4b518c1e16bc5294b4f80b200da5a6c31305612d2e1b0837a965b154c5964b4985fa2bba5a3c1bb168b03441424b43883a0fba58fcb1f0add2d061b0837c967f058c1204b3d806203440774b378aa6117417e83f7166e13ba59dc56707612ce62b3824c966f13e420a856c966b0d7c1bd45a98bda16a2599c2ad06dd2cc60688b2f85fa0ff2596c4bf0ad52cae157847e9653159c046824c964f058c11d4b2583760a12591c4fd09cd2c8622e84ee963f0a1c58ec0d105052c6e145827a96330bf41fb4b1788be11e258ac567011a0f641d54b1381a20fe2588c1fb053105760ae823a961f0d841fb4acd84262b32586c127023e011a585c1bb09e12c2622e847a960f06ec1404b05845609f2581c07b04812c06315860895ff115c2744afd8bfa151a57dc46109dd2be62168af786c60fda57ac10101a92bce1f880d695e307dc10f4ae580ba2b92577c36308460fda576c1f704452bae195851a95d30d7c1bc4ae781fa0a62572c19d00312b8e08380469513117423c40e9815203a2122c10b048929e628480468b2f017400b45818236009c2c085968c770cdc3194591848e153a122c20114f105ae23084a080cf0914033859102d518de19484368c6b08ac13b45a38b0e168a319c2010a3518b623284f48b3b167407a4623866a0afa310c2010531187607a859100cd186e02980188c17016418a80368c0b080414d4601812600e62b3824a801b003401c43a987520eaa17bc4a7151100a600e802885cb0b9c1724011801200420b4c00d02d1009600e802482d700340b5402180420bda013c01d004d17d631686208bdf18b430045e18c5a17822e7c62d0b9d175631685f48ba718dc2ea45ab8c6e16aa2c9c6370b25161e31985868b9b18cc2e945cb8b9a172a2e1c5cd0b8516be2e685ae8bcf17bc2f345dd8bde17722ebc5ef0bad180e30d860a8bfb186c30145d18c3617422fbc61b0bed17a631d85e88bdb18ec30245eb8c7617f22dcc5ed0b71166e2f6859a83d718d40f545998c6a16622a3c6230a8d17a630e8546882717a420941eb8bd6104a07ac00d03d5019e033800b01e92b86029801695bf03ec054809095bb04942bb40af81f602bc0484acf815e2b3a56dc0ff08712b6621a843715af0d8c1fe47f188361fc2387c1050e1d2b563df82650fed2b4e0fe851c95a30ccc2524acf80b6005a387c0630652011a2c5c28d0e1d005605580148073162c01c41eb83d605a2566c21b008d1d760fa804680530004014461f89c21d722c3c5870071169631b861f0a8d16162c285a48b17162c0b54583826e07822bec57d0b052b2e0fb82989593040c1284ac78c7a16f631b85bc958b07fc14c45858bda16120edc05703b6087a561c05703b600ca321c4f90949179631b85e48c5718b431545e38bc617bc32145d98c6e1762560c55b083615c255fc22d051e09e2308c0550c2118e631d8639154d2ae63fb841d0fe5189619580468b4f014c0194589807600ca0d7c1af007216242d3457d8c4a15f22ddc63b0b75160631a8580950729642f8474d88da16862a38abf0be1162e2c585a08deb1bd438381490e991636197843881d303a40954089811200e22c5c6250b1502262c68a830111184607480328af7004401c8ab90af51676560859c81eb03d404445898c6a16222d1c595023516462c886110b452b06319857a957f18ec30e4abd8c7a181e31b8606957707ec0e24ab98c66161a55bc6410c3314942bcc5790c312ad62a9856f1567296c2b54ab186760c5a557c16104750a5e1998438852b0a5c0208294955b010c14c4aab811a093a554c555096a15aa553c5530ae116ce31b85b2954b157c15d83869547042c14c8045086d1f0e13287c2954315742b84a9f80ea08f254ec123153701dc0754a9986be0f6454bc07706f52a5603c823c95270ee415d8a3a8c4318842a345db8c5a176a2efc63b0bbd16d631685b4952300b409380ec951f0abc18b4a8d85fa0c5a545c56d0a460d5e31c863b0c250d461a8803f06ad23fe09b828491f70cb418348f791ee23ec25484b9120123ee48284ab11fd23de47e88fb095e23da544ca8913220b444c54a8985ca264c16a8988950f15d426e42e585ca0b3c4c64a85857e158c15e4a838c221642540c1390a9d0ea62b183a914ff0cb415f4a7d865a0af253dc32f060d29e619b8046826715242a683aa825b04cc01d812c825f01040974a7780ba066400c4a7580c2088a539c1f90a3529c61968300875f0ebc2a583a894df0eac1d4856308670c9c15f44318866010c2184a6d80be0062535c05f002d29a618783250601299e19382bc94cb056c11d4a63873a0e3c05f4a6183fa071252fc6290be718dc2f94a5d8a9605dc1274a5b8c4e296631d863894af082c2944289845a0a2413b433f87720cfc1764a55877a0f3c4524a5384160742176c2bb05d9) (q (ReplayFast.packedGroup 6 0x2a4e54986fc99eb099465f4cf384a622da678c4ab1795337e2ba8cdf0e95313e6278cef84ca3302676c50512a133ae65b8ce985360a02673c03503c1339665a870c8db7099436d4ce38432057c0ef4ce192a609944344cdf84ca1c0a66ec46b19b7297c5cc4cd984a6224a66bc2610f293356132873499a7031c5b14cd188b6133423d4ccf84da1d92666c3250605332e196830299930344663c1b70509331612982651141330e12988a0998309843d44cbf84a61c8a65ec253116132ee3bb8259103532e61498280996f0a040818284996b09843754cb38502040c06b4b79959a2de402343a7874e0eba658c03f060d32be059819e8f57132c25a87aa995b09946024cab80320b92654c4d505c9329e4d68ab4994b141451f4c919292258c49e8c9112bd328e5d78b0118d132861838325063d327e13186d0993b010c14d46c384de1b0a64dc6090baa2f0a614c265185132660218306992f07ec64ac1030531324e13087b6992313fc51f4c8f84da1d9a646c25d1175321e1a18c869917098c36a4c898aea253a643c20d0a4d32162f6861299070a9419d8be099031574146856e98ff212463ec25d101531ee12e880e98f304740234c778246020263ac325060d31ce2ba88648d2709bc3494c7184de1a5a0bfc17f091131be09e8c6d826e11ea635c56504953046608883c98d312bc5e54c67898a15aa632c4ff095e2ad2631c10101ad31861468816902b097440a4c5f84ba204262ec4b90a49316e198851898b3181c62bc6150a4528fe20e8a3e98ab156427f856c98230ffc41f492d82823042493c9271259314e031822497b30a4c1264a3f857628fa493c4ff124d24a627e8505125126b627e8bd885ef1d4c4d6873e85cb0bdc1724c5184ca24ac4d68910989f1db4136886c989b2ad42828c4b87fe2172624c2531151311e13082650f691b6e13686da988b115c27486090baa2f12621c4790a660c7a620c26d0ed930fe516887e987b02540614c3b84c21e7a61cc2bb090d30de27e84b90db130d630484e898670a2c4684c31826e11fa617c2bd094930b60438388985713f455a4c2984a622f2613c25311853096127829a984719045604c21964613f460fc6030c8215ba409c25d102530762678224983709944ae4c1984da1dd260bc4ff0319305607c8046982709944904c1184060792607c26512a53036132892e98172c045e54c0989762f12603c25d0df1301643f8c0384ba205a600c81904ba2202549c2650e7926b62828a9293572b1c2b749a7934e26ac21f89ac8d0b1a6c12e868497b3141443c4b8b84ca1d52516c26d0ee50f1e1e283c70d35037e2548a2c8097012c06f42df8ab20b7a175c3d917150b8e19d82e285b30b641754bd784de2f5a5a1c35d1685145e082851681f703ec5ec4bff89522db25fec10b0c0900a6024802887e304141f84af3820a2bca5f8cbf1006d2fee06883fa97e300fc1814bed866e07f4023496b829207524b4c0d117e90e9e1d38ade92cb0cdc0858434813709bc13286868133026c4b5809912d1197e35584050cbd027604d809d014225924cfc06300c211424c9c5670aca0b021d0c4bb096213144ac42e385a60b8a17bc3a105ed0b961d0899305ca265a1d0cbf117d90e6e2b383a1049d009626484c50f5d00064cf89870002009214bc39b052d2fe62388bf7974e14925fac36107f12ace08280d48de7118c2a746d98aa62acc2b640258092009400840e981f601540744517865e0fcc21a41438a2e050c37681470de5050e0a181450e09145e36c86e702921b6a28ac515008a145a5b5c1bb03bd28b622a8b6d09fe2daa06fc00501bd0b8e51682dd05c628d2516ca2905d228b22c0c56704a1037e06f858097e72e0429142df89fe121a16ac2d505be2602175cbf314560bac5164bf385c20b8c51c42d9859a0b6416b8a3097e30b5c16982d9148d2e2e2b38b8a97df2634164898697db2fb417382e914712fb651982eb14692fae22d847a97d315342a483ac97cf137426d845b08fd128e22a846a893f128c2a4849e8af700042bd453f8a8a14fc1c34be58aa615b25f1c2fd09dd2f86018831e934b0a2c55340a3829211c204fc28704a1026e051809f01362692276c0d101d513ae22d84a0893713ac276849a97bf153409f465d8cca099432e4bdd807e00f428e4bdb86260c021f8c3f101b52f66054809295f30be457c4bd784d6098c3bb4bd586c614fc29e83f907ee031c17982790b82138a5e9c0c705e60fea5e8c26510a92f3e0498250979b17cc2354bcb8aaa15aa5e4c35f178f159c2a74bc5855a2f0e22b846a978302342b383b186c60fdc53f83b0977f0aac25f846a977b03f45bf4bbb89c62af42b64bb985fa0c721d3c567074d2ede17d831a976b0c7c2258378976713f422b8b5709c52ec622b85f10bda138a5d7c4fb08b2138a5d6c03103c12eae1ee8b4a9753080c2924ba78baa185a5d2c5df07112e8e0a2847097430d042914b9f882a0fea5ceca590add2e6e27c856e9733154c2b545b78bee16da5cbc3d716692e5622b846c9727129c23d4b9186c20ff25c7c0010021123e247854e8b83180c2e04b8d8a7a15041c34b8b811a0d7c1d583ad17130ccc15f49ef827a153a4bdc54f12e704f4142418d8ab215ba0c1c18d12f6060c4f7418d831e06040c689728c7318e43134b8786c6) (ReplayFast.packedGroup 6 0xde41be83b301ce302c141897b05361594625cc4b10cd3136183834905e60abc69c8c3108be0c7c142828108f2039c14384a706fe35041d98c4d10cd356613687689aab039c1be4d5380ee0f8a6a8c85b07fe21926a6c26501c215d4381cd4d0e06101442c4d4d87fe102c3804d4994be15aa3adc1490eb5345e2318b670502152c14d8d0582f612925b3c6f30502159414d446f8b6a175411c8cc108dd1d2630485ef090d164e1b08d4c81c30c2c4b487491aaa1d2418589690b260c2c3a480e1055e25a45b3840b04c234143754b67855e15d41308d050f511d26070830b0e9209945b34d0589a62c5a5b3c361055e0de41d982f712d20bcc2ba8b6708161c1c68b8aa896cf219c68b8b66991309946a84b7988be055423d4b679552219a17bc45b099a11e2070c30b06c225a41798b7901c2164c64484571a921bdc0a485750e962d9c1bc8b4b054a2e1403e85f104a617b439184e31a0a13e453e873b05ed2d9e4b482f306c215d43a586f70292115c6a984e30c12180c2ea864108da12b43a98b671aaf098c32e4d5392d213e4282875304c2098c129865d0dd6354c3914b6787b21cfc20d8b670e761c8a6aac5751a9535261858b7901c225a42c98c89081615d43fd814908160d841798d550c12352412986f30aca22da6aac4570baa094c23688b7095a1cec4a84d5389a20f640bb8a7d093d32264b4874f08163222639c2530fa1164e2ba8c4081c32de413280e08227158c2a740e186160d844b480e10e0a31cc08983cf0b2531ce4b483610766164e38282f318160974383873b0df1038618589691aa2102c63980e102270c2c2ba836106f20a9422b82f3097e2f0c2f885f70bda18bc271893517321bcc1de85631099038617c857506c20fe406980c70f8212fc1d9845705e6302c5cc88670c5217cc2c9860708da11ac57f8141028a0734152876d06fa134403480e102261a4405b81a7034608743ae4d518aea351a6a6c2b306f13306152806906f92de6185836107f2034c4b485751a9a0be45bc8c411982102c0db8acd03be054465a4cc185f215d406981b7159a077c0a88cc0988321b4205870c96f33534185836107f225a413282f901a6310420581b716f20a041488c06988315d406981b7159a077c0a88c409a9f0a441404d4d861615d44b487491a97352c39a84090e95352e208840b11e9352639389508e9309946a4472d8e921024205872c8e9323cc20887489a930c2c2ba89691a8f351c41784110e05351e204840b0df5351641884110e09350e13288449a8314143938abd031934fe44a83ff112d34f63f483ff0fd534e647d873706620c1a695c4191a6d0c2e2ba8d2b1a720c2c1328d3b923a0ffc4904d398aea34e2605c7270956302a69cc30b1a56304269bc727157a34c269ac95307fe2522623c401081a20b2618c45f186130fe6238c3e9a5715d46954d3384de1a3a698c5050ab215b268bcd170c5131ae0bb8c6a9a570c2c69582651a5f101c20089429a5b09843d34d2b861634a6200840710b1349e136876a91d31004206840711d134960d48afe9a470a4c5bf4d21883615b2685cb0109c5304e2038718981b09943914a938c5e17f4243430b8616342c6098c0d1a262a4a606c5751819308e165853e981b0bcc6858c131a4230341798d0b18263484132873d124a24840688b87168a115c48881a9184613a2690c8450dfa210441f80d1170e2d1441d81a915fe308e1418603050e308a68fc4590a0a30e268ec40b1241346e22f847a982715d46858d190816304a68cc40b107d342e2ba8d0a9a2f181c3934d0b9a2e0c2c6858d13081e101c132874a9a2f342c20785750616344c68ac4070e05344e17c80d1168a0fe42a688ff050611fc18980ed18ee2ef2687c565049d342e2ba8d0b1a1e101c4a94d0f9a16103c18582f905e6343c68880d1170e2d140d48aff0506180c143864118ee2dfc1498d13080e33ca689c86d1582215a688c4070e95343e203894e9a1709946854d0d880e21a2685c40f06160be46858575080e317a685c575080e1c0c68580d1168a0a0c0fd8293008e00b4040812301d9342e38180d1168a03ac14180ef00aa2ef2684c0570a75341e0238c77805a03b463b80ee9a0b159c04683aa9a072dc42b74cfb850e0a0266ac21d042a011a612c13b04952fc625f8bc4926b1414433473b8aca1bca39cc08d02ee159c127430b86162d1439c8a9306161ce4208882904ca238a39ccb45081a103c37d8b45081e103466a4737899a334409a849e878b0edc1e289348e4f116428284e286171cdc17981a919fe340c67d8d050de20c2c39d46f197e204ec612430b8de21c9c39c814915fe182430785d50b5e2e1418581d499f703742088cfb0fc220a446e88e308ae2bfc0a486090baa12fc2364d03881a101c681857511e9340e39b8bf1081a101c20782651a05309618180d1170e03b4022804307f203bc141854b01f63092681c6fb1a0620ba682ccff03520bcc41488451082115c57f8609109217545df4d0381a2340607780ed024a020267fc13d026e337e158847e8e6f06dc14280d10aea1cdc66f840b1525337e609883e8e6f101c2078cde8e571cac67f872708121cda67fc40b0822236a395c40d080e103c3954cfd8e7a10444714cfb91be104439d4cf984ca20a267bcc7d1986212263ec26518f9))) (q (q (ReplayFast.packedGroup 6 0x242628c3e5072602ea618c02d019a0ce412381791b350f1e34583c70d211ab61e783c90d592e2e066854f0ace0a6c02281ff1b352d9e5b38c3105092d9e54780d1019a2e2c21a851706520c5a098ca8f026231440688d65086e0be41fe828518de15dc2698283094e152c19983370a9a04ec2528909050e10545b34c519a262fea5b3cb67126a18e461dc407109118e631c8b98926b21a443689350db12d9e1ef8cef080e314461d4a45865e10da123c02d169a0c5419c8046826310c45478d6707be15dc098824708622a3c2bb830b07be368c6d042478616091c0404131826215dc54783df1b3e3682098cd67148a31bc2188a8f0aee0c2c1ef8cb9050a2d9c123813096cf2a3c637836505020a4465c8431061603c41238b67062a2b8416082e4948b2a3c48483df1b3a15dc218830b099a14cc29584d305820c6c652861b18ea26564ca8a3705a62912484c90907860f3c6cc4d9b827e06f4023490992120f246cd4da787fe24726d2c0eb16ee02fa484c909077a24826cecd9d1b4a361a6d0ca8f0aee117c1b280810a9e36846c185691a3631bc066813505022d9c3028045057a127a6d2cd9d08622a3c2bb830b07be368e6cf83651b4231bc68d8da3050a36945bb80c29b4313342b48d769b3f117c1b2854f0ad2334447f815516ee36826cecd9d08622a3c2bb830b1ace02042bb8d83019a04c40788ae101260d9439d82c108622d5c6cf8da682630394098834f0635369e1ef80f1062a0b926cfc5330a560ce418d802d008d36762188a8f0aee0c2c6b383df048f367c1b28d771b46367468d8c6f1b4a0a0412380c29b4b23fc073831b02aa29b26d1c11d0c22048c071831b05060a141a48b7e9b3b14cc26984730636153c30d861101ce36740614d9f88be0d942a7845f1b3e11ec63781550502091c6d0c0c11b1600626cfc53309a60c6c30d80c5018203946cec2470505366e1da89369b330ee44884d678862359c2bb4d91812609226b3ca8f17170c2c6b38316951f36345478b8b06c225a406883fd065e35ea5c5cb8b151e0abc605cd911815365e43183bb1095365622c84fb09c935f634d825b1035354e1bc8d5306f92a3e547836112d203441bc83fd1aca0cbc6be84369b1b01ec11e4c75883610644254bf386822fca547c577171636341af837d00f62a645478c7506be0df403d8d9098eb364c4364a8f98ea2a3a6c9c26f0d210f4e1e98691078221321e9c3d307761a326c1cd83050603f607e80ea9b1f131443e4d8d8aee10c46c682f71716363c1f1837906fe153403d8479058214ac6c88ca49b1f10c46c682f7171601dc1be854d08f214ac6c78a951b2310241ff882c9b1f0b0454a8ca5886221644268867194a21a26c6ca8f08be03840ad8b2a8d6f0f541de86b69b17048c07880530179362622f813e9b0f099412982630d4136161a18a569b0703ac077805502612a7603b80ef153a00da6c0c40907fe22326bfc2610f113286650831c97172e2c1b080d107fa25a41978d7b1aca10dc1bc8d7d872a35da6bdc2af060535e622d81129aef117c2a74d758d8e2a644994d738ac61bca6b8c4590a0a2dcc0c64d558aca05dc22d84cf09392a3e547831d0a6611e4240854d1aaa23fa5c5cb8b0aed35a627f84af0a452e2e5c58d691ad935be1328cf29adb099467d4d6b8942127419ac335057935a61578a8f1acf14cc58b4b8b97160cbc28b84351acb042c1414b8b84622e2a6afc41b07761b626aec41d0ad935364558403111d171e27e84e30a7a15ba2d6c20b0b5a171c52981d70352008c14080f1050e34e608782a29a6b101c1ff891899c30aec16f4b8b8aee03862ba80e087df01dc63840e187de03845c580e107de099469a4b8b90be0ffc43443ef8aea0c2c070896919c20fbc2058b8a842b08540cf4b5782f20a4412443ef88161c22070c57501c22d5c1f78cfa9a57098c3634cfb99f6100c1ff88f499f7250c20488f09957150c11c43ef96ae03841f785e790c60ffc43643ef8616038447d8d4d07de179c18381b7007e0d245d68be1043214d41b88caa8bcf0fbc0708b57060e06dc022804305020a6c17981b70e7633ea1f7cd4d06162d5c07088fb05e634ac1ac854b0a9a0d7c183804500860cc469c8d5d05360a0c14080c7035204ec57f84a51abe18342f38d6119d20fba6b0c28d1161357618383310a9623ec1798d05184a0a1c6af4c25984a0a0269cc30b01c22d5c1798d5b055e34e46188cfb99f6357a695cd2b197a0ffc6794c7598ea3572695c2f318ea357439d8d2b05e635841528d5f050e0a040d48aff0c1217545c281491ac71fdc1ff87fa9abf357c1ff8d4112a13586179837d063e008c0738285050606a41438aff0c1e16bc6af83ff12d61fea6afcd41128d34ae4a2894f1a5625626aec2af18620df418f80e70509356e4a283ff129d35365ab80e11899345e02b803299d3107420c8936989b312c4a184050e95312e1ff840b0e8d302e417840310b12d5e0708b5706092d66137869496af038418582650aea353418383310692010c02288fb05e631346a88c0b054a2d5c6258d1708ae06a409d8aff16b2127a5abc4570e4e12ac5ab4c0b860e0cc4021804511f60c7c6ad854b0a9a302c62584a51a0a04ec6744c0b85e6302c6a083b3050e0dfc07382829a0b15342a58d049ab70c1c021804505e6) (ReplayFast.packedGroup 6 0x8ec54f826d02a61e6c1e686709acf36645cf4d07877a21325cfc30b173e21b263bc5e307112e7e6c68cec8cf7097433d4b738352181c5c844c1828a130212fc25f0d312cb64298a990d2d0c2e1ff830a95a3021c12444e98c52189c3038a5915fe2a9c1798b9e861713a46d7830b15a22cb4132835f0ace25ec0688a991a652cb6568830b09d236bc216826516e510b60688363170e0a0c1fe842f085a0a44683830295a313a4132830b09d236bc5688d6d1b2e217c63a884b18ee2cb43138a591a621cec42e4c778aa6152c63b863f1b362b025d2cba50c4d31de1ac862b0bc22d9467883890ed621740438a5c95a30c2c6d78b731b5e03445c582830a961534148829301a20a1409d81a905060a1c20386ad108a20ec63b841b008e33fc17c84f90a0a0fec5688842861713a46d78d7d09d236bc6b3830a9afb31ec6bac0d11b622e1a185c4e91b5e31ec06889671aca0fec18585769acf35b463d4c239b0e35f2274c3ff19da36bc6d984e907020d7c2b3897b01a2218c1318d7489d336cc6768daf09d2034443187f7129224cc0a484570836156c13186c700ee36dc31e863f1ace17cc2f08b85172a0a941bf83b3184536de4a485711a620a1c6d689469acf18f431f8d670b4936d6165838689d333b46d78283050a35b414381a910c61fdc4a489331582052422b863d0be616ac3038cfb170a25ac27482a500460bcc18e4db39b5e36cc67689671aca25a46ce4db381a236726d8c42f12cd34ae69588629b5f36342038dae9b33154c25f8d988eff09743bf4daf93ca33b454f83ff1b5709bc3554da984de19f26d3c25d0ef5366e1438c2499db0244676894f080e2492676cda71a5e36a44a98dab10da369c068825305060a1447f88b7050e0a4c0d4813b027a103447a8c771b360be41fe8bfb082a0ccc19b8cff1a0a33b26d6c56518492aae2b38aaa9b57369c4f28d2e9b53101c6d3c9211b4e24846d48849125e034420488e304a622841418285050e0a4c0d4813b027a31dc5bf82f907fa2fec2a58415048a0ccc67f84a50a0a24aa6d4c9e51b4d21961328864908309944204da399e621b263dc26518f5368663987c89b3f309c43f4cd999b220e26ceccbd10c536665a98bf69b0707245c84a6384b6298a64dcc9b172113062608bf69aff09943dd4bf78ad6297c5ca4b9d8446015c03080ec8bd32e7430945b1897a08345fb8b9486db115c1ad85e90be216c45c2836d04710c6622b863d0c8217cc2d586070af22e140eb84e30632149a6b6c3611715359e1ac846e8eb7051c3ad45f5845215842fa4d3589fe27a2689ca83172933fe5c88abd0ae5089e11384e49973050411f4ca5841a12f42924c7f89762fe218cc023054a0bcc18c4c5189fa2e42618c4071a791fc620c87f0983f307c5c8c45709c91bc606886f107f52e2e0688b1307fa359452241d58292028c0ea8b818b5e17ea48ac40707fe24525b9c40707fe20f218cc33b06312dc6091806496cf12b45b64ab181a22e4228bc03f086d0246048851713cb03444f245c98af21722547c26d0ef1298e54f86d493cf0bcc55846c9953e1b2248bc5250c2a279c30945178a2e2a3c2bb891714c624845af84d304da1e6a531c9170aee145c200894316be134c13687a4922f2a3c69a84070aee145c54783ff123a2d7c1e784a7099a2e64531891696bf117c0ad847a95e30bcc152831694c718a431389e78c0e29646b849e591fe08ea4dec41b18a9269e48d820b0fd1259e1428b5f0505244e105852491d317ac30948db8c2a13fc29248d98c2a184c3038a590ada15cc29e8b728b8f1854309860714b22c8c5b885c68d5b1024203882881230244547851701a21ab23b0c32f06051ab667f82848b0335a45c08c6888fb116c23e41db91d2076a28bc5170122311c5478c108a2f02446b6443f81d603bc02a8036886b02342c041db83b610241ff88d883b7236c20189128263116c5be40a784ba09b43b040a588be055423f40a1878622da048c0910142117c47f847a814304c42bb8b6701220a0c23980a1170e0d8c217854f0ace2d7c14240a18aee134c0988a8f014a159c05040a58aee134c0988091151e0a14052813b15560282052c0811b0502462bb80d1019a02440528517086a011419483371a360c6c29d815503b50296098809101a22a3c0528d770a92159c23d8155014102962bb8a8f061604c45b3809118de0334068854d08f60a040528155026a029c18d8349069e011c14880a0878f0f1c43683c310910f1e1e783a5879220fa1d1c3c9112d029e2a58577005a0c5430d8af10a761814127839f05c9029609880910a9a11ec2a580d1151e0e4c0aa8135049e02860508d2918fd0286132809d84a635fa048c1310aee2d9c54784730a66134c04885170636039c072861b0142153c1ca856707460314342809d013102861ce838f14c6028404e83a48143034404c89a704ca0e5a048c57709a614cc547830b0636186c07280e701220ecc06283a50142029c0528966874b0f1c356839784c219da048c57709a604c45b38533151e0c2c18d861b01ca039c016852b08ee11cc0668091171635dc2b38281037a091c1cb83a5018a026434240918c36039407380d118a20314048839f013210fc4d3c68f07fe1a4221fccef134e08dc4de89e7087e2792342cd870d09024606683af1862)) (q (ReplayFast.packedGroup 6 0x3444b48283050a2a444a0842516fd36664318403107127662748b331156276454c8c2293b336644ec8b771846366e03b80be93b327640754d998122049461148ab812215d44554c918ab224ea5cecbd70d352d764b48b5d07f922ae04888ab09d20f741eb82830502033409d809304922e7261bc03d00760a6a455c4e901222ccc2258445089a25a45ce8c371b3603c44558dad012203c445589691b3122ae048829105260f5c016804711561cec1be851506260b0419c48ab852202444b4828707ae0dc418b82f311f6316c6828c9111560c626cdc09109d211144b48d011b3636b64a484031205366e2748091166636661ee8d0b0d8f098c36384030d4d2dce5b9814908061fda61bc969050e02441eb828501d604f40d483730a9e1cec2a889930a2a30dc6484d0b91021f2467888629a030dcc1bb80e7176930de60f84fd0a0a25825cec4e901222ccc1ee8c2293c705240a3875e92d725ac2f8809f127d276603b8c2289c327644f184e113d12dce3f2814910712d9622b84e2966736342744b13895a258204fc55b013d269e3fb85ad129525ae25d84fd172a2a0c2b948ab9a821ffc49d88ab12c12006200840d11191b16200840d11d916a60fb829a89d316a427446c384ca20f22d4c575012113a62d486c309d21b14470826508022182362c4e90b521b0c362880112370994200885e900312e461586f1853a2e0a362c6c51a8513a636185a901a223fc14182851a020a1c0de81a90276008c5ce86f1123618a427485ab10fa25ac400491b8aa62e645b284a704ca06843ba46f1812216a436180d105060a1c142891b037a12e45cc86290c4e176452c8aa7082a2c4c5fd86f106b20be458680eb00d22cca48dcd4311c212e461548e184ca211a361c5a913ca1b0a3f4c91b08062382362c4b9173218bc2bc86290c0e115c61b84fd0a4a138c1f489a68d871fa420086c3153e1b12361c40116e62a7c3614b7389fa12e455a8b99050e18a45b982808d8b09bc36247e98fd21fb654f826f0d5d1fa622b8d990fd21fb425c8c3709fa2e641f48d0a9b332a7c6c884b91b2f082c5c1c4fd17062e626c8c26f0d61361e2008cbc987313f46048a8319012e1e27d8c388b63108c5c345a98b6216a262bc80502922202364c5f318ad16c63648b510b62360e20089488b6302442ba8b510d9235843648b510b6235f62008b510d92218c4a58149041613f463fc2ad18fd35d62288429060e0c6a680cd01012116c62d88d6188021fda2d8c401129613f42d88d518f4e33fe0a9823a922b10046b088b11296157448a4b518d9224bc48e87ef012233c45a84cf384c62122678c4bb041613f42e38524984f171c29145b1828a16c22d4c5a9078a02442ba8c2719e210344814cf181a20a140d48283050e309c378841519fe13f4676c40d1209309e1e2892f1222156c04880d105060a1414381a9183e13f45a8c57512612bfe31f8570928303346b245db8ab631dc2b645a98b5224bc200894901a20a0c14281bd09820a4c61388c314c621fa2d4c0910aea16a42ed893588020c663fb89331296082c2ad84fd126a218c0a483190ade0a1c14081a916a22e4249ac9330ab61fdc48a82871ac20a0c1408a9f019a04ec6c8491589fa082c2b78b530631176e2d4809101a20a0c14281a903f61304213811f16262fec075835905e601a457f86090bb62cca46cc55b0aba22a22d4c9110fde24c42ad820b03a6247420e876d0282052411d884883a702440688283050a06a40fd84c1084e047c5fd80ed05e6008c57f85a903a5171e27e88d907d2171a455c4bb09fa156c20e835d0ada236431e89350a4a181c6c146c1807e10e2260c09101a22a4402382f9084a2fea1e2c3c50802100c47143c5923a1034478430b869a0d1c023409181220c2c1e2894f10ca363418583c50122253c432830b078a024448f840113ca25021e2c4c1061602441e283ff115633c454c826f0d8122ae1858091122a1b2606883630d910f16260830b012222ac1e28cf11b1a303e1328d50878b101c1858091078a245448580d11716154c20d8283050a0d642a58287027615c431f85e10712021c12748ab89820c2c04888131b1a024418584c104ba22aa1e2c3c50776242a455c4071131204e132881289830c2c0488ced19e2356a216c40111550e9625d895486170e941858c0f085a13025cfc54d1ad513061d2830b09822e7c54c8bcf84c61b2a5cfc30b098233c44a183a50ff6052449b8cf319d2156c5cf83b3077e1b2c03b837b06fe152c1528b850be229646cd8570973f0c2c2608cf112860e9449b835d0ff633cc674855b029224d42b88d31050e36b44a849358c7a18fc2f985e1172a36d45c247c185020a0c09d80cd179d1db627e820b063215b2260cced085b09941d2c30b074a10b46c68868885b0c2c21683a5173e13046838a991b251306216830b074a33c442c87c1173e154c260876d18be09bc3488a99109a107425f8b99126a189c0bb8565013e21346b3c35f0e75027e2ef8a5906ba10741c48571010e027a678c36101a235b4364c97b0ace35d2216cd8d074b0c2c1d28869173e09bc36443a58616359c5cf83a51ace0c2c41f8b9f18be34a41858d67173e1f042a984c10eda03442168283050a2e2c143816f035204f42a584e919e22e6443384a71ad5359e6b38b9f0616) (ReplayFast.packedGroup 6 0x212235ac28d0d630a2c4434191819e0ff20c7c28b04ee2b1c2b94185848202720c1c1830322063c0c289708d5f154c46c4681824631e22d6c0b101d5138622e84e10a5b056423d44e188ba13d419885ad03be14b427045ad8b5a11dc34082f70aed1a0622e84f506621a04295851a8d0316b428585768b8f0a2c60b45ad88ba13d4198857502b213860f1847b03be00ac0fc8c1d14e50276053809c863306ec5a2845d037613c427a833106320c0204ec09d19750f56440820d0eed0c660dd81d3806205640f140a784ca029a093c4fd1515038e04885750132074c18c80e31b1a09941ea40e381320ecc270831903a6038c6c6893d12c612ec43f83bf0daa01dc1bf82a51006052409385ac863302641d984e103a6038c35a83191b1a171c1de86c28633115c04c83b309c2074c07186b50d021fcc18c88050ab612ec20e84fd184e15b416d8bcd0c79038e35a80e30121171e2e382650d570ef442a45c784ca171c1de884a8d03024404c83b303a6138435a868101c72e5c1af856712f6033407380e30d8e0a4461246818d02024404c83b303a6138435a86ab0632342c49f8149077e107436b8077024a0dec1bf80f101d60a9418a80cd170a11442f88439052e296419b8d311a0a2582355c0990766138435a8cf106311a066c681d38132074c34083c90fda350a340c0990766138435a891503a7138404c83b30d6a074c35586af079a1a041d986b508022b52340ca9f08021a02357cd7f153e36a2355c3b307921ad43588a9f1b222a7c35a85c71b55074e270809907661ad40e98d610fdd074e355809909c21abc6be81d28d572d440e9c0990766138435a86ab03a6245448d8d4283a7026427086ab07661ad40e986bb1afe0edc361c2650f791aee3588401076e099442546b18d86171c47041d3813213841d986b503a60c6420087ee83a713840e980988d570ecc35a8a9f0d5e1f9c355890d076e0f3435d41d387661ac40e989350d6b024406888ab15220a1414183471a451ac654f89e50d5e1aae35583b7079a1ad42e386bc8d571aac2e3890f07821ac22e3c20b09fa171c62e46ab8d560f0448341d392621db410581d3063124566c1892e8edb212449889110292156c20e876c9157034414288ab037a1302357c3b313ca024454f83cb0ace08ec11e8c2511fe0a4c14880e301ce1b1a33dc4510b1b29ec18d44e1812215d404c858d0cf6363427043d5877a0f5459644e181220ecc27086848cf719ec2c680990cfb0f2463e467b953e1abc2c680990cfa0f3433d467d8f9a096c33e46af8122163404c89150b622a7c4a083c907aa1aba4a0c3c907aa1ac467886aa922b2a7c354c3bd07920f5435447e78fce0edc1e6867e8fcf1f9c1e0867c921b24341e086ae8f830f241de890c8b1b02642c68da11b3e1f044a08d0b197a094c67888c48f830ecc048896b122a113c3e0496b92d6361c661496b90c61004424491581a2259c455c0911aca047c228458d813236344558b510b1a200c4028c390fa116362c680991b1a22ac5a880910b6224524b4c563093922ae54f83ca8f83024406880ed088e0c445fd43cb91560f2c3e048ab92220efc35947c1876a1afa2c6ca63118513a609b8280813302442ba896b0131138654c8077024a366c1f7cb7701d502664558099166613a44b483ef0b1a1f0427043ef928212fc3e0887d0f8e217c1058b990c5e189c2bc8c5d09fe21dc2b283ef166a214c136809f02de1dca3e0c4bf08ae1f044c9837e8f83115c25f87c106be0de44c9c2a519b91f0603b84bf173218a42f98bc3054a1f041bc496981322ccc60188ab01322ccc27484bf173218a42f98bc3054a0dfc03b868491570264132896909d202441ee83d701322ccc4558c71097e2e6431485f317860a941be87c18a961f04143826f18561a624b4c4e901322ccc1b989690b1a22ac13284bf173218a431385f30c0e296427084571ae21cec5df883292d325a44b5c265013125a604c84e901220f5c455894106e62ccc25f8b990c4e29644b4887d10be214c39d841d18aa21da4b4c099012213a459984bf11560dcc6808283050e1cec65348ab89d202441ee809916661a161378684813302442ba809889c320d4201885e813322ac59984e90122276404c8b9706be16c42b3897b0de6033407180e7150214544f7828105221b1c18284e1100621fc4b1895f029234d2270c4e116e63662363c30b1ae9026627480990b1a36b427480990b1a2ccc4558d9916e61b1c1bf82a5170a17544d384030fca16b448246c796660264274858d1b3201dc363458d81220d840688b5c81332ccc45584e90132200c43f89630292098c36a807706fe16b425d82a5024f1754051409989d227644a088ab01220c6404c8077024a0dec1bf80eb01e2152c1528315019a00b4228841508720a5c19b80451a0a088c26a82e5003205bc12581a1050e05044b58b84813313a44a083191156049c2c680eb01e20334570809301321b5c67886828b1b049c04884e913b225044558969019a039c0498b57061611442c6831a92d302441418285152203b4149829102762dfc049830b1a1e11441998ae11951049e04884e913b222ac093811f012625a41bd854b0f82093c00b8291061605ec1608ca892d3024408f812701c60a0c142829102760c2c1278d0f002e264c65449418122)))) (q (q (ReplayFast.packedGroup 6 0x15c455087ec872b15d41ca8090878715d41e146c180761b024bcc75f04c21f223b1c55b19210f0e3b18a65078524d622e84f10a5611e23b1ca650ec51fc654f86d48ec701543b1839588ba11fc23c813707291d8e02a82f70ec507d60fa83968ecf29141fe4763989e07d43ed451d8402147239bc13709e9180612c85358f42101c3d444738ef6101c3c043e58c0209221cac52b09e10e464bc8a0f059a284a165c2cb13150dd63b083fc8653033c1fc41f584ca0e5413687730a0a1dc2086c28b118d01560fa82af00aa15d41948091006e117401d803f06ea0c04086437581a20d841fc8a0912cd0ca60ac8d1b00aa11dc29a821f836e077a0fac0550aea26ac0488b4d021b2c842958246811f0334149811d0116043202ac57500aa116c2668cd103ea023c305821f055e00dc01d803f00ae14ec0ad85071af624d406d843f06ea0e4210fc05519a2056c047860b00aa13346688135056200b4194821f0a76143404e856504962b8c127432999a204d422d84cd008a143c39b8969057907d602a84cd03ea0abc1bb837107ca182c01b803b007e015c29d85071af610fc06d8d7306522c3a1f2c1f506e2015422d8cd102c60e465be809c83eb01541ef856308b61334668813515020e44250408f80aa056466840558aea11cc5af8473011e071c305861b03ea0abc01b803f00ae0afc29d84f917ba117412382e5038e00dc01f8bdb0726015c02a83b306ee10fc1f9809d189e2f243b38395922a1d8c1458ab483eb11cc04781c70c16186c1f28057043e01140fa81f7057e0e521f2c08f038e11cc305861b0a76188c04e8d1b026a0f9417244738a6a11dc11d857508e6023c0e387f1169a0c4c01b803f1af62f6c04e8361038e00dc1c98055007e00ec2538bc90a9e10dc2a883f9018e039c5a5852b076613c40d48c4f12fe1d9e3b3841b0d8525fe2b586290b7a2c6c3b147f1813a11cc04781c70fba0abc01b803b007e01541c98a0917922c3c62780db153a0e5c1328c750ecd1ade1e786b68fbb313c3e987db880e1aea3ebc2610f451f4e20386c784ca323a30fc28b11910f961ef8aab07c90e4e01e803b0531061641381ad10fd023e0c2860b011e015c01b821f055e01140fa81f7072615d45af82bf0c360e56172861f01390e3e1c783951501187e1ef843507c90e4e29a808e867f09943ac408f811e0614532861b08be11ec09a81830eb209943af424788ba31b427a408f830a0a942398477011e2d341898037007a00ec01f805516060a646bd8bdb013a2f242ba8361094e10dc1fc80c701ce0dec29583b309e206a41238b990ece1fcc20d87fa848f18a431785bd0ba22c6c3ed87d90fae0cfc3e9408f88ee08ec4ec89e508ee11cc0c287f1165615d4253852b189e0274305861b0c3e023c16083df1212265420d89c90fe5023e57b856715aa153c20c813f02f20e4c04783af16722ab415f408f873e023c123439387660e4c4fb8b390aa62e641438a5a8c3f027420a8a6307be2424551861f0d8e27a450e81870ebd187e3ee828b13be28944bf89ff0316187a531c5670a9e0e7459c824f02162b123f8c473030a00dc01e803b007e015414c8575013a313c1588a091792298c49a87f094c700dc01d837706e210fc1fb80da94132f2421b47f18fe21d9a3eec7db0a0a1f721ccc3990726153a4fbcc310ff527664f2847708e6061430d813b038a00f40208045006e0afc18a8b2b0aea08ec04e8c4f13b2152c2b3843707be24241fb87f1132927962958b2089c31384278418582b20612194c43106c210c41fe80cf086e0cdc194853a92e3039407380c48cef15b42b985590516234a0c2c03112e219dc5a68d7b060a0114021832f06c22c0c14c83f90aea031c07280e706f6117c23d853503be06a44f7855113ca0f8c2b3818493cb2a64627876708362724465893b127a141446c49c984ca356233bc575139219da49ac36107fa039c5a5467783be31bc4d5893508e6129c0ef813b04760e5c04e8c4f04ca0f3c5e489d905820f8c2a5837b01ce0ff42188c7516b219dc51b848513ed276612789e50495273e20d8932926b24d40ef89c98a6a346a49ac031126a06a44e48c6f056215d403b8a990a6608fc1608339082a10c41b083fd13de031c2a8827b0ec61e3c13088268ec70994136876284f70a2c2b88ac704f52726015861b135601dc4e4837b07ba26ac03b861b005627241bd8a990276273c1fb802b030a276407580bb0116036a4f2c1fb020e0a624ecc0b1177a09224e7c431128210da4e4c07706e206c4023811d018926ae01882b0934f235428288d29327313c20c841b18ea09944994971926a11744b5c1b909e12506067811d01d524d649a853103bd24d62958c6e92370d7420e8aa4878f09941e3491584da099425a877087870f1c13283c70d760f0c677490f811a0afc1d7490d80620c6a120c0750481241e132826f077a1a3246cc28b135609ea050c0a1114122ae09284508fdb156446046b199021ac42b747e78d1e107434642ed86820bb23b6c29d053e271a3b4c28b04ed1d9e3b3829d0542273a3b3ca09053e272236ac66904b51b1e13286d904da1d9c1db8768872f2e745eb83968ccf2f5c13686668cef2ad4145809a84b71b1c12c825b0ced1b1e350826b0f1119a6137825d04da19a2361c7a304c2215a35dc7a104c2) (q (ReplayFast.packedGroup 6 0x17a429141af89fe2e9a00fc01f035d2b7e1b08b9707ae108c57784910752114456f83a70e7629fa6e6c1c3027d08e611582389b9710545fa4cab941208ea636c135047516ce0a485f30b6632ac2364b9b88a614f45cd84f097fb34742a68b2e960b06b45824965854a3642247c28b15810e762c1816482d7080408580ed053203444b2816b0aea18ea0b5c201021603b414c80d117fa0cdc21c8c6d0a0e05ec2b38201066e093c1cd816b073a123a636c201021603b414c80d112ca0cdc2ba8c6c947b12b415d8a3c9b930d8417e8d589b47117468e81371b512e362af8b8d09152f6e68d82b495a72a0c5e143278852114419383ae95270ef415d8a931551054e03c8153047d170627285c104ed1476569851d05012b165628da290ab21544264b1389ea078c1988bda92af0e8458984bf096a255a589c3a1162625726e3c42706512c4e23383a1162535266d884bf1a9137162328d1c9b8706ec0f14a7186be281a24dcca913be29c424d4bd981162f6253cc50b14f137060bd8aaa8b93082c5a685c90a4936fe2a5824c9b7b0aec246498b930a0b744c54ba7895211545d34dbb90ee12bc43e4275818e09d41fe82f31a8136e61af8d349b6f0f6459a4db589f612c42914db3854a0bcc0444ba99aca077c27c8ba89b6312fc2384daf821610da6d6c1bb09e934ee23281c31a3b0bf427a4d119a22103c68e4d2f9a5e34ea02cc317063a0164019432382be307207bc32301ee161a6d5c5150a360cc427a459b85f62bea2bfc313006d0d4e1878352829f053c2cd857e9b53117423f404f80c6013a312cd050e75013e0fc86248023013c0084a2f88c22df228cc3370a31016e02d801889230c3c666448f8922123a4c8c02b01e126164c8898505a628ba4c8c2c7059a264203fc07f04791a9e353826304de20e2442c28d05162212353c6a704ca1a223b7c2650edd36860698282984b141c6124d9f880e102c370498785a60b1c4c3411386be044a6cdc1ad05122b1c6404d9982ee06921bbc3770569364625f85571b0f35245e14bf1897e2fc26c1c4fd0972154c2b58b830c0618ba688cd110e79110618f831b054a0bcc5d9443d887a11045454d7f836e0a026bec2f9084a0fda5b5c1bb16d600d60f180570069309e25d8c268afb129453e84ee8177186c05d40298afa00a26bdc4a509a921561a188549aeb297c5ff47d784ca1f5a2d0c5a108d535c6132884c80df1cf4037870c9adf015c07842518aca0942689cd1316c1359623084f08c07080c3014b81835a2e545c08a529ac30d846acc3fd15660fda6a1c15f08f534d615783789a470bf45fd4d0b820a35925c3c4b1170d34061af8567011a0eb263bc55b18ee15c2678c3dd06fd2c561af8b1497e32fc41e48d4899df13f42724cd7866e31b24efc46113bd330e1888b4e997b12a427f8559151532ee1a583169953141c57d4ca38a96092a648c4d31611323e0bb81a098fb0aac235416b8a3205ac28d4c7998f21ebc25d87b698f31324261895c8023000c0084c6d840214620c4c10304fe0352008c1890021317e01d804306a5316617983f68cc308b413c42c5865a0b1208ac117022a198260ec45b1839202612e82651011310e04680c2987313f43648b94984f0d041558ba78a462e9c2354afd95fa121a612c4610939308e2fe864093cf279c6514c1d899e11ea605cc1715062ffa5abc13b0341180e22b85f70c062d5c2364bd798b2138a5e6c8c104a621ea5e3c1c10366024207cc0f901a904f60e2813d09dd2ef622e84f0976f08ac13c4b9d8b7a09da5b9ca5918a92d7e27c8ab496bb15241274b57972205040d481de81bf156406f408980620c72005c00b01112d461ee837a969b082c1514b458082010c28c499789e204ec25242cb85b226141658996967308dc0c24b33855e11e202ac055165b134c5bc4a078aca05dc6b5405380a600da4e6c26518151db63b68a070542273258dc1ad0c692bde47a8c7d080e2b166b78c5e955b1a146114a9d88be0554531c16f027d296e04582988ec7154c3b14a4582160a621d1c565094102861d180a083eb0abc0fa452d88be14b24e7c5390635250e07c80da8fbb33a44e789428ccf0d245db40558fba36343ee8055148a0abc52d837d00ee0e5e333839694b70abc2a68c42948b15d45228c4f0812284a522c7650aea313a333c2650ccd1d96136826508121d923eeca650fb9289633884070cd51f762ba87dc9427335c41c4a0f9a5a218a504c135155527fe3e98c4e932b031c4ca49f7835a2c6a4f4c42316c5279603b8baa93bf141c27849d981a203b224fc13b093d26ae3f784070ff523d647a89210812238a47ac407081a23d24cac1a916351f2e146828b0f9525a61458278893f127c4b48a7c926b07cc0e245ad86c62f1a270c1f303f213c21cac10101250bde08180da83b7117466f40e5830a1f2202ac1db1b1a0154072839503eb05644bf40e58aea0392083c24f0496041c04940e583b6015417b8c4f01ca11fc2a6845d06fa01dc0fa40e580aa04dc49a8c4f03b6015417b81f500ee03920fac397079e07d2072c09d03b601541be837f0a960d7c1b083e3026a093c07285ac8787117427040e58c36039407380db06fa0dfc080835f01760f8a1d1c3cf0745076e1e1857500aa0e540ed897f88be11fa0edc03103b20a1406881da8fdb) (ReplayFast.packedGroup 6 0xa2c2c5404980922e3a037c4bb0ead01b61af8a6e80d701c4037806d00d62122038c6b30cca01c434d470984ca1c1a354ccbf0e191a8e41382630d451a665e7886c8d2f233c20587248d2729640c646779926220232ec2651061194e32e8d5704de1c32328c7af04c221d2318c265199d18ae4a88d3112a5161e57784230b0d18661b1858707ed176e4048cd88b0f0d8c5b18af50751151613786988a33306c43943cb879612be132869289330a2c5db43cb8da2098c43a40f9956603e4228438786ba10741c343b1851e2a821c4c26510b50e062548dce86a7156c690432585a2261a071c46701c502662338098864302ac03e42e187b23402080c10101b50b6e5f2867685932a9c3f642bf8d520f2a14bc43b186109ee25f87aa845f29f4533831a841f31ec6ce41ef86260aca0cac32506a504661f98a7a8223152c12741098212261416b82cf0592260a084c10902220b8416d8988822328a417389808213262c515400d80f236da005c00d10d221fc00581090836214c20c885f04ba205c1b1819503de21f41fb80e104de1a5c5e084bf099621c43b9805502223552084c87f0212083c429410990fe0e04084800b032a129c006886908120ffc12e883510be205c58781ab023229f44388a3d10ed065643f800d10d2065442983bb083608ba107c26f041d08be43f800b03de21f400688690c720a2c4128407081603841ff88450e122ac442f41ef8a3e00342bb403982ce00e20d5c2af162d04660068869080e211408bc3610e7504461b1856716c62bd459d83b109322df2084c845001a3432005c4150aa600344348297077230140068297070210c443485870ae2102c38486450b9618fc2f0862b0c7a16f425788251546165400582a3081220d40888249010e04241c484370a8a0cbc4b480c707f90446101813b175a1f1c103877302ee1462005c00d052e0e0421885870ae218fc2f084af1546165431585db001a21a408881190542045c14b838108620afc2c38571095e209455182430c7e178431e85bd0ca6031c082827b04f210dc2a2822f06420cdc1c4800b03de06ac5058dd10f8d176e006843107fa0cbc21b8109049a159428cc51910fd16561ac8c2d1b7d161e14584af104914665548876895f0034434840b080e1c246b68844857f0034434887d057e21fc61f825d102e319c3138a59158226f46e942bf801a0ee4434429790a606560ca820f8d2e003443484070816211454c8708832b09bc43f410f82f604fa07fc3431979003643f8c710aa6043c20a857510fa00344228195076637741ed862710a6363c52c835b0c7230fc07f8c55050e3184043820e832b0034422857510fa043c20a819510a630fc12e88170e7221dc6dd84ff1801065614b800d108a0edc1ad810f082a15d461f80ff04ba021c40b8d8f03290a5e0068845024a103c38440ff84ba205c61f857510fa043c20a85db18ee13fc6e9400d857e214c006812507ba146412e8817187e043c07f84150aea21f407d8b4b06f62b6c6318297008a0cdc312816f10ee328c2578299198e1f1a15fc25d102e30fc1ee810f08521ce415f8d008a33097440b8c3f021e10542ba887d1b1e0ef431c86d9050e13fc107c24902ee21da006c3dd0b0e030c043825d102e310c4298c3f04ba205c08784150aea21f410787c7095e21dc23181770aca1464253800c8a3312740d281f90a31083e2ba820f001b154c0878415001a0ef45cc86390c4e0a7c2ef896f05a60e322c3c9c7180616542c380ab07ba043c20a85751b1e06541de88530ace0d7c1d68739057d065631c8287053e1db4124819513a516562c380770e12043c212840510bd161e1ee810f082a15d443e8b4b172e0dec05f88530212025421c8297066e341443b8dbb09fe0ef436c458180ee0312290cba50ad5131e1ee8a96841f21f4263820f0ee5113653e8316841f21f46dd84b91bb5043e61f887f04de043c43f8697001a214c12e8619102e1ce443b400d8aea21f443f83bd0b0221dc0be825d001a05dc40b400d90fe09742a9857510fa194c6c783bd18ce18bc2bc85290a46081410782a1053a140431c8421001a1134227844b138111364df844d13e9043e43f85530aea21f46c78de110e209bc12e86190d2e205c43b873910a60ef4633862f021e2ad42bc811b853a3172087c57510fa0d1419e833b0a0614846f1869710fe154c2ba887d0876194432983bd18ce18e431884210b96161c2ca82a3021e046c228840f1ba9378e43b828718d631826f0cde1064621dc30cc57510fa13fc43f8d8f0aa6378c42983bd18ce3194317829d0c31378e43f825d102e09bc34b857510fa2c545948845050e0f246324de18aea21fc6c7855310fa1f1c105826f04ba1a5c40b8de110ee13fc29286170c2618ac52c8c67182e0ef41438b2910a5378622d84cf02ee159439c8d6a9bbf15bc1ab85269bbb15d443e83b318cd374e1438dd29bb70c8c4384dd9858228e26ebc3db075d37561ee88449ba731ac43b4dd1843230fa600c3c90db128ce22a84ad090d262e4c58a32945b0d8454044af841612bc27f8ab718a916de23685b70471271e1328a2c8af7300412982651189007600e89610a0a258a00ec4fd09fe257a004c01d001201242bd44498892271a6e7c45518aa308c16f46c989fa1b245e141fd89ea13bc0fe851a974f))) (q (q (ReplayFast.packedGroup 6 0x1a766a384bf00b61a7454f8c6e973b2e7431e4d478aea016c25f825d1a331c6c20588b2924737946a38d1900b6132c262892302c21e1e12e87869bcb351c02d84c50af5248e4918d189a8f34646688d471bc9379e44a84031111379602d8cf702c2132c6d34dd7881e101c3724d479a3215d402a805b04ba304a69ec2651019304e2078c129a33016c68c84bf098a3232485c3bd0792242a68cc4bf04ba016c44c84071a311a7612e826f0d3934662ba88b29a2b10044564c6f897e016c40947f580a603c214bc2971a7a10043fa46818d0203c262cc45b1ad52f4e68a8d190df92e4e0468dd6960b131c6a944e7835a2c145e984e6940f116c5034b1794b20d4a23acd3114da1c9a02dc47500b529b620a8c588dbf100420688ee89d71e4420886e0857b103436f405b80b60af42754a13815604423d8c4f1052236aa275c4cb098a12d43d842bd9bca0af42b284a7142605ec2754a1394260af422d8b7d026a0e7c0884a13857a248e22d8b928d170994345405b8aea016a475c405082223aa345c26f0d15245604582930491196e136865a80b7016c23ac47505791db61328d4688eb129c5bc405b924611d402d8a951246245202dc2bd00b60154395447584de132c25a8674825f1524509405b80b60af42538b79057a37ac0ad839680b70af42538b79057a2c5c4918de7058237a448483df00aa129c6f584751bda022c0ad808318de04bc536801900b629dc29d8bdd1a3a0d942c8876c825f0f7c25380c5025e28ac1724ded9bd6056c0608de9010537ae2538d1a8183030402d80be9427284c1274de9894e06aa1ecc3d91b71379e15e84a714262aaa58bc2bd094e2c5a491c9231bcb0af422d8565094e378a491c2bd19a2159425389229bc705ec6b54923826204d41d1824e8d9f099442142bd8d9e15d415e46cd8a2e21a215ec4b5097e0af413786cd12462a544374923897e0af44914b5984ca2d624a6c26510a10e561ca8248924725342038922865f2fd41978d60923f103448f413d827a13ca3c9c407081a1e4a3adc75b0ed5145e01d85169bc30d842a74ddd8162093a6edc08b04912ba61488293008d024e049824e857b2ba46ed86cf0a1a0af40bd84a71b7d376e0bd8565094e1276231849c886f10dc08283fc9bab006405e4dd1856a0c5a574c17b15d22aac136826f097e19ca090c12101852ba66e887391ba90f361598ae8874715341cf83a287830f3434583c110750f361db83cd0d19375667f84bf095d374e1798b0e9ba3129c6ce4d15881e34522c0c1250b011b3e25f86ce9b9f09944354dbf88c60e8a6ddc08707152376204840711b9213e132884e8e0b099438246cf898a129c012895702ee09bc3678aab1b3b118c503487384ca21ca6c7c157047521be132886e86970d2c6bdc2b517c132ee17e8cba9ae70f5c574496f884625ba6b6c03101d92bfe20a8afe9aaf2d2456f4d4980f22eaa4a1ccd90062250a301c4fd0c05348609280eb020202fa686c5110a26011a682c12501e203ac30d810101792e462f885ed172134061af8d7299fb084410b8046825f00f4097412b807e010c0954943969603be4a180ee99bb055c11f4ab185fa2ac266cc2b306fd333e0ef81e300ae08922cbc1a30b2e0682538c54d14e132fe2a68c2e81fb040c07e4c7d88ca2c2a63cca7d094931d60a08b9498e303541fd4c6180ea2dba4cbc461132d30c601881e28c0715e43018524985b00c407741c1965e034c17e8a8d069e28ac53c81c109e5306e59782fd04fe18b260ac1c30501303627080570445302e15a8a8c8c7718ec13f8b2e95b30cdc56c463b85fa347427984610c75300e58c8d230a9a300a602c0d114dd300e17e8d1d03120fea600cd3b05652fce232854e97d309940054be58056261a5e0c54309c9250e4a180f0843700c40f18b550426086c5b780ef182a0d2448682f9036e250a5d2c06103e608923aecc67098a2fca031c0630eb92e1e22c8b86971f115466e4b89835a326a52fca5f09452cee27d891296030d6c1b74adb89f2244a50ec455057611ac5b482de936726cc50c838514392ace27d8522954f2f8c2a68b1894f71154254846a94df070c14244b794de12dc261895894df1ebc25687b294c700745134a3d832635ea192c2ab1a910b8e1718325131928ae1a4834f008d28a615d8a409427117c09a847a930b18c450948598976235a3d6cc75130a2162012cc79097e009426587ac94171b0422847a38e8e107439f4207840e0834402477d8efa097412c87a28efb1df413688a893eb09b43bd478393ea22f4136878293eb097412c87ae938f271c12c826d0e45271e36e825d0dd51d7e3db820b0ebd270634d81fc937f36b41988b0a80cb004c0948064937b262c2a2c2650a89262e36b826311012626132886692d711944b54987837607824c2c41d1099260e6348b011b2926060708b0e8ee71dcc099496f86c60eaa4b4c149181521fe67e840f081a1cd243ec7fd100a302c3ff487185fe21c243bc967052921c621283fa90d300cc18d485f895a115463e485b837211945314853837204fa422c2fd15f520d669a854d165520c627c8be2904b06e4232813e902f0ecc05f47ed88ca2f223e3c33106011eae0da84f2875b159c1d646a381361a8a3b9cb8917d11a6e2898afa875b0eb46df81ff0221162e60686f880e3) (ReplayFast.packedGroup 6 0x28448f80bb07b602f4092836b00ea058407880eb0c3625c21b5c24102ba095c67b857b09fa0f243788ab4862313f428288be848315d405040bb848202ec188840f19fe271a188c241017a057412e8aaf13e902ee12080bd0142247c092807502c203ac0788b77017509060ae825d048233dc207858a8483057405e80a104ba247c12b8125013a34f467b8557076e0d6c200856b18f618a431785750bb217f42bc857b114a097c22d8323099e11e4152836f00d213b444d87ca82bb02f4050825d123e054c0ae86111a921b720aec91f04ba02f4050815302ba0f6446f8d7282bb247c05080bd02a60f7412e85890b1610442ed415395322f3205ec0a104ba247c275815302ba0f6c05e88990f0a1034207842315de224438d88ab024a01d418880f0817b0284275891f02ba09740a98257017a1c4c2ba8aef05e6363c120840f0e421bbc1058bb306d62e0a120c91f04ba0284275815304da22ca05ec3db024a01d40788241017a038c6a38d20848304941ed83ef0ef6108c5778ccd08a1057648f825d014213ac0a9824102ba2264207871a82bb057412b891f04ba02842758153048215d438a840f105e1bbc6cb87208e2b097448f80a109d6054c2ba815d04ae227c3e684fd12262d4c30a415d923e097405084eb02a609041368ba502ba103c417871482bb13ac48f825d0142054c0ae47159b061c82120c91f04ba0284275815304ae049403a8241114e1e1440c855709da15ac2ba862711762964442424189d6028448f8257111609020a9c3dd1a92223c03c837f054a054c45689651146101438a4153911e054a275c8130142097448f825708ae13ac1ed874519ee10042078c7b0b16108c577857511560bcc2bd833b09fa2f5a3bdc8011bcd1d1654c8d730b16104420288091aae31ea275c0a104ba247c69e855716ae0f74275858b080a31ec45c8b5a8483049403a824101d605045bb881717ed13ae1ee8a9900ee34f445c837e8143097448f84eb01421d1434f8a9f0e311d163088b7902aa0272388c7cd080e1f3a050c25d123e1c443bd874501411dee388825d0ef62954203826d19fe1e0252ac26d1a991dee388825d123e095c006807911162a7c68c8cb917ed1d160068a548e23097448f8719158a204c20583ff0b1631ec54c80771a7a22e45a0415d82ba1dea275c25d0e221d142758b031b032b1420488089a9b0974459ccff0ef5222e2ab8cff0ef91c4612e891f04ae1d142758a9900ee222c2ab871116962d041d982a51b0e22ca388cd811a991b1636287109b230a3c60b4d8b882a22aa4c1c3c91305338e6ab8d729323048c4c84b5797e233da274c09d047f057c10c8ce309a62d5a05ec3db024a01d407880eb00a602f46a38101047e00dc61b84e89a8f0f6c5778423198622aa630c0550aed0fbe0928c6082a701e409283ef02a5207e1e483bd1075162669a81f5179a0abc1b0858906fd1f8e20687e28b13162465046fb8df6100c380481d903a101c40f4d3f8e1610144304c8d80ee323268ac2a51681338627e8ba0814b0abc05244b588b212d25a9c5f316a62e5266ec4570b4118460ad8b788b13162430885a7187932360db8c6f99660a12609c21902a2087a0a9c12507ba054c6c58dd4980f04945b78be787ba33625e6c12500ee0f746d24b3f80ea2cfa581c15b16050dd61b0837517e92e962ba869e923f247c334448197ce120248ccb55174a30c2479cb410ed5237e56f86dc8f971f2c6154717868623ca388c8df0806246236ec6dd0e22100c38b4b87836e2f7a5bcc45f16552cce22a8ce08ee7116c3b9458180f6337225bc3dd0b0109ee13d84b680db0f5c03643878ab60e1a589c1f714e92a4e58984f0896b12d45494965877a3642491c25f179922962af8b869117222c20488a484d3133c134491f99fe1a12477c34114ad20b6202882c91db05042a98bf688fb133c23e4885910a2d82444c54b197d05d60ba8211033d1cc64448730865f3584181804301aa0cba46ec211034122e61de8964912b0f2444f47138e26103c20087168e2722542028712915b1c6c20288ac9167224420488b2913b0a2c615442d9a7e101c216489b89fa244a44bc71f081e2272444c405082223b20b8c17111111e4e27e83528f231e4c3cd84090f21210e43384071085223e03c8b96911b03444b34889836e04fa417c713076e1c52414c8290dfa103437d4829881e1044414481991320edc45341038206181240ac0d31a160fea3c3c0d307f91e1668a88988ef3237448f88f28e3b226c207871c8d5b1ab441f840d105d1d163a2888f081a225a3a2c409080e222238cccf7080e2b12275c4eb08161044447469f9826225c20587128d3b104460344eb8e22102438c42bd89d6103c15e44cb9bae367c3cd4257894e1a7c5bc84b50996095c02d869c8d3f12d425f825700b6097445c469d84ba1e1212fc2651029095e262869d0ef21a7c265825704bd1cce3c3873308061d123c3c411080a23ba12bcaaf04ad1a7e491805b098a1a74265825f02a615ea134c45b1665097e02d878682c305841204257898a016c134825704bd09a640c82690d3d1de625f869d098a016c646469d8aea1a7236ec411080a223234ec69d1246129c22d8b3319a20154265805b18de058412e86dd08221de2637c25d00b61a7402a8c6f08162b12637c2650df1)) (q (ReplayFast.packedGroup 6 0x28611d80bb0e661ee44148801017608ec07787330f721d0c1ee82570ad618a430381bf01422eac1ba816f1b1206a40db81bd04fe09240438321033e088c4cf841504ca002c37f85210a8226b427241bf8a2a30fc26d8a4f04ca26b2077c733100202ec11d8b0908ba136c0b786bd0f9e22540df8301008603bc5888ca304920c845a841bf8e6602ec584880109b605bc44a81bf047611743e787b904ae0d8445f8249010e2bd45fa8415103e20a613283bd0dfd207e3a1856b0c4e29642ef82650dfe0e344d282bb10451bfe41584110dfd200611d8c88887b099421e431184ca0c423dcc2eb08f51af60b788528d4b1ee441b88a7106519fe35e867f11de1a923e7c16f1b991e5e1e4868a878309941e047438aae15544a6474187922002399c23b0e6309944144691881a18c2342c6c7076e27221cfc57509b504be26d812e814302843994251899e323a0e2c565157604ec0e28a6113de01143128251073e32fa23dc07d172d097e05b87ce825f04bc23d41db887a2a641e78690817702ec11d8d808177097c05d825f04761a140a981da8cfb218420188368b130ef43cb44b5985631943a840a18cfa1cc425a858909f6028233ec41108061d743a084fb0e8510f61e78d0684bf08ec04e8075183a32446d4843d055e097c22e823b1496161e17e8be31b5a07f419b804318e115a60dd8a92805300a4024443d80ea00d412f443384ca207a12fc075161208ec12f84cf0139097e03a8b0904be134c11d80a684bf08ec522867d0aa629141d9823b00ea2c2422e82571656136c12f857b09fe15a4219843d158915a640485691bc2100c10744338c462e5c2198301008a00fc214871f075e0c8444144338b0e10cc6e6432b85fa0cac5f14a4b99ee10041074a458476095c5cc862714b218bc2bc825f0af6289e27f836b031905e609d8179199d2836228833916190f0e0dc83c281ab2bd456480d494172b7407849fd82f637324fac17b021e343c65189e781162c4235bca7d0d6d27561368da68ce709b4339475f83722a4a103c2070ebd14862ab85208afb11842be48f185f6011a3f0cb9117291d1e20484070fc11cbe12c88c08df71bec3a384030e691bee20888f082c30584202840f0f310e465a8854d0e5d00de01b843e85bb0e4416e86fa93870c2c18d4997880225124bbc1bb18dd25d637b840b0ff525c631b831a92df1d3c205894e92db325457380ec8e2f0d0438b49298eae104448243f99ab20c0c3b0804301aa0fe2493c911057624aa48fc8fd08221d3a478c40511e12476247893c910704ec2328882905f20bc4ad48839106067a475c4ad12a100d60dc8034821302b40844395872a0a0a472c2871569237e53c84f08e572a7c39542458d8210e41228dda917f325452283f8917705bc55548b985662d0235cc45508da17dc317856b0aaa155c13786b88cbf09bc32f48b593ce2aca459c16709131154244432b83fa146c1958868915f0cdc0fe48ad855a128a453c4ff1225228e291815d8676057244fcabf051206a40638bfc91331d542058952886704ec219489788ca378244ac45d027d224620a84f9154d10ce0b68cea82e3118c0b842e791ce103448842d785ce0b5c52584331481188e53f862309dd223e22b8c269117182c22780f0910b0dec59a854b173d220e27082228e6f118439b482f91a206b43fe46cd8c6e1b32154c0750a2a1ad415440ef808a00fc38f82230276067a01bc03701dd0b3614e829f12da271416689c2839b27f44ee81cd133900de01b803b01b520b64988401129520660228c9c902f11542438b6908d91b7e49786df1191200649489268fd3308c60b451b807a00fc28d47cf80a602e407841f983f2088a094c0130252030a3e6c40f0ead1f2e492840f0e9d1c4e12e87128f830ed4492478193aa0a8450f473d803a145426a8957144d00d601a81de855313544ab8a62851b1e04154892480e301c4207828c8dbb1b7448e84050e790a36145828d11051e165b38b8512bd0aa615482ad11f91e0615582ad11c51c6e53c871a8ef7254420d893a8ecf0ad418f46658cca102c3654745808200ec111466392a6106c49e465f8cbe103c20086628ddf1d9c1fc43cd920210443a942d987ae0f3216ac20115c50b2e16582d905aa1bba180c30103f90b7616e82d31419044e23081128e5f136c23d4729805a343224fc5071952127c4ef46b78a0e265a1e8c6b707a11c8653e833509ed1c7e6d584f08e3b29f42498b208e37119427847158f8224f41da892e8e031d54207892e8127159404946fd97622e5237dc975058e25da377c2d917dd1b8e49f841d12951b8627e8ba687a31b841e883b90d7d1b8636583bf126d1b7e0d687ee8dbb103c20087468d13159c1ed808d12dd173636f87e888bf117c5e4458991ca101439444eb806e2d3c50544b591d61cba1f7c68908061a3a1eccadf1ae50c4637d841110590906120870108021bf2120c40f080a20f20b0c6e308021b820aec5f30c0e2f0c5788b64817b01dc60340218826173401040a18aae12d203ac0bd04ba01d405d871f123e028444b84051a9222ba05ec25d00ea02ec38f840b116902ee48f8a9f014332b403ac25d04ae028405e815d0176090403a871315de0d8c1798d790aa60c440b086150c5218f45cc856f112a0dae14e852482c3181c393871c80eb) (ReplayFast.packedGroup 6 0x10cc0ce819b0062016c26a856502ee118c5cc86c50c522b242f98add16aa05d44488c7913852b7667f814115672e545f4419d8d5a15dc2998d7a833706740cd8b548d8b010448a808b12da0922356c03100ee282c0a8821a81fb209467f805b08ce2acc2b284d102ee2b7405e8433173218a42f980fd0b9a2f0c3568217155e2fa2356c05b02ee15942f98cff0d5a05040cf8013155e17345e18be88d5b11c42e6c2ad055633e207ec05b19fe119c05e8433173218bc2bc8041122a022c62f824902220a1c07e810b12da22fc45580b70d8a067c10185cd0a520d043568cf88d8b10cc5cc862714b218a42f9814103b22e542368b9b0d892b7655984d10aed2b6603b808b01fa09224c8c07713212ace23384d50aea2aca55fc08b049d2ace5598ab599fe1482559c82508ce135410c8575156605bc67f843d00ee1d0c02d8be917ee361c0a082a5033e0f0c1bf80b302212ace295896a955f34342be482599fe016c4128907155e13440bb854501de2e64314862f0c4e15e452c88a30237046c5f448a389fa228a08dc5530aca15f427c811b0add2abe23384d50aea33fc4128a618ca6102c1804825904a2acc0bb8aaf14c22ad40bb856508c62a6c6354ab599fe090455f8467156a0c2c17c8dd0959315f4289851115692afe02089150116092408888bf04812ad6185804719fa00bc03248e591ca31aa559c46709aa15d4557ccff14c62096412817182ee1594231815118d62a6c0b8829901162a4a54dc045040230ba549c1771a1d2a3e0a88310904b119c26a857508ce135467f8743087a09940b7805b19fe08640a8819f104a002c6c382a50e062d6c05b8b40951b35f4023424184ca0902531c26517a5298667f87309497152c2a48379027e0a940d48c9a948b05bc083439d80622d546c7839c93fb11842838882823f33fc48682fb147a047c4fe4a3d81022dba506c151129927f65868cfd13ab06d45d6462d826e18b2277c31b09de13d40168bec8e271c4c2138d0c93830bf42128427063600b402389ad88ca27024bfc465110618cc60a48af915e13ba4a6c1b9186102e605b80b916dd203e598854d101d23c66948c1082bb13f45b086e102ba18f244acb990c5e15e42fe86290be6154c22a84a31ad213fc163848691232d140278c5b1219220e0e184f0908f13c42778bc711e1203e17e8be31a46034440a8ad88e270bf45f187131a1a07f2389c2fd019e0fea038c4bf00e11a766ba8bca80e31a7467f8669152a01c4389469d84ba01c4132880e83030904133816080e31a740388d3b00e9037e0c080de8e171c2c207884680e31a7403a8dc900e233fc4e3840f13a901c603a869d19ee101c5628b4910020edc038886b956a224431c46e5913e2f8c2e184f90dc91eae17e836315f22b5c58c810510d60c6c017804714f21eaa435c52f0f5628aa3dfc7bb08021efa429cc010381203e37c8405101d20de6008a8c90570bcc692482985fa36b4583854d1835207e4308401108d1a7640f869d19fe0974547481f8d3a33fc20889c68d272db434985f08d3b2024132869c8dff09946a246e58c8a3202188c23b0e620c4437286a70eda0f745ad809b05651b9637f876d0812104467f826d0dc9196e137865a857b09b415e46ff8476026c398831108221bfc329480d83521da2400c26504ba20323b2cd69058e0b7a0bfc4550baa17bc0bf8b6c8e6701040fd88de8dff0f742c946c189f215f235ecd0d09e11a5615c84a48d231f9c62a86948c7705440b844fb88ca373200dccff00350f0e54c8b04821f118c08742b1947a1372128c63b180506fe0dd8b0b196e343438f40bb89fe2e8204dc23b013606fc1918631072e02ec12884fb05621bfc1e183108cff0b8424b8aaa89f7026c0df823b064619f2128c23b0646116c128840d0d8d0f0e03b83dd1a090c16360899e8563116c0db810e837f08ec05d809b00ba0e5c0df845b13ea2df20dfc0bb013606fc02e823b19a218c42b2845b04ae2f246f089c9077a2e643178579056230fc67083c28563116c4fe425186c22df20dfc0bb0136017411d867c814300fc5bd8cbe80bb3344267825102ee35540d1805d03f1026e05d823b01420ac402a81bf0d4e2d642a2855501362fa427d867f0eb906fe05082b1037e02ec3488c6100aa0c12348c0551612117435e84da860309946c941bf8176028415881bf0476015412b809b060219fe22f890686032d642aa856b0c5e17f42bc845f04ca09bc2a2867f114a002a04dc23b056202ec050839700aa2d6412b845f0602241c5cc862714b2026c2e38544837f0ac405080bb047601dc34881bf1b522d0418289cc837f1a4415880a1153202ec11d8733087a06fc1824733854a1a4411d82b101422a6405d82570eca0c143a187328ecb0a94348823b0562028454c874304ae06fc399c56b0c5e15e435287430ad618bc2e882650812219c43582ed109906fe54c81be8dff1d9462742b1856225fa356c265188d1a9613286a48d230154050467d8d221b1a290c2650d590e4620686a6860b14540928a9913ca01dc26383dd05820c1407884eb15360e44290816f170d148606d804118be041450643c384ca19f21bac42505fe2c3a180c45d0f9d06fe09289e500ee0f741e184eb01e1028611d80a101df194c20886a6814320042bb8733047603bc050832f0621))))) (q (q (q (ReplayFast.packedGroup 6 0x295c3de410984ca219c3e28d8510f1015e2b2817708c6043c635824f011600dc07181c4806f043c0fd87cf0531003e01b8115001d013e2688c24801f00dc398803700b610cc2e6804f001e0504170404f8b9a10cc3a188330ad5003e01b85cd0866119c15b805b0cfa00040cd8b990c5218bc2f985d1178611ac2298265001605dc00781a309a205dc0cf8125009e1d146358d0f15da00fc02b80f101da02b40688439133d003e0bb8565001e014c00982f10d8a343434a404f82ee159409281a3033e1d1456582490e8a15f460680f10926013c084419b8e56148201bc467006e0f740cd807919b1066e01b800108ce02e4188816501720f74159837906fe2d6c09a813719460444637808b064215d41bc854d0a96062c26a8acb0349062e54d82988173049403b87f5096d00de54a803700b610f405c87430f3e02e43a1843d0002016c18880770ad6062c1528b41139902e6000805b08ce15940cd814102ca28b4268849b0171066e00083110c4201dc26881770346097c442418b8c5217cc25184710cbe10243fc814910cd00de000818b0eda00dc310856502ee069c0cf819b035e0dc439d41af80ee2a5c0628b131945069e03b805304be03c454b8acf14b9066e03b83c306fe328c6ee8d6f15d900de02d80010eda01dc21e856508ce05945168177087e00dc0488c6b1a1e1184143827f0b2229c43908b5f0561062e000846700b61d0c26a843d0eda0c940a0862100ee062c12f8cd88317068c0d38173044629d46b74115953e33fc15e40019b1e0002014c18b005103f61c6805f82ce2b4200cc61b0032017c18f400181fa00041cb83d303360454000805b16b215d42a281af0d160f241568b8e835f15546b982a509fe225425181af0be20b3c2f58a32833700041cb80fd03360f4e0bb81510b2d066e0008b5906020f3c55486290be6217c353862f0af20e5c02d819b00620f4c1a5854487a70d0c5ff892d0a51066e0008a60825b102c329411b82a2068208ac00101fa0e5c08a81770b2e016c00080fd120e0e5c08a81770aca04b42a281411732154c317862717ee15e452c811a822b04542ba8001120e2d6422a805b0a8a31a4314862f0be617f42bc876514f50456000839701fa016c1e981150aca05dc2bb812d872e086461281a111da2fa208ac00101fa016c1808b5907a62f2c31485f308aa2efc35383e30c5e15e41cb82c114720aec21a85450432066c096811513a510d61a18bff148e14a40a0820314d6069a1e9c26507a500060008dc1000203f41d6c56508c6378a1a9c409130902e621e8b990c5217cc559408994e20acc1e1400186a615d4000870306a615d41a98001011a0f6c09480fd00b6119c05c8a99024a0c9c487842b008e05cc1dd83ad086a2d740a082b914fe0ad43198b7f09ee022436d8555102e1d0419240b986a6000434487b9048100061a985750e860d4c02d84670cfe00044e48771017a0ef4363856b055a297a000c3530cfe037404b80fd038e016c233817d017a10cc4488031173218a431785f30bfa15e4384814108d2228c05c8bdb0001228e5ed8a3091230d4c33f8467017a10cc02d85cd173220ce31485f309461b6e32f840d0d9d19fe1a980fd00b619fc4e483bd0ee20aec36d8825081e1b1a412c3dd1bb11dc6132826d0ee11e7e0a083248cff2a3c3a1805b0cfe10cc5cc86290c5e17cc2fe85790e121e7c234c469055a1b3c3b288e08f3f361c23584530482161c5f447098e120ab46d8470991c22ffc3674065869a00bc10b80648cff03f41a983dd00b605bc0a8885b0342068c1018595054a19fc4b28be88cff2fa45e185f30c2a2f4427e8c5c8b2b0de4509837e86a70d4c2ca8a990cfe27fa381ca0902f22aaa33fc5950aee0d2c1a9859515322ad22cac35305d6298a1ddc17311b90d4e33f89ff06a619fc62789c90776016c3a1856b0c4e177c52c8ac108360a1c2ca83c3054a1c0c6c38c3e86a7016c33f8c4f13920eec3a1856b0c4e29643818c3f06a6102c28287088e070d4c27c896a864b15ac31485f316da0c9432f46d984ca1c0a33fc577043203f40a8816f0341197e1328832892f09b43cf424d881a261207ec0fd049a119c543424d9b1e03f41cb80fd08ce09344ff867f09b1093607e89ff01fa016c24b85651392313c21e85570ad6106c36c86270c7213e42ef82870b2a25ac61f8965054a0df41bc80ad049918864c28409189d125e23380fd09b1099e265826717a50e6e1438ca283271594687824b094a022c31040fd832615d423384d502ee064c07e8cff00b61ce42a2839b02a2154c24b868b07922fc45cc8be90c5e2d242bc865f175228f408f81b5068e2c3224bc5530ace016c089824b17d20a1c0ae439b99fe1ce4353840d1ace1a2a170ccdb08e1064e67f82e103262b741804193873615dc10c81930276077a1cdcaab01f90b8607e82e10aee08640a881e515c205bc0cf42e185c22c541758497073505d620486a681fb22442ba8cff01fa241c02d882502ea2e6431785790c5215144518a0d17d12246412889102e92b76203868a912315dc1a5c219033705445aa417581fa33fc3538cff01fa0aac483805b02ea13445c78b5882eb33fc07e82ab120e016c23384d50a8a15940bb83410aa61b243ae86c117d103f607e882508ce1ab40ce834b08ce03f441286ad19fe) (q (ReplayFast.packedGroup 6 0x586329840f08f61a2a031c007120e0994003826f0d1a155c02d856b0c5e17f40008653081e1a2c202868f08221a9c096839708ce0584343806317d2347c5ac81a78aca05dc083406386c235f402d886b05fa2c6460d8837053e0a743c383e50886018c22441758fda0f62049c5f30b6633040514001825a001c000805b04ca09bc33c80930d1605d41378265081a1004353868f169216c45778be90d460bcc0d68c4482eb1a2c132826f0782103420086a70d1e09bc132800100b605843438099163a0a1c4354161851621ac0ba8be881270004132800704de19e4096805b012635cc15287ed17d20f645e1868f07de17c40718a590b761a8c4fb83eb1349024e003890704ca09bc003868d0aae04b402d856b0c4e2964049816104ca09bc1cb805b0fce18e4143857518d61a442a24161800e000402d816117d2038c3518175913a05ce2ba854482c32ac4435828b0d45024e132826f000e04b435383ef06c2371c132826f0d1a155c02d856b0c5217cc1cb885f16b205dc049412d800e0c04096800706020994137816107fe1a3a0b0c00706022b74003830102ea0004132826f00b6076c132826f0cf2050c5cc86a30c520a2c2de863910d610545f48bf5018e27da094c56502ee134424e4007800e32ac0948161000e1a2400786c704ca09b4200876a82c304a46278007001e1f4c094c007001e04a40b08689048105860948007001e298a094c0070152001c094800f078e000402d826511e22e643138a590c5216f42a98143103a0a2c4d2886b082a002c5b18bf1018e27dc3dd4129800e003c33e88bb000d02a604683db02521ce40928327121e10ac02381731555003e6e082ea800f001c67f80a9001e09b41e48588801f02a40038a9f19fe09b40b0855300b615ac31485f3001e08ec0a08bf708da114c0d38497081e1ba20d3c1371a39065639d846313e902a654a80078152003c00389c90d0a016c36385570ad618a42f98195115a1dc20cac00100b6155c132826d0ad618bc2bc86290be6155c363846717e20ab42008c3f1b621d6c23082fd17c632a460584f90eea0cec291414d84ca1b3c3dd88a711c1001e054800f0002016c003814d086609943a1856b0c4e177c31785790bfa18a42f98467032a0ab45e28401081e11c4251800b10ba1bd4435828705162c7441141958e861b3c41d891b09462d9c68f883d054a11a465d800a829b001c05481770aea016c000856508662e643178579029a099431485d90be62f14207800b0afa13e40ca870b12261bb20cac12504ca00042b2843300b605341568bc508d6002c229854106de15f403484f9032a1efc489881e832b15942be84ed066a064a0a6c26511c21eec489810989f213f42be800a800f02a4007800700b6000421987430ad6189c52c862914c60994084814311e1042613285f31086128c156883b021220fa0a1c80f01c50426132848f1039001e1ef843302fa016c2b281770aee13444fc8c2500b610cc5cc86290be60f7c000824314c6038c0e28a0301ea167c2cc8265001620740d68b951786001c0a640a9815215d408489c90aae016c1de856b034e000415b8771189e18a42f9846716ce102c0a14109815215d4084874300b610f42b58001034e065415286d9087a04243a180a9034e003c000805b02de02dc0a08bf7026e37145f441958c5217cc0ca8470816f2d6c5a080b70346067c29b8d17063d065631485f308ce128c37a840b1311042615980a9815227242ab800100b6119c26e83bd04be0eb441282bb0ee102a600081a7001e119c08483dd02de00dc26a82bd05e2003c1ee813702720504160846709aa069c02d8265064a0dec0ca82a5015106562ca82ca81530f74000800f00b611c42f9861506e206bc1248ca309e213d417d80a906f2146c122819508a10dee02d800104ca0c941bf837b054a328c23885f30c2a0dc60d784f109ea0bec31943259a7e1a74383840510b90bc60d081a3022a004c1bd8aed19450af623384d502de0f74000805b17562d6c1528115028204dc2388dc50bee17cc3178615173206be132800b0d560ef44288b3b0f7904560d081a30642004c5768248806f0f740b7856518d6118c08b8d0f1536022c631830b006e028647f8298806f1cec0b78d0f0aca00dc0508aed0066067c567867a82130adc0d3843d00b61d0c2b5862f0af217f431485f3000204540d781410db2119c26a810908aa128c15d82a509162d6c5a08167016e068a15bc1a7022e1b620d3c00f0002016c0d382bd056d0b862b286b719510ade2ba843d1392155c2b586290be6313c03b826504da0adc170847107fe0a9447942e18aae15d4627807705c20a945a083ff0eb50b862b586290be6361c2358c3f08a60ffc2838be30eb50af600781a700b60acc15bc2650aea10f43a1856b0c4e177c15b82650aea10f403b82a507862d041ac82e107fe213415e886685c3212c42e82bd8f5a2a9215bc56b0c5216f42f98d87094611ac005886708a60ffc42e836115622cbc68e899510450ace2688d9c834f01dc000805b034e0acc09284b70c3603c2159c9c9077a155c12fc56b0c5e15e412f8c4e856310c44c989ea84bf099413687751b0a1d620d7cb670211069e000800f0aee066e03b83dd024a131c25b89e506fe15340098d2101e215fc07181c309e904565e8826510aa) (ReplayFast.packedGroup 6 0x2ce47488a481431d1c3f187ea809b146c0fc4005800a15d4026406381160482026c005000201341ee81db117605bc0a88467017a33fc0b88515003a255c26a82c11482293c0d181eb16a203fc1908a4b136e0e1449e404d800a000405b8467016603541ee816f00c633fc4ab84d505e2050409b81390296069400980b5064216541248111054a0a1c238887d0be216ec0b4804d008a010c06b80a0809b0a1c3198ae909e2036400e8307009a26ec1f68a4282d335f40b48633003a1e020a5c3dd19fe02cc0b7846701aa135417881390282255c45d82030e8a06640a5830515da088c0fc8ca3008a13841bc8439003a0a945288bf90dc5052e23384d512ae0f741b08d7d02d229cc00e8a4f05ae266a06ac8bb006d02de00080050166119c1ee85930df5018e1ee8bab172e2d440598cff08ce02dc01b895709aa05bc17881111946050409b808b18c60a1c43e80d5034a169c0318515003a268c50281cb143d018e2a687b100c5035647f8aca816f119c5f340b3833602e2002c0b70aee02cc0a582eb000a0004626821918260d8467f815102de03540cf8549064204fc12481b1117d03fe67f816f03460c8412740b3816e15dc059837d02a2304c01340b3816e15dc60980010aee03fc45d8005189a02dc10c8b4b02de05441b0819f0166092445f8aa303f62c3c18981dc823708640bb84d1023507ae0a8816f170e009a0edc15110b502de0028001189a03fc2bb8001000a052c17580b681ab092c06a8aa317e907161b08465020902de1b08cff12ea310405b8549020a22640e2845702920d846ac869705e608ac0d6846f186902de5168897038a33fc0ed82a502de02da0edc9751882226434b81af829206bc5c241c599fe260428b816f122a01fc31b811910d106be2f885bb030b08ac0d68768820b2c645f18d1d165e145c0828bec82d31194195414b8e720acc2bb412391ce0aec48040ff800200146a5408f90da215c247882680ff0d843774005800a054400284670aee08640ef81b700ee250c09d8ad9033e2c440a5407386c204e4096405780262bb2002c005000201cc02b80ff00ee2a6403f83ff011d03fe54c83a5056623aa03fc1411682050c5168137054a04e42a885651a3a23ac3c285f114b217b40c281af06c211d43bd405780e60014000807f011e015c1ff88ea811f2a6425d84ad12960acc4a3407f88ce0d840a1873b01ea255a039c00119f601dc23388b8809b23344318b1b1291001603f8001000a01340a08d6300ee2a645a08143054a1f7c3fd87f308e22a0c247404d80021fec02683ff0fed013654c87f30ff6106c1b0814301ea1cec40280ff0ffd001603b807f153200040398431000a0134071808f02d215340e28577024600b40e1871a824703c418f81230a5e211a0e2c077182a18b414882fb06261a020b4c07706fa04e42bb81c30c5a237c5348313043a0712026c00100fe01cc002804d0a9601dc54c816906fe05bc6518ddd05ee03aa0bac54d0a9605dc52e8c6b1536296a0b4c7dd0a9a152c0a082a5026a11c465181110be20a1c0458a590ae20a6454d876280c7153409a862d026e328c08882fb09e20e4c16a404d82822a6403b837d054a04e43ee8471026e17c452c80630e760132031ca2f09e213e416d4005800a038c0b784fa800b009c54c817505661f7467f807706fa00141528063012618f4026c62b07fe23342478932804f05bc5ef8ca313ce0442002ca990fba33fc2188077061203740be824306fa0a945f9854902de04fc0d485e70292028c0ea89d7135217ec00285af03a201340f480270b0a05a20e2c01316e105d654c8cff00ae10c423387dd09aa27ac0a4888110da03fc43d407380ee01fc54c8cff00022d041b08143054a01cc15980f5026e37140a08a2d00c611c42a880930be218f42f68175035f15b42b8828b134d061648e88d482eb0d843bd84750cc503d603b816f15320d845a580f50a9204b40ba8aa3027e092449a8cae82eb01dc1b08b4b161e0ca417c816f19aa04fc0cf8abb029702cc1244063801621ec0c28062825b2f8c5978b190a12142c0678517008d03d603b8361169605bc125824f117e02cc10a407380ee000403f814316820a941b0830915320d9c0be8467048601cc0a08a2d026e04e423885510aca34740b785f109aa145400e89fb14b217b450280f50b3e15b43bd83e701ba07ac20d8475127901ce03b836101ba0d9c04b817d0002119c121805709aa04b42a4813d0a2a00744f689b10292052c03982710b72163a09ecb1905fa22ba096c07719fe153c23289ef0a2a007450289ed167226c203fc00100fe1fec20487e480ff000467d8cff00ee2a645a08361054a2e2c03f83610126028c31e85f10b7604b4467893709320a2c2ad80c71b9615c2096c40911ce123c463407f90da102441c40638a0a326a003c2fb02790006003800119fe04b432d806304de09b40d7807f19fe05d4202866e835f33fc137826d0cb606bc207866a835f09bc1368cff0cda0ef467f826f04da196c02d8b990c5210142f9866f047605045168b6d0aca19d2096c007000233fc6c6823b028204d409c826f04da19ac09685ad080219ba096c05b020e19b42b283b70d7219d2031c0070002018c67f865b04de09b4205867080c7001c0008cff1b1a09bc1368a248003001c096800100c6))) (q (q (ReplayFast.packedGroup 6 0xd84205865308121a9c6a984ad054a291425185490be2041452c85ed08ea0422094c6d304c621ea05ac98b016a12a413186d28237000467f800500de004c2bb800509a205dc1af85651502165a084cc8b001502c634182630f9102a667986b280df012c131804f987621b2025c6cb080e1aca009c1a7000b004c2ba88bb0026013c02580a9000a0004037408783762c1c65b829115d20c2c17d8dd080df0144043840f081a028c037812500622762054c0130aea013c0258013000a0004054800100a21034207806f010e028c07180d110e225fa051c46712ae1d4c3ab81a50e7d021e028840108ce255c4a3882d034a24ca037c46712ae0422028c46712ae24ac49881a51221013e025863b002615d40008cff000a004c2b2873902ee012c6358287009e343c1488bd908ce103c08d830b0146014403780e308c21d9c394888280a30a1c08d830b0802103c04382ad01620142051ccff1102028c3e440b186b20d6c12884c10e7d021e36e882d15aa24cc2ad80e300ce118427c888280a30a1c043811b081e10ec02881290dee052439f840f050e02c41da855b18ee344c20a8c030e0104a607189c1115502c63ab83b51b1631da028c087012e0ecc05880ad01e613b42e286150dee1d5c39f86490c8e2d344898a5718ee014428185010842168a08dc2e7078a21fc1da8c050131013e49888490fde24442ad84bb0292019c689804e81b30494018890d11560fcc07640b5910212a443d404b802615d402580d90002004c2338957000a33fc15680b50d12100441689470236233205ac40d055a04a420080b5021104a649f88cb1276046e05b85c6816b0ab41ad855b076a02d409080f3023617fc59988d28243069443d411b845603cc66e85a10c7a114c22a894712be0a2c418856e816b220446b80b512c1042648082e7034a241206cc46712ae0014000892b126223242ac84ff034a171c488863f0bde22cc555404b802615d40bb80130e72012c002800101b2042425384bb081a103c4828757006208bc6df410980020014009804b01b205dc39c856519fe0424440882710ae0a2c2ad840d1072103c0ae870d0236002a084c001000a004c02580d9055a05dc39c85650212103c090893f05ce24f40b4873e82431034156835b076a03cc30a863d0ab6048409488d711aa13f41b58b60825308ac66e85a10e02114c14580310ade08bc32141219206231c1158cdc821300040028013009603640bb80130e7215940028001081e0424173873f02372b2401886c48213103400987390aca05dc2be84f9055a00041ad83b501e618f42ad856f050e0924045828b1592231a079c5f30bb211c411b836e81b305dc39c856508ce24c4464861f01b20a3439c89110ab612ec30f81770aca05744978ac90116343a06cc9110ab612ec06c892f15a62d8206cc9110ab633fc424822b097619640e384df0afa13e45d3856f06820d1419e863d0c82238c2de857915921da429280f3040a007a025c0130aea012a05ac45504561682025ccff0002012c44087c9104e0a2c25d80a310f613fc2ac8066814733fc25d85650e7205dc42b855b0212019a025c0010026119c002809719fe028c4ab80b501b2012c054c68901521b72025c43b0096234c0d288ca80971d8c02587f312760a2c27f806680970d6c11582ad076a1684206845500961ffa06cc46712ae066c4b08c5711ae11542ac822b0b6e0da42d040b5925624c43f788c9051625a2051c001002600142b2873902ee02d408d80a311961fcc25d820b02922e0463f86c11279028e000800500261ce408d856502ee02d421d809701b2028c15684bb076a1034207804b0ded036642c87df055a082c0a48bf9081a100427c84fd118e233442288d4814708ac000800500261ce41ad855b0876025c67f8467055a12ec1da8cdd081a10040258ad5100603643f2404b8ab60d6c0a480a30be217e42fd8a590bba172c2d7836f0516082c2b882a303ae1084025411b8aca05dc05a846719fe24fc62b88d70ab608ac206840f105a0db4482875712c6036617e8c0b02ea1a6c0c8834d151902d649889110fde232430f855b097605245c0892f0d82019e2f48912809f1b0449740139176004c15680050aee004c2338001051a013c488811b0395013e0008911000233fc42487ef029224846888d2f02862324115848f0c7a17cc2de8b670ed224ac02786de80270004002857701b2048423383df12120864009846711ea3444203819d11d602d2009c09702fa120c0bb84d11b32004c094850d0a1e011c15a808b122a27c450889b5049207a40338c951371048649089110432119c09081cb925612b415d890907be23d46888031033a08bc51c412182ee134402781a1125e05045c281290be213e458b40d9800a15dc0e5890919fe000406c804f080e21b44758951126e04843fd404f8aca05dc02740d99a22101c048886d126e1fec4a988cf029203620e5c0050aee33fc00087ef1092052400081cb124224446888d2f02862324247863d0be62e145b3892f05c224aa0e5c00111e906c610588da834b2ccc0cfc5fd0bde190430b8a2683370ab4498416980621b2419d8440829708dc580412186b6157c25181490e9a17e411a85dd06dd0366115855b06d903562f885f314b2185451340b7950629ea05ac95107be242449b82bb1bb1) (ReplayFast.packedGroup 6 0x1bc00080c108121972060c00100de016c1e785530ad618a43138a59018221bc1b08607038a11d45f440c180de0004607406f80de012c4aa8c4f00022cb44a7406f80de012c440800101e902d62b284cd02f63162041c55b1a62308c68f406f84c201ba039c083018101be025800100de1edc3d78055033901be000804b016a101c205806f01be01cc07ac87500aa310206fc001165a028a039c07300aa352c0528d1080e71024203840b000224e4492874f11fa0d845c58c3311a2327c560822b01ea18f403985bd105e09da037c95d00de029449840b5816a312c02a8d5a81ab099469940ad800212bc0078840814721d43a7892504c62a64368408f899e281a02ec15500b9012e28f8576804b11745f1401b86c235da002c22b05161702000c025000a32ac00d800500960094000808f153e159454a823d18da2a0443f80519a1e02b404580fb02721594125818b026e23fc6a78af30616114200dc04b0aea00040128005047a01e454f8051081e028a002c04b004a0014233801b01aa08ec09a8d0f0aca2a0454383a281ab006c2b2817b020d006e002811d004a363c0258025000a0004233823b028215d406f801b01aa1eca00dc5750442135c09a801b03050476233827a80970004012804b153e2a54688404b804a0014000811d1b1a14d4135804a823b0004002819d04d6199206fc7b704d61b5a03fc51500fd023e11d802480ff007450f4025823a00040028191004a1ddc23384dd1102037c096887a804b069403f857500fe064401280050002119c04780bd0d760934000800503220094233807f011e02f435d8c9300621004696868902d21f5c61f855b06b6115c30184410a8e0cec1198c38804b001403f8467028e15d401241a5800a119c08e8024828f01fc2ba8001000a32d42338c9309ba051c0cdc40f0d75051e1308147032105962088984828f0014000812d05d61ecc0d287d6825b37041d6411d8aea01fa047c9e308ce05941108207004a066a03fc005000201fc04784c30eed023e1308005189e000403f846707fe34b429a83610e7609ea03fc07f025a001462781910002051c0478c3b00ee06fa047c147000a01fc62781910002023c54c8c3a811f000403f8005028e04b462785770322023c31e85f3081220e461d8077023a069c10d4147800201fc62041438c8a2b0203fc005189e064400081cb00fe30fc0ee81470bda07a43eb814301a20a144158ad6828f17c45ca8bc3028e0a941ff85350f4e01dc5a041e9800a000452c8ac1050e2c740a141dd800a00040f487d7153207720f4c001000a30fc627826103f218f41ff85f30a6a1e9c5e180771a2901fe0e58005025a313c000807f164a03440a1c3ff1a5901fe0e5812d0aee0644000807f153223d4046803116520e4c4b681ff16ba1cca03fc1cb000a313c2bb819100021f5c2ad82610f1e07e4115828b0c7a16f45db8769018e06a44ef87b308aa16941ad835d0f421e9c03b894100fd04760188077132203c408e8a7912d504b60028191000204b43bb87c9189e31040f4840907fe20e40a1886283d330ec54c8077011e18f41ff85f310c634545d1412d800a313c0e5800103d2024409687da83d300140c88c4f039600044f181e9187e101c0fd87d715321aea0fdcb950be2296413081f9891e1e3a0f4c005000204b40eec2610a6904b62bb80050322313c0e5800113c6119c0b28a990812261417084d905620d84232812c839700040028c4f081632d20dfc40907fe20e459e8862834f31d461f419d8f52102c375419b89ba276a0c8c005072d063627e8bba830f061c3cd84010f49061e1ff84070f3105fe3648db317ad05a601882b51771037e25e855909fe05fc30b8525030e037a06ac0d516d9017e143805e824308644c38b07037600ac149871a820b2c1c1488465037e085c5f240f387c60f4452640b592aa0ffc4a5406f92aa102448240398c2a18f4513401388aa32f45368bd6800b000467f800500de00e405480130aea001467f8001131602d408484fd000233fc0028109131603cc22b8aef05e6138c30485d5181102d60008cff000a02d4079c4011a5502d65a48390802701bc2ba800119fe001400980b5131600e409480a902ea0d6c15f82ad1666048407985fe807301bc2ba800119fe0014082806f00720f6469581091ae60a944c58d67025202d453d8bb30be20fa45b9403980de15d403781051ae60a940028cff0002262c0b48129016a156427f8a7b0be229642f58c1709120a1c01c4169820a0d7c517411b89fa15bc25d8ad2820b000467f800502ea01bc0098129023615d40008cff000a0424094817513161454082800119fe001405a898b025214140ba806f08ce0d840b486a71afa13541618a2882d3141422a8c268237001467f8001023615d44c5411b800a33fc000811b020b34ac20e81048237001467f84ff08aa046c61386a682370d8458c8415020b0aec1c0406f800200140828cff00dd04160b4800119fe0014082856706be1a6420583ff0ca634ac068897a820b001467f8001023604140944169800233fc002811b02d204a20bac85704c61afa0b4ccff000a000434c84090d4e0414256840b0ca60ffc69583610fda042428285590d460a2c0c68693183e18f40a081a9035a09d42de8c3109321f22082c00519fe000434c83ff1a56)) (q (ReplayFast.packedGroup 6 0x9943854057896a0a7402b40638866016c5cc862f0af2053201bc01b0032003c0008873006e018c32e80b9081a2102031c01b003200044278557077a319c31380630002213c420835b077a016c200805f10de15940bb838900de31ac5ec8287052221ac260406f909e155c1de8c670c5e15e43e1806f04ca002c44e882080df2b6c2be405f8aae0ef463386270bbe18bc2fe805b0576319427f838b00be1232031c01b0032003c00089e5098e05bc2a5809f071100de0008019109e0ef438280370822197201bc00100321c1401b805d881e210201bc01900b60004427855710e615ac31785790f86006c00783dd006e21bc26a82c102de28e44fc84851225015e2928b8309fe1d4200dc019000212bc02b80550032151400c8397000212bc031805d16b2006c35384ff0aa61d741e4845f0d15006e00c805b00362e643138a590c5e15e4513406380ae006400084af00aa00642a2805b000212bc4838b990c4e29643178579072e023c5138b5880af03bc00c800f02e6006c00c8001095e194c2a9839700b6101420780d50d160abc6d18be9185601bc1438c6b16b1006e00c8001095e0e5c05287968033018c00d800f00320e5c3448a99141e100435d401980c6006c0078085003202e44c2840d0d75006600d800f010a015c0318055024a01fc2b2845b00322fac09a8d6a8033006c007808500ae018c02a812500fe022c1a3834d0cee02d435d86c30676100450780df187e156c11084a70dc20a1c58e81150032299c166411588ee065206fc45b0e260092045c00f010a006c361805700c602d435d8055024a01fc22d85650cee156c1038401141e2df40bd8d6b0222092c253808b1536037c14c84c108b6009438e8d23092a064a06fc415138230fc27e852506ae15b205ac077055e33c203fc6770d86156c103822109b60b040d586bb00fe0cec2008a0f0162145400e89cb053e377a03fc4db040e08842008a0f00fe02c617e824680ff145400e807f14320b4450d408580360e5a031c01b072e02c46e080b100ae02d400d8ce502ca006c0078057072e25e433b8207044202c422d8ce501be120423c81410032129c08a833b068e0d3429486150b56103c0eb81d10d76008c0d483dd022e0c740318084822b113416e40df855e066a05dc08d025d02c600d800f00ae33942ba816519ca136c0d5819a810b1af418340578036012600086508037012402e8085003622ec00780490036015c353806788be10340544057931604a427f855901620134054840f0ca6100469585b1169227a43518109018e06b446c404d87ae36e200dc0850092017405d801b001e01240268057024a24fc4988961057620b467682c1021a145400e89d105420a7c50c8a230e8a07dc2608aca80af1f34498404d809a1ffc49d892b0ab6082c207840d08021d4c4808947021a0b0428a801d0166019c6ef82e905a2263c50c8057144502ce143828b163a234a026c04d0fe624443b184ff0962103c20080670e7e24cc143828b163a232a026c0df0166013443f40b381be02cc026c1250582156c15d84b1041613fc033829f13a201344e240b389621b7408e801d122602cc38040df8fde0ed415d812d01be10343f240df81be0494160810d022904b656a8ab9070e178c62a411589fe0aec28a880313a2229414f87e8821b117417e8d1d027a22bc5fd8137004d037e3f7840f0ded02ee00d81750162262c09484ff07c20afc15d82c1147601341058a148037003c2ba80490036133c53881308037003c02480bb014a02e437d89291756006c2a4855102aa05bc09f8115094e0f340d4803909fe181c6ca80df08221bdc3aa806703860a2c39240df8fca240c03381c3021902ee0ba898b016204a42ad84ff0962244c0338617050e0a2c2f786a31b7a059c1ca40498002012443a80011176327a024c00f009202ec00089250aea000449c87fd12ba037c000820b076a0d6c2ad840d080223f44a2812d0096377c033856f05a218fc54985e11b7504b627c84fd108a256a06fc00112ba25644ab855f000213fc2008067128a0a1c58e8c328177003c024800110ea24e464f8125098e279403b857507ba152c2a68cf101e202fc4ae80b911160c4c045816f115613bc65184390666335c4ad84a509fa037a024c00f0aea0122042c575001d012600087cb0002003c43a874f193e012401b80848093003c0008875193e0f744ae87fd0416098c49c895912ae135415d8048810b104447e404982fa090c160816f142e27cc1788199158604dc4c689a114021674024406b87c201ac15f80850175047622e832a820f2e742b740df92b2255c26a8515145102ee00e8515135d02b625880ba80df15ac31785791169012e1438c6a801f02b46278001015a01bc432804b1b9e037c180800f00aa298a06fc04b00de02b46e7800110ca134c02d843d016a0b046b880df07be28e415d898881bf01bc00080ad10ca012c06f8dce8183099460c40ad815a03040378397001e1f4a07ec26d067d02b60568b2d0aed03ee22e871e815b030403784070159030603783cf00b615dc06080fb016a154c2b5862f0c4e17f452c85df13921dc456082bb08360a1c07e8b8c81f70304037800101eb09b43b740c18aee01bc060805514c615dc060806f01bf0154052876c818315dc159806f0002030420388408183) (ReplayFast.packedGroup 6 0x22f40e987d080a3014444386b50d6215cc357841517a901462d886af163d012e27c84fd09fe230c42288c08073100420288a100721c8a024c077024a03c2020ccff155900e601c81530d4100e604b8d8d155900de03b8cf0804f009c01b874a804f009c67f886d06be2a5c5e74037804e33fc59a80dd00fa00dc45d88b6806f33fc1218ac4804f1ea4013826b0d95009e006886d04aa000445b401b808200ec1124019827633ac0ff8280801f33ac0fb8280800b01841124001800a000454f8a65001d0006000800502b608ec0024001800a003c67f8001047a01e400c826d000a08f403c80010f950066373840f0f39003e67f8001001e1ebc13586d0801f09bc33940058032000401b800500361594007815902f6043c0db824b157e2c4200cc0010032001400d800f0aea136c2964019803231840028027000a0064627800f03ea0d4a01bc005072d009e1338d10803703d43284019800a000407a8049000b006c2ba801b0032015400c801b000a003c00083cb15320d2c3bc401980362cb4000801910ca102c38240198036009c02a8018804f003c00d823f000225ba00dc005001e15dc01b801b0072057c1918027013615145ac804d03b630c43458be90352260a01cc0390037003c2bb8037000a012c013801b1379009e1ed808d024a1dcc0138d428037001400d86a700ce012a00dc00f00960c8c01b801b09fe057c0ed8b551862042410181a9096214946428d94809715dc01b80dd000a00041e580a30d12265a01bc577000a00dc45d81608073001400088bb095d00de00288bb01de00dc0028577009a22ec329840f015100de002857700020f2c3a78689006d009e6218197155500160028575001e001411f8027001e00042578063080e102420588410cba1ab43824027800a15d40078005047e00660078001129e101c204840b124a23f43a786ad0795001601c800f0032012c1918577000a057c04d8b7900ca238404f802700dd00e600c800f0aee012c19180050e86016c0af809b16f210cc2b5862714b218bc2bc805d00ca00e4367840f013e015c013c12500622d54076821101a2033c0138a8c8073016c5134005801e012c01c8881064625840ed896308b22a740d481b7003a001446b4039801e012c191815f00a2017402f82e7127a244449d84b1081e00e439f8607186206a46ca405f803a1454035805f12021034495406b8ec6017c4958401081e251c3a980b316aa15bc1018deb156d017e3b184b10576017c23f82c100d6278438a83b508b2020c424838304662bf202fc76308a6017a035c763054a0b0425882bb13c200e42ec806b033e347a035c00b029624ba02fc19f090d01760ed800e80a300640078577009602940ed8a9d036e07ac26383f90df5012e028804b0002017402f840d0cb9017e20688fc80a3014400c800f009602f400086ff0002247a028c04b000201443bc405d90822492028c0010a32012c007801900ba0d444c8800100d6018c38b80510aca02240bb84a715b22abc000855b0836049c20488f880bb0004025872c80a301ac26a8957010a0aec51a82c516ea2c3c524841700fd012e0288019001e15dc018822f000201ac05e807300ca025c0be805f0aca05dc23186c5094a128455784f9094e2394000855b024a2dbc05e8519124a256c02586e108020cec4a280d906ee2f82028c00100a21f2c02e870480e7242c3e0405f8002146404284ff00d60aec4ab84d5001e017c04385150582290202fc001048601cc420835b00bd01ce43a892511a20d6c03940518032003c0b8800f003215dc0a8816f000201ac28c84d50776068c0f58b5101fe02ac2a48249027e0a1c0db88bf00a221bc1de8c64810b21bc4ac407f87122512039c2bb09fe12c42ad85c7051618f431f85bd0bc217bc24c8635071618746de406b909e24e2031c865129d01463a78037880a251200cc00f0032057c19180370136006c4de86a702ea1d8c27f83410962148c30b85ef1a3e076c08440378aee0064007832302be006c4de84b1006e0b045aa820309fe2de415f83e100a2145451d82bb02ea2e0c5f44051823e113c51e40378032003c0528653064600dc035840f0d1500de191845d0b0e1b7406a84010d15006e5ac8128803300041e5400f8002003c00c801b006e0f6c046805101ea282404d8dc1106a02ec02a807280a300dc45d801a806f003c2ba8019006e03f406089c90aae016c1de8c670c5e15e402888ef0c61014600c8037000203d400d800f00a2022c4e486c706b603042ab83bd18ce189c52c862f0af203f400080f500b6017c3b8840100fe018c44d8c3e80c7018c058407f84ca349a028c019006e03044e48557077a319c07e800101ea006c02d800f00a21b1c0c0807f08b6021427c84fd17c630fa042c62f0af2244a031c05b166e00944358495073501461ee81ab055e2de469a8cf109b605ec0284037801e15d401b801901be003c00d8085011610cc02d8b990c5e15e40478063081a1a9206fc019001e006c01b8085011610cc02d8b99011e018c04f810d01be002c31785fd0e86016c65386f117a2347c43c40df84ca006204fc4010866016c5cc862714b218bc2bc826510c2289c42e408b816a02e2042c037003202140aa8310810b00dc00c805b011e0294031807f88662e643178579081e090408e805700df)))) (q (q (ReplayFast.packedGroup 6 0xe3c0698026820302742ba80db10d22f7408440e18aea02740708033820200ca084c34f1a120c6a080c363085e0bf408c897b0ace259a019c0db0a2e00cc08082fd05f204646d78282820320544b840d380ea102c354409d836e034c40a8109159a077c0a8809c816f15d401d409d836e034c05b802f102a04240238d4f013a06dc069881502122b34080410981a6011440a8001053635fa069c2f901a60424566810b1b41042606983f311fe087a069c0d317f60fec6bf81890212084c0008cea82130fec609810900e502de40a831b139e02dc51540d39052038417c8cc701a62b34084cd7f04fe04060ab81de808313f402040fd8002206c07a86a1153e1c8c20780fc81ff000445b803b0816363439140fd952a228207ac09700c503be27f8c2681cf00e4458406b835a03ba031c06b00c50356145886a819f32840198cb100b10326000857a815711945f1407d81ce01f2050c2bb0e7d020621b8430809f0e9c22840158156005467f80808083115c0188441067605fa01dc04104b2094c0208243007601d40278cff0a6900ee06a80a1038e00ec06480db019d0326067804101aa032402dc2fd051e016c27c8aa709e610540d48aa1158e0a22064c041019233fc129881c8193010412c80c88083000407a847304da010207ac00119fe03d4132804081ab03543c8826d11e903d64088407101503be27e82770b82170c29e864516c103263c684070f1502860508407000233dc07780a1080e000406488a081df028420380df8002295467b40a1814200046c78ac4819333fc30040c385162e9a050c9ab00760a5c05080db0186037c20a80c9048601d458c854d0dc9037e4d5855300760a5c05080db01860a2c2b8863d0b7a0004388889f00e9036e407809081ab000467f8af6819f033c00082530859033e4788cff030e000412c842c8193000438840c38faa101c3ec405b8aba0a3c2b7863d0b7a227a01dc0010d3e00ec1298bd28077000434f8cff04b2132a00dc1d302b2015406a8d6d01be2d545bc8d1b00762b940db801a80772d540f980d51ada346c5bc803b00aa00c406789ef06c60fd4572890d1386314c67f8a3d07be000461e403b80aa03546b6854b0a92074c0ac8b551a3607cc01d80cf01860be467e84db16fa016a061c90d0e1e0fda01dc05503a603546b68159036e2d5468d8ae516f2037c00dc0db020200ec021801b193233fc48680c9147a112c06140df82b2253206ac0d5167e000406a812502b22de438c40d982be01ca06ac05500c633fc0b1891881930d5448640878632021a060c4e119cd02ee0db81c301c502ce0008923016633fc3d940b783660782059c0010e5d02a60008782814f156c27e8d5c80d733fc03540a3800233da04fc0011025023e00088011892215a046c3e70861022e4808c55120902260858b7e810f20a44bb408588ba0c640dd8da90ad234745b5407f80020a5203dc001014d01ce000809c80df000404a406b80021b52032c07b00ee018a02fc05f0002118424f84d11b1a029a031c0011559017e000807480970004491404180d6228201cc04100721c8a020c065101e221c06e82fd0096231465488c100aa156445e84550d6a01043e8806300be206c115806f11420d84587846f15fd01be032806b880e22da032c065009700e4391804b00d301744074067816e3152030c587065500e6207840b0072228445b88b105fa0d845a48d7d163222a420a806111820aec03288c10a3e0e040fe845d1179018620588b7007222c417e873701ba11842078039114222c459582fd06c22c6434d8427061620dc6e4405b964e0272028c543101a2e6a020c723006201041ce89cf05fa00e445840418e4600c467f82191036261c5d6888703521ad431a85750082170c45b88a90c8a123a020c031116e1eac458841900a233fc10c881b16aa261c5d68141110e1ad40d481b500c208ac2df85c30082063c2da864509f208e4164859b00d21a02028c39d0a6225aa025c51f0d6a221c031881b00ce012c20a80510aed012e0258063103608ac0c78573035218f432285bd0b9612640638bfd00b61f440188bad01da080c69c4067912601bc20488b713ca0106020825a80bb0bf45988d23102a153422384ee80b7230c27e81ad00e622f403580671126017402d88a080e7017c25d87e080cf13f4033888f1179016e0d684fd04e600e44588ce300b61abc17986b51841017627e8273038e1034207840111261c8c458806310360174028406b80ce224c0d684fd116e0d0c0358db5190e23043c48269080e2282035c4fd0c2a184c2de860714b233bc11387930a86105420c88a904fa334c458406780ce22dc27e81ad00e62c8c30785af00fe0504035407f835a294a039c1ad05e60bd4458805b00df1034450405b86c22c3c1fe805b018e18f42de8607178209f2035c4fd1646183430385d70c2a33841a084b10992149c4608789039e11f4152830c80cf147c21d857680cb15d4462406399fe1fc2030cbb70c6a03240d48bad0e45017e0a48145103633fc3c4405d8fa2016c31e842700ba2234443405d8b7a061202dc41508461abc2b640578646117468e8be305fa161c0da8aeb121900e61ff8039116d0146443804b00ae18f402886b111862d243574057845616f430384990ed2031c0d483fb17fa0bcc4618b6509ce) (q (ReplayFast.packedGroup 6 0x5be02587e482db012c41c41698096239a0b3c04b1209059602586ea82c7012c39a415b80961d5a092c04b0ded04860258826822f012c40d411580962122088c04b1185043e02588c6820b012c46b40fb8096221a07ac04b0fa103ae025872481c7012c3c740df80961e5206ec04b0fe5036e02587c881ab012c38640c580961dda05fc04b0f6902f6025873e8153012c391409f80961e8201ec03d0191026e13f8c9681330d8408640958242041203ec3990221012e000804a80f70b0453e8ca880eb0bec2848349067101a603a8b5a80bb0fdc086404997ea043201bca9900ee119c09289e507ba012401b80fb09d5005600a823100c6017405e80a280bb0004118801500e2094c200840d0066039c118840d006615d40ad80c880a71004206810d00b600ca014c00118e5005600a823100c601c401483b307ba0264051840d080200cc02e810c805308c40008029024a03c407580c500a6038c05d8102805301dc0518029021a16c404783b5081a02640348032805301dc20080a2802b08c40318125000201c42ba86b5052a032403e809b01460254014801508020432014c2310002018c0388575019201f404d80a30d6a1abc03d40158146108c5778451198600542068032802b0d8c57784230aea03d4038830916920d3418783a90e7a0ab400a856313de2a044ce897d039a00a44ee4095824a282c6908941017e351c04a409b93ca058a03dc001046201ec038407d80021ad411883dd07b6028c357807b881a0ab4019811b0802094c073407586c20f741bb807c80e302a467f811480db05640db8d89153a05e2032c7230ac21cfa025c07500da012c03d806d00960294038825700ca026c1e480de8137099412e880b081e100437c810d00ba035203dc155013501c601d806d009611740aa80da80db01ec032ccff00ca037c036840f023101b667f810f01ba01b2032ccff152a043a025c09f0096054c038404b8096027c25f807100ea037c132825d07920194200810d00d2035606a880680cb103408b404b813e01c4032809f009601c403a8063006f0f742638049024a00dc05e854d03de182c07584f508a2070c1f8409f813e33fc054416182123152099c13319010436013800102c2043467f877e82c701dc6904161800222c412982591aa2218a0adc4bb0081044e27c84ff0225055e23281c314de34746594153953e018a0a8c9e500c5053625884c50165021e18c8086829700ac5838ae908ca26fa0a0c4fd0281051e10989d4828701dc34041418c1218fc6818c50827f2c9c09c40e781ce230a09cc00109d104ce3208579194904be67f80a2815702ac2d140f7815603da095c2010a5e2baa089cd65016503a60748634804f09b401340fd8eae13f43aa407d976a111403e8bf4818312cc48b40ab80020304055826504da193c67f864a8183097405540878376021c06040ab8156094c32a8cff004e1932074c5c30285035e0188b47025d02ae000865680bf0d84097404b807600040388d8d000201c40318a9900ea0404047804b1abe13e4204811707fe02ac086404b800201c425584b90096017c0644007808a001a036ca9f023100be09e83d7005e36e4036803582b200d2036c02f00020f5c6dc83d9027a01d437d402f8aea04fc6718b971ae60f5c1af802f03de0c3c036858d11f6013a036c1131ae604fc017830f03de0f5c6718a7f09aa0b94232813914ee1d7a017c13f00da00bc07484290856011c4d68001027a04fc671806d01d210ac06b8877050601d435a8d010e7903a609f8d73062a0f5c09e8ce3172e00041af8451009e03a41d581410266158c0958819191a188c154406d800204fc18d844700da051c03a406d827e0c6c09e8ce300da318c0a3800106be331c14a86b50e7a158c54080fc828f11940dc84f4827f04fc031807905b205160808409006505061d78a85075504fe6db8062822b027c08a8874827b2a6403141398b06079209bcaef08461244665804e825f11940dc812e826330dc673412f89e21f1c27a412d9afe0242067c1f5016a0abc5ad80ce81f7119c01b81250092131c03b80bd062a03ac07183f11155030622e84f101f6146c060410388ca0a0408184f0825312ec0848c16824f00042c5402784c2009a08fc0010ef9046600089c6822f00044044115800230a2087c0010cd10436000820e821712c4176405185160142084c45509fe18f431f86410be617bc2bc8a7b05be0b1c291410180022b12042c159010903fe064823119fe009c3db40fd93de078a070c12500c5036e595809a81a712ec27f8b3311d2148a04ec4bb1439016627e8b88807b13f400540338002176a013c25901f9008e1df873e801b02dc0068b41004615d400683610382027406d80e100b1008e03c8062801b02742ba80db016e0d8415788530046009c006873b00ea067412c80fe801b009c01180b706c20abc42984d9001a2c3c17c84910a3a14ec000823b026e003a006c0b7004e15d404e80db0066342c366800d00c5009e0398023813a15d405b8361055e214c06d8cff1302038468580231a021b32011c575016e0d84157885319fe038404e80db054a009c2538533063621a4011803d000201d467581a9188225d40ea896e804f02dc1b08575055e214c67f80e11302342c04e80db020214e45158637037a353c0b681a100ea) (ReplayFast.packedGroup 6 0x44004800303020f74067807108ae003408683611a922d6c6b0873b061e0bcc35780f917ea10542ba818d019100360c0801107ba006406780710026002420280bd01d60d7400080a9045a003425d805a801b002c038800900ca02a4008818119ba0a9467880790019006600980110012015c0318dc9021a10140ad80eb0332064c03884bb004a002420280bd0ab605ec04b84df030210ec1d8828f0c7a19042de8579051219840d480cb02262e9c2928345067a079c05585c9003d004e0ab81810aea00440018181002633fc000806300320f74308807909ba2212009c0110026064c03840138192004425d800b08ae119c0c08013080a043400480010d5e0084152846b0baa0502010c0691681004e0ad8011032601c425d800b001202f40bd830906ce060421d80fd0ab6004c15380210c26149414e815c8043156c52c85ed014e15b45b2841f0041004e2ad84bb08ae11ac3648c9b023617c41a281ed14b2029c2b680f70825003612980d48013000c2b1801106be1bca001c011030200340c8836100062e5c1eb8d7315de108c09b85750026186453f81c3009e30540958bbc8007003400180b3030215d404e814d0012048c0b7802305be17bc30b88a6804700340c081910aea027405984ff00220b040048123000605bc22c800b06ea008c67f80328047053406f84db041229045398a16801300340c080390aea02740088191029a0b0405984ff0ab2000c2088125017a02841a080ad15162e9c30a8617082a107c21085d30b9e17bc5878061114a12341798453001607c404182a502160bbc1868023001205f4104822109b6285a041ca8908fe05541cf4061816602840a682de80b333fc08c404d99fe068201cc1810aea004a00bc0d504a6049a009c0b300e2115400681910022060404e84ff184e005a006c011000602cc0c0800d009a35cc671806100e100360c085750166020c03884ad010a0034086840503320582006c085002202cc0418071095a0034001836105823724005801d00720aec06e817700260b1c02c40858106003400880b302b605e420282bb021a0b046e48039803a145401c4083802206540c0400d8022064c008800301660604038800d1ae6338c030c2a5021a1014092805b095a128c2f981b0801b00440598071095a000c0c080610016020c00680bf0582007428a8039057605e406e817502c2052420a8dd30df9020e08684050332020c05e406180e202cc030810d080a02f40868405095a060420e816100b50186006846500c1000e0018011030215d40ad8405021a02fc064403989aa255c5204003810a00e4059800300e204a41438d7e810b060401c8575016600440c88559013a13fc04f814d068202b45458615082a17cc3038b0f10be0bcc0388727010a002a04fc1810aea02740088191013e005e47b8071016613540b08415161e164c53f83dd07ae005a04fcb27006502760ad841102cd00e601c80af00ae0274593809e815f043c20880ea813f027c2088032813f02cc2ac816302b6053427f8341018502760c081910166004403884d512ae164c22a83dd07ae0b0400b841101de056a00bc0b302ce05a409184ff013a034c52082a505c6146c00b40578aea060201cc1810072043420280eb00ae016e2ba815a80af043420280b300060e8403881091b22009201cc0b30302156401c8575020a000c1d084ff00e204240008184807306042ba801100020a540c4803903ea063a01cc05b0071009600080a8802300040088025081e33d2012ccc50023009c0088cff01aa103c08a401182ca103c04f40038302064c0c584670a3e02cc0318097029a02c40be802500ae002c28a8459015e04741608559090e17fc2f786070c2e36545d78db50a4a06a4179833b04060c6c18b8a4108ee2784001898f03be169a001c003002207240a7411d88b22bbc17985590e922eba057c0b308b205340c5818105720474577842306c62e4c1ed83a905e62f5c19d82cf05a611440578998823b065c059405780ae0472012c4f9004a0072058c0630326062c28f84db0162007428f84db029a02cc0c0818b0016145408f8aef058229040cbc197081e028208fc0b308b2147c26d814d05e629fc5eb8a41059e0aec52783db023d064e0c08193032b06ac052839e83270abc0c08269004e018c0b283dd080a2d6c08641818302009c0ca418199fe064c00082530202102c05440e3804e038a0bfc02901b503ee115822901f504c601380c4801f02dc0db8575001e00340bf858118dd003e00081b70aea003c6648180801f003c09841a387ce06020d0c02701bd067e013809e82ff0514006817e828b051403186ad00e5067612980fa8337100c0864111820210240b640bf9a92018a005c00100160442025c3230165002e0138253017e33fc005401580960052014c04b0051019602580648227012c08940e78096039a07ec04b01f903fe02580fe8047012c01140a1809602820ccc04b0f4502ce02580b28117012c0454039809600e2072c04b01c9065e0258926832b012c0ce41238096048a0c9c04b1881064602586fa831f012c39e418b80961b7200ec04b0039062602586b4830f012c1ea418580961ac20c1c04b19d106060258cfa82ff012c626417b8096191a0bcc04b127d05de02588ca82eb012c42b41738096238a0b8c04b1125))) (q (q (ReplayFast.packedGroup 6 0x94000800f000e003400140078012005400140018006001c0008018800f001c010800e800f004c00780010032001c6c6802f001e00740ba812102020394247841b077218f431f85bd0bc214fc3b4400780020064009800f002e001a00cc00f0b02002200bc00f003a060c0468577002600ac017807b00fe2882000c013002a00a40004007802e006419b8006800308c4007801d0002023c00f817f02020624016402980520054007802f003a00c41178577028e199c00c8143011a060c1f183d1146d00a600a8231001e002c0a28071002608c400f823100a2003c00e80991aa60a940d78028805b01c4115855b001e2b0407483ff0c7a00b404c803d012500be001801300e2003c00e800100c61abc0c4802f02a6023c00f8009022e00fc01b822d02020444560863d057616f4059802d051100fe004817e805f003c001806300ee004c0008189003a1abc11880fb002a023c00f8101158203a431e85bd08122edc01980c7057602cc0168c2d02fd00b60d683ff005a002a012c00f152a018a00dc4090201006600e8099004a020400bc025009d003e0018001001e005c11880a3016e005c11880c9002e03ec00c81890036094c07a806b080210340738170803702dc00b8253081a05c400d80150aed00660ce8017802e003c00c8120805b00942308afb09ea13e40d48106802f054c13980b7022a045c00480db00a6005a015c0010311008e2ba80fe803f0484000819c800b0014001401d827a000a00cccff01c5003e007802b0026001402a8577001a004c02a8577016a018a009c0230026007c00c801c803f008c0028091005a1fb400f402d804615dc00780050122023401f82c100ea008c0078183011a00bc2bb80050122119453781c3110603340818d4f11be14ac016814301e500fe0118577000a27f4048402f804615dc002809113fa00f2009c0050122068c0094023801e008c015c4010039008e002802180e200dc0314013802629ba00fc1c3020629ba00ec12f033d0066200800f802629bc4b9800f003e15d4010804100760a0c14288ff01122a4466b813b03520a1c00c85750046222400e40238132337a010c00f003e001414288ff060606f405d8a91161a01c4076857f08fd007e021801f00820bcc010832d06620a0c4b3800b050e18946a080b2801f00145378090800b003c2ba802b019a004c6bf809b0046002c022802f0522052c04a8987000a0894078846518fa1c7c0b58a2f133e0dcc026813500f900be3028c7c804700ac0078d7f01360a1c00980cd0aea008c03880010b522eb402c803f005e1abc02382f509fa2d8455e8b64808f115c023817102d2015c31f813306ba17d402d403f880600fa02dc0df19fe002202cc02b001e35fc04d80cd000216a45d685750026100c0b3404780ae32040b8404581ae370a015c00f01c203b4011800f050a076411d8015001100760058071016600742ac8c1e801f003c2bb402380b2017459380230056016409f8319003602cc00e85150806011401f802f0581011601f802f147e05a201fc40102e500ae02c813f0632002c5938009003610540158045085200fc02380b308b2100c0b4808b06ba18fc2fa806d02e1011e09f832302b2333a01fc02b066e0ccc2148043007e0114222841500b204fc18c800b003606a40238323044a016c201805680b70c8c201816900b601bc4d94047801602cc00e84590806139455e808a8057018459381b7050a0334023802b01b2078a030cb2703660a040fb80d903bd017600d81a280b7059c10680de80b3004c663404180260102007c00f160e04b202bc4fd02cd01461ff8100807b02cc2568070802f00f400b404f81320172026c3e706c901061fd810c80770ff4086402585fa0432010c2ff0219007e212810c8033108c086401381a20432008c3dd019d002600480c9038e000c2ba80190075002600480030026000c0048011168e048401084f9003e01c401882fd17722434152833b0976148c30a86130be616f452c805108d5004600880028043000c4b580118a3e00f4005801f00e212ec008804102d9004e0b68409081a04040a8811480130434009800912d6002a009c10d0026002c004c01f00e2000c2008403022a05b4004804080270084080810d003e01c401280b3080605b4026841d02ea00bc009404d997a019c6418002804b13e40108101021a14442898025005e05d42ad841d0ada000c201863d0c822c340b685e50af235b400480c70a462d0c19d82f312190096009810c80430ffc086401f827e032400f83230261007e0598021003e147c043800b004a031427f851f030e0302012c0b30016116427f816d009a05d4201810d009e190462a8415004a057c5878deb05e60d045eb404f8bfa2292026c16d0336102408085b10005008600f816d00420096206811480470c8c03940218042008c1b080250073131c0314025804600bc0ba855b02420a2c00f816d0aea03241a0832f12d6056427c8deb174d008e00f819b02d9008609c8576803f006c0014017801604846cd80168033036c2ba81448027100408a401189760d0415586c90016004c00840178002045a009c28705162c1c090401189760d04613853d174d003605c8062801337a425d80708007000c00484110066000c00484110099002602c80168007018c00c800b0026) (ReplayFast.packedGroup 2 0x23a008c0230019002e2ad828b0016000c000802716c218f42de8279018e004c20e840307da037c69b804a800b000c002801e801b000c000813f0aed000e0128002800f004403140038006000402a8577001e001c0064013801e026402487610075001e000800f014a01ca000c025000e006c0008032800f)) (q (ReplayFast.packedGroup 1 0x34001800f000a001c004805f007100260038001000600d40024007801e00040fa8002800b0004006800f000e000c004800f003a001411580110016) (ReplayFast.packedGroup 0 0x8003164e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25481 : (runProg 6 (evenMask 217) (s25481,get4 s25481 0) p25481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h66 h81 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s25481 := ⟨⟨⟨⟨⟨⟨(R u1 Z36 1),Z5307,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z7671,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 (R u46 Z2354 46) 62),Z3787⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z5415 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2612 u118 118) u122 122),Z4776⟩,⟨⟨(R u71 Z742 71),(R Z5745 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1919 u69 69) u97 97),(R u63 Z2833 63),Z4944⟩,⟨⟨(R u28 Z975 28),Z6856,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2189,Z3373,Z5095⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1230 u96 96),Z7779,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u63 Z2420 63),Z3837⟩,⟨⟨(R u28 Z562 28),(R Z5471 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,(R u32 (R u28 Z1623 28) 32),Z2663,(R Z4811 u124 124)⟩,⟨⟨Z791,(R Z5772 u124 124),Z791,Z791⟩,Z1977,Z2888,Z4963⟩,⟨⟨(R Z1018 u92 92),Z7020,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2233,Z3501,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5376,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7832,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u46 Z2465 46),Z3884⟩,⟨⟨(R Z596 u92 92),(R Z5501 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),Z2681,Z4877⟩,⟨⟨Z864,Z5817,Z864,Z864⟩,(R u36 Z2042 36),(R u57 Z2945 57),Z5031⟩,⟨⟨Z1064,Z7419,Z1064,Z1064⟩,Z2252,Z3594,Z5201⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5394,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 (R u28 Z1405 28) 32),(R u121 Z2544 121),Z4742⟩,⟨⟨(R Z673 u30 30),Z5714,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u36 Z1833 36),Z2735,Z4911⟩,⟨⟨Z905,(R Z5866 u124 124),Z905,Z905⟩,(R u121 Z2115 121),(R u57 Z3034 57),Z5073⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7551,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2292 u100 100) u124 124),Z3719,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1195,Z7702,Z1195,Z1195⟩,(R u62 (R u46 Z2362 46) 62),Z3805⟩,⟨⟨Z514,Z5454,Z514,Z514⟩,(R u32 Z1554 32),Z2635,Z4788⟩,⟨⟨(R u71 Z749 71),Z5754,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1924,Z2854,Z4948⟩,⟨⟨Z982,Z6864,Z982,Z982⟩,Z2212,Z3384,(R Z5100 u124 124)⟩⟩,⟨⟨⟨Z270,Z5363,Z270,Z270⟩,⟨(R u57 Z1239 57),Z7798,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2432,Z3859⟩,⟨⟨Z573,(R Z5479 u124 124),Z573,Z573⟩,(R u36 Z1723 36),Z2667,Z4859⟩,⟨⟨Z802,Z5780,Z802,Z802⟩,(R u71 Z2012 71),(R (R Z2904 u54 54) u64 64),Z5003⟩,⟨⟨Z1023,Z7092,Z1023,Z1023⟩,Z2237,Z3527,(R Z5176 u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5380 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1388 u89 89) u92 92),Z7846,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2489,(R Z4115 u124 124)⟩,⟨⟨Z609,(R Z5549 u124 124),Z609,Z609⟩,(R u36 Z1820 36),(R u36 Z2685 36),Z4885⟩,⟨⟨Z882,(R Z5833 u124 124),Z882,Z882⟩,Z2059,(R u121 Z2955 121),Z5036⟩,⟨⟨Z1077,Z7441,Z1077,Z1077⟩,(R u36 Z2256 36),Z3617,(R Z5206 u124 124)⟩⟩,⟨⟨⟨Z440,Z5399,Z440,Z440⟩,(R u28 Z1410 28),Z2570,Z4753⟩,⟨⟨Z689,Z5725,Z689,Z689⟩,(R u36 Z1837 36),(R (R Z2744 u54 54) u61 61),Z4917⟩,⟨⟨(R Z938 u17 17),Z6744,(R Z938 u17 17),(R Z938 u17 17)⟩,(R u46 Z2143 46),(R (R Z3069 u124 124) u127 127),Z5079⟩,⟨⟨(R u7 Z1135 7),Z7563,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u46 Z2297 46),Z3742,Z5269⟩⟩⟩,⟨⟨⟨⟨Z162,Z5320,Z162,Z162⟩,⟨Z1209,Z7708,Z1209,Z1209⟩,(R u62 (R u46 Z2368 46) 62),Z3823⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5458,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1590,Z2644,Z4792⟩,⟨⟨(R u32 Z768 32),(R Z5759 u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,Z1954,Z2863,Z4955⟩,⟨⟨(R u28 Z990 28),Z6874,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2217,Z3427,Z5138⟩⟩,⟨⟨⟨Z293,Z5367,Z293,Z293⟩,⟨Z1288,Z7813,Z1288,Z1288⟩,(R Z2448 u127 127),Z3864⟩,⟨⟨Z579,(R Z5486 u124 124),Z579,Z579⟩,(R (R (R Z1760 u66 66) u97 97) u100 100),(R u36 Z2672 36),Z4865⟩,⟨⟨(R Z809 u96 96),(R Z5786 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u71 Z2019 71),(R u128 Z2913 128),Z5008⟩,⟨⟨(R u81 Z1050 81),Z7172,(R u81 Z1050 81),(R u81 Z1050 81)⟩,Z2241,Z3563,Z5184⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5385,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1393 u89 89),Z7852,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R Z2502 u110 110),Z4297⟩,⟨⟨Z635,(R Z5575 u124 124),Z635,Z635⟩,(R u36 Z1824 36),Z2699,(R Z4892 u124 124)⟩,⟨⟨(R u81 Z891 81),(R Z5845 u124 124),(R u81 Z891 81),(R u81 Z891 81)⟩,(R Z2077 u100 100),Z3018,Z5047⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7473,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u36 Z2260 36),Z3656,(R Z5220 u124 124)⟩⟩,⟨⟨⟨Z459,Z5404,Z459,Z459⟩,(R u28 Z1418 28),(R (R Z2586 u54 54) u58 58),Z4761⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5730 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1842 36),(R (R Z2767 u118 118) u125 125),Z4927⟩,⟨⟨(R u81 Z947 81),Z6807,(R u81 Z947 81),(R u81 Z947 81)⟩,Z2164,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5083⟩,⟨⟨(R u7 Z1146 7),Z7608,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2334,Z3775,Z5277⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z5324,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1221,Z7717,Z1221,Z1221⟩,(R u63 Z2404 63),Z3829⟩,⟨⟨(R u28 Z549 28),Z5467,(R u28 Z549 28),(R u28 Z549 28)⟩,(R (R Z1603 u96 96) u127 127),Z2651,Z4796⟩,⟨⟨(R u32 Z778 32),Z5764,(R u32 Z778 32),(R u32 Z778 32)⟩,(R Z1972 u110 110),(R Z2875 u127 127),Z4959⟩,⟨⟨Z1008,Z6880,Z1008,Z1008⟩,Z2225,Z3489,Z5149⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5371 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7828,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2453 u127 127),Z3880⟩,⟨⟨Z590,Z5494,Z590,Z590⟩,Z1765,Z2677,Z4871⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R Z5805 u124 124),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,Z2024,(R u128 Z2924 128),Z5015⟩,⟨⟨(R u81 Z1056 81),Z7373,(R u81 Z1056 81),(R u81 Z1056 81)⟩,(R u36 Z2247 36),Z3586,Z5197⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5390,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u32 (R u28 Z1399 28) 32),(R u57 Z2518 57),(R Z4581 u124 124)⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z5709,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,(R u36 Z1828 36),(R (R Z2716 u100 100) u124 124),Z4904⟩,⟨⟨(R u81 Z897 81),(R Z5855 u124 124),(R u81 Z897 81),(R u81 Z897 81)⟩,Z2083,(R u63 (R u57 Z3029 57) 63),Z5057⟩,⟨⟨Z1108,Z7508,Z1108,Z1108⟩,Z2272,Z3708,Z5228⟩⟩,⟨⟨⟨Z482,Z5409,Z482,Z482⟩,(R (R Z1470 u30 30) u61 61),(R (R Z2607 u118 118) u122 122),Z4768⟩,⟨⟨(R u71 Z733 71),Z5739,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1899,Z2825,Z4937⟩,⟨⟨(R u81 Z954 81),Z6834,(R u81 Z954 81),(R u81 Z954 81)⟩,(R (R Z2183 u110 110) u122 122),Z3335,Z5091⟩,⟨⟨(R u71 Z1165 71),Z7628,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2344 u110 110) u125 125),Z3782,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z5308 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z7683,Z1182,Z1182⟩,(R u62 (R u46 Z2356 46) 62),Z3789⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5421,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2613,(R Z4782 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5748 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1920 u69 69) u97 97),(R u63 Z2834 63),Z4945⟩,⟨⟨(R u28 Z978 28),Z6858,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2190,Z3375,Z5096⟩⟩,⟨⟨⟨Z247,Z5335,Z247,Z247⟩,⟨(R Z1232 u96 96),Z7781,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2428,Z3839⟩,⟨⟨(R u28 Z563 28),Z5473,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2664,(R Z4824 u124 124)⟩,⟨⟨Z795,Z5774,Z795,Z795⟩,(R u7 Z1986 7),(R (R Z2899 u54 54) u64 64),(R Z4964 u124 124)⟩,⟨⟨(R Z1020 u92 92),Z7036,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2234,Z3503,(R Z5163 u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5377,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z7842,Z1341,Z1341⟩,Z2485,Z3885⟩,⟨⟨(R Z597 u92 92),(R Z5504 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1816 u67 67) u100 100),(R u36 Z2682 36),Z4879⟩,⟨⟨Z875,(R Z5821 u124 124),Z875,Z875⟩,(R u36 Z2047 36),(R u57 Z2946 57),Z5032⟩,⟨⟨(R u81 Z1067 81),Z7436,(R u81 Z1067 81),(R u81 Z1067 81)⟩,(R u36 Z2253 36),Z3596,Z5202⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5395 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u32 (R u28 Z1406 28) 32),(R u121 (R u81 Z2548 81) 121),Z4743⟩,⟨⟨Z679,(R Z5715 u124 124),Z679,Z679⟩,(R u36 Z1834 36),(R (R Z2740 u54 54) u61 61),Z4913⟩,⟨⟨Z908,(R Z5869 u124 124),Z908,Z908⟩,(R u121 Z2121 121),(R u121 Z3058 121),Z5074⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7553,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2293 u100 100) u124 124),Z3722,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1197 32),Z7704,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u62 (R u46 Z2364 46) 62),Z3806⟩,⟨⟨Z525,Z5455,Z525,Z525⟩,(R u63 (R u32 Z1557 32) 63),Z2637,Z4789⟩,⟨⟨(R u71 Z751 71),Z5755,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u46 Z1942 46),Z2855,Z4949⟩,⟨⟨(R u28 Z984 28),Z6865,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2213,Z3385,Z5105⟩⟩,⟨⟨⟨Z287,Z5364,Z287,Z287⟩,⟨(R u57 Z1242 57),Z7799,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2434,Z3860⟩,⟨⟨Z574,Z5481,Z574,Z574⟩,(R u36 Z1724 36),Z2668,Z4860⟩,⟨⟨(R Z805 u96 96),(R Z5781 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u71 Z2013 71),(R u128 Z2909 128),Z5005⟩,⟨⟨Z1025,Z7163,Z1025,Z1025⟩,Z2238,Z3528,Z5178⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5382,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1389 u89 89) u92 92),Z7848,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u128 Z2497 128),Z4131⟩,⟨⟨Z615,(R Z5557 u124 124),Z615,Z615⟩,(R u36 Z1821 36),(R u36 Z2686 36),(R Z4887 u124 124)⟩,⟨⟨Z883,(R Z5835 u124 124),Z883,Z883⟩,Z2070,(R u121 Z2956 121),(R Z5040 u124 124)⟩,⟨⟨Z1079,Z7443,Z1079,Z1079⟩,(R u36 Z2257 36),Z3619,Z5208⟩⟩,⟨⟨⟨Z452,Z5400,Z452,Z452⟩,(R u32 (R u28 Z1411 28) 32),(R (R Z2581 u54 54) u58 58),Z4758⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5727,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u36 Z1838 36),Z2761,(R Z4919 u124 124)⟩,⟨⟨Z942,Z6760,Z942,Z942⟩,(R u46 Z2147 46),(R (R Z3092 u58 58) u64 64),Z5080⟩,⟨⟨(R u7 Z1141 7),Z7564,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u46 Z2299 46),Z3743,Z5270⟩⟩⟩,⟨⟨⟨⟨Z184,Z5321,Z184,Z184⟩,⟨Z1212,Z7713,Z1212,Z1212⟩,(R u46 Z2370 46),Z3826⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z5462 u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1591,Z2645,Z4793⟩,⟨⟨(R u32 Z770 32),Z5761,(R u32 Z770 32),(R u32 Z770 32)⟩,Z1957,Z2864,Z4956⟩,⟨⟨Z1000,Z6876,Z1000,Z1000⟩,Z2219,Z3452,Z5141⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5368,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u28 Z1290 28),Z7823,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2450 u127 127),Z3866⟩,⟨⟨Z581,Z5488,Z581,Z581⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2673,(R Z4866 u124 124)⟩,⟨⟨(R Z810 u96 96),(R Z5794 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u71 Z2021 71),(R u128 Z2921 128),Z5009⟩,⟨⟨Z1051,Z7247,Z1051,Z1051⟩,Z2242,Z3564,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5386,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u32 (R u28 Z1395 28) 32),Z2507,Z4299⟩,⟨⟨Z641,(R Z5579 u124 124),Z641,Z641⟩,(R u36 Z1825 36),Z2705,(R Z4896 u124 124)⟩,⟨⟨(R u81 Z892 81),(R Z5848 u124 124),(R u81 Z892 81),(R u81 Z892 81)⟩,(R Z2079 u100 100),(R u63 (R u57 Z3019 57) 63),(R Z5049 u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7484,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2261,Z3661,Z5224⟩⟩,⟨⟨⟨Z466,Z5405,Z466,Z466⟩,Z1447,Z2589,Z4762⟩,⟨⟨Z705,Z5732,Z705,Z705⟩,Z1871,(R (R Z2769 u118 118) u125 125),Z4931⟩,⟨⟨Z948,Z6816,Z948,Z948⟩,Z2166,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5084⟩,⟨⟨(R u71 Z1158 71),Z7616,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2336,Z3776,(R Z5283 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5325 u124 124),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1224,Z7726,Z1224,Z1224⟩,(R u63 Z2407 63),Z3830⟩,⟨⟨(R u28 Z554 28),Z5468,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1604 u96 96) u127 127),Z2660,(R Z4797 u124 124)⟩,⟨⟨Z780,Z5765,Z780,Z780⟩,(R (R Z1974 u110 110) u118 118),(R Z2876 u127 127),Z4960⟩,⟨⟨Z1012,Z6883,Z1012,Z1012⟩,Z2226,Z3495,Z5150⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5373,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7829,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,Z2454,Z3881⟩,⟨⟨(R Z593 u92 92),Z5496,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u36 Z1773 36),(R u36 Z2678 36),Z4872⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R Z5809 u124 124),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,Z2030,(R Z2927 u118 118),Z5017⟩,⟨⟨Z1058,Z7397,Z1058,Z1058⟩,Z2248,Z3589,Z5198⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5391,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 (R u28 Z1400 28) 32),(R u121 Z2535 121),Z4733⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5710,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u36 Z1829 36),(R (R Z2717 u100 100) u124 124),Z4905⟩,⟨⟨(R u81 Z899 81),(R Z5858 u124 124),(R u81 Z899 81),(R u81 Z899 81)⟩,(R u57 Z2086 57),(R u63 (R u57 Z3030 57) 63),Z5065⟩,⟨⟨Z1114,Z7520,Z1114,Z1114⟩,Z2275,Z3710,Z5230⟩⟩,⟨⟨⟨Z485,(R Z5410 u124 124),Z485,Z485⟩,(R (R Z1471 u30 30) u61 61),(R (R Z2608 u118 118) u122 122),Z4769⟩,⟨⟨(R u71 Z736 71),Z5740,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1900,Z2826,Z4941⟩,⟨⟨(R u81 Z958 81),Z6837,(R u81 Z958 81),(R u81 Z958 81)⟩,(R (R Z2185 u110 110) u122 122),Z3351,Z5092⟩,⟨⟨(R u71 Z1169 71),Z7632,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2345 u110 110) u125 125),Z3783,(R Z5296 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),(R Z5310 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1191 32),Z7687,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u62 (R u46 Z2358 46) 62),Z3801⟩,⟨⟨(R Z492 u66 66),Z5425,(R Z492 u66 66),(R Z492 u66 66)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2632,Z4784⟩,⟨⟨(R u71 Z746 71),(R Z5750 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1922 u69 69) u97 97),(R u63 Z2836 63),Z4946⟩,⟨⟨(R u28 Z979 28),Z6859,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2198,Z3378,Z5097⟩⟩,⟨⟨⟨Z268,Z5336,Z268,Z268⟩,⟨(R Z1233 u96 96),Z7783,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2429,Z3854⟩,⟨⟨(R u28 Z565 28),Z5474,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1712,Z2665,Z4850⟩,⟨⟨Z797,(R Z5777 u124 124),Z797,Z797⟩,(R u71 Z2007 71),(R (R Z2900 u54 54) u64 64),(R Z4977 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z7038,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2235,Z3505,Z5165⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5378,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1349 28),Z7843,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u128 Z2486 128),Z3886⟩,⟨⟨(R Z598 u92 92),(R Z5506 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1817 u67 67) u97 97),(R u36 Z2683 36),Z4880⟩,⟨⟨Z877,(R Z5826 u124 124),Z877,Z877⟩,(R u36 Z2049 36),(R u57 Z2947 57),Z5033⟩,⟨⟨(R Z1073 u69 69),Z7437,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2254,Z3615,Z5203⟩⟩,⟨⟨⟨Z386,Z5397,Z386,Z386⟩,(R u32 (R u28 Z1407 28) 32),(R u121 (R u81 Z2551 81) 121),(R Z4749 u124 124)⟩,⟨⟨Z680,Z5717,Z680,Z680⟩,(R u36 Z1835 36),(R (R Z2741 u54 54) u61 61),Z4914⟩,⟨⟨(R Z916 u66 66),Z6731,(R Z916 u66 66),(R Z916 u66 66)⟩,(R (R Z2131 u73 73) u97 97),(R u121 Z3059 121),Z5077⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7557,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2294 u100 100) u124 124),Z3735,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u32 Z1200 32),Z7705,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u62 (R u46 Z2365 46) 62),Z3808⟩,⟨⟨Z529,Z5456,Z529,Z529⟩,(R u63 (R u32 Z1560 32) 63),Z2638,Z4790⟩,⟨⟨Z754,Z5757,Z754,Z754⟩,(R Z1947 u54 54),Z2857,(R Z4950 u124 124)⟩,⟨⟨(R u28 Z987 28),Z6867,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2214,Z3386,Z5108⟩⟩,⟨⟨⟨Z288,Z5365,Z288,Z288⟩,⟨(R u57 Z1248 57),Z7801,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2438,Z3861⟩,⟨⟨Z576,Z5482,Z576,Z576⟩,(R u36 Z1726 36),(R u36 Z2669 36),Z4861⟩,⟨⟨(R Z807 u96 96),Z5783,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u71 Z2016 71),Z2911,Z5006⟩,⟨⟨Z1032,Z7167,Z1032,Z1032⟩,Z2239,Z3530,Z5180⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5383,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1390 u89 89) u92 92),Z7849,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u128 Z2499 128),(R Z4183 u124 124)⟩,⟨⟨Z628,(R Z5564 u124 124),Z628,Z628⟩,(R u36 Z1822 36),Z2693,Z4889⟩,⟨⟨(R Z885 u17 17),Z5838,(R Z885 u17 17),(R Z885 u17 17)⟩,Z2071,(R u121 Z2961 121),Z5042⟩,⟨⟨Z1082,Z7457,Z1082,Z1082⟩,Z2258,Z3620,Z5212⟩⟩,⟨⟨⟨Z453,(R Z5401 u124 124),Z453,Z453⟩,(R u32 (R u28 Z1412 28) 32),(R (R Z2582 u54 54) u58 58),Z4759⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5728,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u36 Z1839 36),Z2764,Z4921⟩,⟨⟨(R u81 Z944 81),Z6782,(R u81 Z944 81),(R u81 Z944 81)⟩,(R u46 Z2154 46),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5081⟩,⟨⟨(R u7 Z1143 7),Z7566,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u46 Z2304 46),Z3756,Z5274⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5322,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1215,Z7714,Z1215,Z1215⟩,Z2401,Z3827⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5465,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,(R (R Z1601 u96 96) u127 127),Z2646,Z4794⟩,⟨⟨(R u32 Z774 32),Z5762,(R u32 Z774 32),(R u32 Z774 32)⟩,Z1963,(R Z2872 u127 127),Z4957⟩,⟨⟨Z1003,Z6878,Z1003,Z1003⟩,Z2221,Z3469,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5369,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u28 Z1291 28),Z7825,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2451 u127 127),Z3868⟩,⟨⟨Z583,Z5490,Z583,Z583⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),(R u36 Z2674 36),Z4868⟩,⟨⟨(R u81 (R u65 Z840 65) 81),Z5796,(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,(R u71 Z2022 71),(R u128 Z2922 128),(R Z5010 u124 124)⟩,⟨⟨Z1053,Z7268,Z1053,Z1053⟩,(R u36 Z2244 36),Z3566,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5387,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1396 28),(R u57 Z2509 57),(R Z4307 u124 124)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5582 u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u36 Z1826 36),(R (R Z2713 u100 100) u124 124),(R Z4899 u124 124)⟩,⟨⟨(R u81 Z894 81),(R Z5850 u124 124),(R u81 Z894 81),(R u81 Z894 81)⟩,(R Z2081 u100 100),(R u57 Z3020 57),(R Z5052 u124 124)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7488,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u36 Z2262 36),Z3672,Z5225⟩⟩,⟨⟨⟨Z478,(R Z5406 u124 124),Z478,Z478⟩,Z1461,Z2596,Z4763⟩,⟨⟨(R u7 Z716 7),(R Z5736 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1879,(R (R Z2770 u118 118) u125 125),Z4932⟩,⟨⟨Z950,Z6831,Z950,Z950⟩,Z2171,(R u128 (R u126 Z3304 126) 128),Z5085⟩,⟨⟨(R u71 Z1161 71),Z7623,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2339,Z3778,Z5285⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1227,Z7729,Z1227,Z1227⟩,(R u63 Z2413 63),Z3833⟩,⟨⟨(R u28 Z556 28),Z5469,(R u28 Z556 28),(R u28 Z556 28)⟩,(R u32 (R u28 Z1611 28) 32),Z2661,Z4807⟩,⟨⟨Z785,(R Z5766 u124 124),Z785,Z785⟩,(R (R Z1975 u110 110) u118 118),(R Z2877 u127 127),Z4961⟩,⟨⟨Z1015,Z7001,Z1015,Z1015⟩,Z2228,Z3498,Z5151⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5374,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z7830,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,(R u46 Z2455 46),Z3882⟩,⟨⟨Z594,(R Z5497 u124 124),Z594,Z594⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z2679,Z4873⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R Z5812 u124 124),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,(R u36 Z2036 36),(R u57 Z2939 57),(R Z5019 u124 124)⟩,⟨⟨(R u81 Z1060 81),Z7407,(R u81 Z1060 81),(R u81 Z1060 81)⟩,(R u36 Z2250 36),Z3591,Z5199⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5392,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u28 Z1401 28) 32),(R u121 Z2538 121),Z4735⟩,⟨⟨Z652,Z5711,Z652,Z652⟩,(R u36 Z1831 36),(R (R Z2718 u100 100) u124 124),Z4906⟩,⟨⟨Z901,(R Z5860 u124 124),Z901,Z901⟩,(R u57 Z2095 57),(R u63 (R u57 Z3031 57) 63),Z5069⟩,⟨⟨(R Z1123 u94 94),Z7531,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2281,Z3713,Z5231⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),Z5412,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1472 u30 30) u61 61),(R Z2610 u122 122),Z4774⟩,⟨⟨(R u71 Z739 71),(R Z5741 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1905,(R u63 Z2827 63),Z4942⟩,⟨⟨Z970,Z6848,Z970,Z970⟩,(R (R Z2187 u110 110) u122 122),Z3353,Z5093⟩,⟨⟨(R u71 Z1171 71),Z7652,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2346 u110 110) u125 125),Z3784,(R Z5301 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z45 1),Z5313,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1193 32),Z7701,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u62 (R u46 Z2360 46) 62),Z3803⟩,⟨⟨Z493,(R Z5429 u124 124),Z493,Z493⟩,Z1553,Z2634,Z4785⟩,⟨⟨(R u71 Z748 71),Z5753,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1923 u69 69) u97 97),Z2852,Z4947⟩,⟨⟨(R u28 Z981 28),Z6861,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2210,Z3382,Z5099⟩⟩,⟨⟨⟨Z269,(R Z5338 u124 124),Z269,Z269⟩,⟨(R Z1234 u96 96),Z7796,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2431,Z3858⟩,⟨⟨(R u28 Z566 28),Z5475,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u36 Z1715 36),Z2666,(R Z4857 u124 124)⟩,⟨⟨Z799,Z5779,Z799,Z799⟩,(R u71 Z2010 71),(R (R Z2902 u54 54) u64 64),Z5002⟩,⟨⟨(R Z1022 u92 92),Z7078,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2236,Z3519,(R Z5170 u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5379,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1386,Z7844,Z1386,Z1386⟩,(R u128 Z2488 128),(R Z4113 u124 124)⟩,⟨⟨Z599,(R Z5540 u124 124),Z599,Z599⟩,(R u36 Z1819 36),Z2684,(R Z4881 u124 124)⟩,⟨⟨Z879,(R Z5830 u124 124),Z879,Z879⟩,Z2058,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5034 u124 124)⟩,⟨⟨Z1076,Z7440,Z1076,Z1076⟩,Z2255,Z3616,Z5204⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5398,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1409 28),Z2560,Z4752⟩,⟨⟨Z683,(R Z5723 u124 124),Z683,Z683⟩,(R u36 Z1836 36),(R (R Z2743 u54 54) u61 61),Z4915⟩,⟨⟨Z917,Z6733,Z917,Z917⟩,Z2136,(R u121 Z3060 121),Z5078⟩,⟨⟨(R u7 Z1132 7),Z7561,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3739,Z5268⟩⟩⟩,⟨⟨⟨⟨Z141,Z5319,Z141,Z141⟩,⟨(R u32 Z1202 32),Z7707,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u62 (R u46 Z2367 46) 62),Z3809⟩,⟨⟨Z538,Z5457,Z538,Z538⟩,(R u63 Z1566 63),Z2640,Z4791⟩,⟨⟨Z758,Z5758,Z758,Z758⟩,Z1951,Z2858,Z4952⟩,⟨⟨(R u28 Z988 28),Z6868,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2216,Z3418,(R Z5113 u124 124)⟩⟩,⟨⟨⟨Z289,Z5366,Z289,Z289⟩,⟨(R u57 Z1254 57),Z7808,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2440,Z3862⟩,⟨⟨Z577,Z5484,Z577,Z577⟩,Z1755,Z2671,Z4864⟩,⟨⟨(R Z808 u96 96),(R Z5784 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u71 Z2018 71),(R u128 Z2912 128),Z5007⟩,⟨⟨(R Z1046 u17 17),Z7169,(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2240,Z3534,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5384,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1391 u89 89) u92 92),Z7851,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u128 Z2500 128),Z4255⟩,⟨⟨Z629,(R Z5570 u124 124),Z629,Z629⟩,(R u36 Z1823 36),Z2696,Z4891⟩,⟨⟨(R Z887 u17 17),(R Z5841 u124 124),(R Z887 u17 17),(R Z887 u17 17)⟩,Z2072,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z5045 u124 124)⟩,⟨⟨Z1088,Z7458,Z1088,Z1088⟩,(R u36 Z2259 36),Z3654,Z5215⟩⟩,⟨⟨⟨Z456,Z5403,Z456,Z456⟩,(R u32 (R u28 Z1413 28) 32),(R (R Z2585 u54 54) u58 58),Z4760⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5729,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u36 Z1841 36),(R (R Z2766 u118 118) u125 125),Z4922⟩,⟨⟨(R u81 Z945 81),Z6789,(R u81 Z945 81),(R u81 Z945 81)⟩,(R Z2160 u58 58),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5082⟩,⟨⟨(R u7 Z1145 7),Z7586,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2321 u61 61),Z3763,(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5323,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1220,Z7716,Z1220,Z1220⟩,Z2402,Z3828⟩,⟨⟨Z546,Z5466,Z546,Z546⟩,(R (R Z1602 u96 96) u127 127),Z2649,Z4795⟩,⟨⟨(R u32 Z777 32),Z5763,(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R Z1971 u110 110) u118 118),(R Z2873 u127 127),Z4958⟩,⟨⟨Z1006,Z6879,Z1006,Z1006⟩,Z2223,Z3470,Z5148⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5370,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z1302 28),Z7827,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2452 u127 127),Z3875⟩,⟨⟨Z587,(R Z5492 u124 124),Z587,Z587⟩,(R (R Z1764 u66 66) u100 100),(R u36 Z2676 36),Z4869⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R Z5800 u124 124),(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,(R u71 Z2023 71),Z2923,Z5014⟩,⟨⟨(R u81 Z1054 81),Z7292,(R u81 Z1054 81),(R u81 Z1054 81)⟩,Z2245,Z3568,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5388 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1398 28),(R u57 Z2512 57),(R Z4363 u124 124)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5584 u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u36 Z1827 36),(R Z2714 u124 124),(R Z4901 u124 124)⟩,⟨⟨(R u81 Z895 81),Z5854,(R u81 Z895 81),(R u81 Z895 81)⟩,(R Z2082 u100 100),(R u57 Z3021 57),(R Z5054 u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7498,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2269,Z3677,Z5226⟩⟩,⟨⟨⟨Z479,Z5408,Z479,Z479⟩,(R (R Z1469 u30 30) u61 61),Z2602,(R Z4766 u124 124)⟩,⟨⟨(R u7 Z725 7),Z5738,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1893,(R Z2771 u125 125),(R Z4935 u124 124)⟩,⟨⟨Z952,Z6832,Z952,Z952⟩,Z2177,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R Z5086 u124 124)⟩,⟨⟨(R u71 Z1163 71),Z7627,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2342 u110 110) u125 125),Z3780,(R Z5290 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5333,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u96 96),Z7732,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u63 Z2418 63),Z3835⟩,⟨⟨(R u28 Z560 28),Z5470,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u32 (R u28 Z1612 28) 32),Z2662,Z4810⟩,⟨⟨Z788,Z5768,Z788,Z788⟩,(R (R Z1976 u110 110) u118 118),Z2878,Z4962⟩,⟨⟨(R Z1017 u92 92),Z7014,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2230,Z3500,Z5153⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5375,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z7831,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,Z2463,Z3883⟩,⟨⟨(R Z595 u92 92),Z5500,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u36 Z2680 36),(R Z4874 u124 124)⟩,⟨⟨(R (R u81 Z859 81) u89 89),(R Z5814 u124 124),(R (R u81 Z859 81) u89 89),(R (R u81 Z859 81) u89 89)⟩,(R u36 Z2041 36),(R u57 Z2941 57),(R Z5027 u124 124)⟩,⟨⟨(R u81 Z1062 81),Z7418,(R u81 Z1062 81),(R u81 Z1062 81)⟩,(R u36 Z2251 36),Z3593,Z5200⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5393,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1404 28),(R u121 (R u81 Z2542 81) 121),Z4741⟩,⟨⟨Z663,Z5713,Z663,Z663⟩,(R u36 Z1832 36),Z2719,Z4910⟩,⟨⟨Z903,(R Z5864 u124 124),Z903,Z903⟩,(R u121 Z2112 121),(R u57 Z3032 57),(R Z5071 u124 124)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z7535,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R Z2289 u100 100) u124 124),Z3716,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z5413 u124 124),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1487,(R (R Z2611 u118 118) u122 122),Z4775⟩,⟨⟨(R u71 Z740 71),Z5744,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1911,(R u63 Z2830 63),Z4943⟩,⟨⟨(R u28 Z972 28),Z6852,(R u28 Z972 28),(R u28 Z972 28)⟩,(R (R Z2188 u110 110) u122 122),Z3357,Z5094⟩,⟨⟨(R u71 Z1172 71),Z7656,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 (R u46 Z2351 46) 62),Z3786,(R Z5305 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25481 ok25481)
