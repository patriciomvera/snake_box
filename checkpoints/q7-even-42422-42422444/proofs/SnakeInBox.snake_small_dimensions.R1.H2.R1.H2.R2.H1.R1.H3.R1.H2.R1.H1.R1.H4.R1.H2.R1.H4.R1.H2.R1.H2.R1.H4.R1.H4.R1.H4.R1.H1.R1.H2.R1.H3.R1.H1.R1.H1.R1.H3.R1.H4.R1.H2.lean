import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28723 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855211866882985787432) (lf 155653) (lf 155653)) (node (lf 96768366002312) (lf 16107044954) (lf 96768366002312) (lf 96768366002312)) (node (lf 103367511432038939215151126) (lf 999895882152001584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1007675)) (node (node (lf 918828892453707908) (lf 1116985075021316136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1532083) (lf 9150593983432754987092) (lf 1532083) (lf 1532083)) (node (lf 193520556818520) (lf 693631315408535564) (lf 193520556818520) (lf 193520556818520)) (lf 3195163)) (node (node (lf 14563844233) (lf 8486340043499488362550) (lf 14563844233) (lf 14563844233)) (node (lf 11732696719070832541726) (lf 1117015861346893920) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 66527500755045) (lf 1071939182069088278) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)) (node (node (lf 11208532131) (lf 8412634134196832010298) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792527921200) (lf 8781505956480817807402) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 16107044875))) (node (node (node (lf 872488965) (lf 8633913988392851816488) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 136354877866086) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 1130514570298343492) (lf 66526963769429) (lf 66526963769429)) (lf 1810621)) (node (node (lf 1812111379) (lf 837764097147093036) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1035945568885227606) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 7969849200743446724620) (lf 15504007363) (lf 15504007363)) (lf 3162411)) (node (node (lf 102265051635858) (lf 918834385582129206) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161633475) (lf 1080992561886003306) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498250) (lf 7969741125347505913888) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3178857)) (node (node (lf 125905692598437) (lf 8412724206189379584058) (lf 125905692598437) (lf 125905692598437)) (node (lf 14832738507) (lf 1130494776270176282) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 8191237178713918963774) (lf 811059) (lf 811059)) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 9150503887250951602216) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 1080976068271882316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950553) (lf 1071978764957499486) (lf 16711950553) (lf 16711950553)) (lf 3195139)) (node (node (lf 1243039678052057092) (lf 8855355984270085161004) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8120623145) (lf 8855491115348650704982) (lf 8120623145) (lf 8120623145)) (node (lf 129757741859012) (lf 5903651740395191353366) (lf 129757741859012) (lf 129757741859012)) (lf 3506491)) (node (node (lf 88521223348365) (lf 1035927976699183158) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 1130491476527284232) (lf 13758931077) (lf 13758931077)) (node (lf 16175177963) (lf 7969759141945038684196) (lf 16175177963) (lf 16175177963)) (lf 3473779)) (node (node (lf 100616656707747) (lf 1080966173606936634) (lf 100616656707747) (lf 100616656707747)) (node (lf 1728595) (lf 1130525562998865952) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1071965570348154950) (lf 958549) (lf 958549)) (lf 128653330300956))) (node (node (node (lf 221195) (lf 92367433187368) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 9150666036628746534988) (lf 1450033) (lf 1450033)) (node (lf 53332690034775) (lf 792708308187611144) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 10256777044238822162438) (lf 8634103141776224976940) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224218816401005428890) (lf 126452293746778) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 747680008495218710) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 6375858207) (lf 9150666024534118629430) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1130494775330652172) (lf 15503777987) (lf 15503777987)) (node (lf 61030076833871) (lf 7231979452087373643814) (lf 61030076833871) (lf 61030076833871)) (lf 3506557)) (node (node (lf 7046766631) (lf 126458065109076) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623764) (lf 1130522264866586662) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781943) (lf 9150611967044938924060)))) (node (node (node (node (lf 286739) (lf 100066832859176) (lf 286739) (lf 286739)) (node (lf 10994520700901422022666) (lf 126458870415456) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 118211661586583) (lf 1071953476190060592) (lf 118211661586583) (lf 118211661586583)) (lf 958525)) (node (node (lf 647185) (lf 8633895976193365557292) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 1026937271729553492) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179297) (lf 7969732107153134878732) (lf 123710025179297) (lf 123710025179297)) (lf 3522845)) (node (node (lf 118757994446996) (lf 837769594705231926) (lf 118757994446996) (lf 118757994446996)) (node (lf 5033730115) (lf 8855491123045232099428) (lf 5033730115) (lf 5033730115)) (node (lf 66527500754985) (lf 747682207518474266) (lf 66527500754985) (lf 66527500754985)) (lf 3440993)) (node (node (lf 12013854883) (lf 918836587021303866) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1130491477466808342) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 7231979457584931782704) (lf 16175177905) (lf 16175177905)) (lf 1080992560946429959))) (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 15704506474) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564384981) (lf 1130514570432561222) (lf 14564384981) (lf 14564384981)) (lf 69826975096895)) (node (node (lf 10134659219) (lf 11543461932) (lf 10134659219) (lf 10134659219)) (node (lf 3691307031) (lf 8412724221582542372950) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 8781623033578455236620) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 12483518610) (lf 8855355989767643299894) (lf 12483518610) (lf 12483518610)) (node (lf 55531042086981) (lf 137999045009434) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444022773874507946) (lf 792721502327144480) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3457387)) (node (node (lf 11611185285) (lf 8634103149472806371386) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 1130511268944838682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8191246185913173721150) (lf 2023651) (lf 2023651)) (lf 8486340029205837201436))) (node (node (node (lf 319495) (lf 8486457129393218813992) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 9150593979034708475980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033349713947) (lf 7969687068957837836296) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 14295408787) (lf 8855392013067104190508) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1117010363788755030) (lf 1531963) (lf 1531963)) (node (lf 129757741613220) (lf 6272613643467817746454) (lf 129757741613220) (lf 129757741613220)) (lf 3277119)) (node (node (lf 8117414157133615939732) (lf 8412724203990356328502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 1130507969201946632) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 7969786163542802956324) (lf 16175177957) (lf 16175177957)) (lf 3408249)) (node (node (lf 127005875314855) (lf 13690945612) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107619411) (lf 1130500274499485732) (lf 6107619411) (lf 6107619411)) (lf 8121147479) (lf 918820091930968092))) (node (node (node (lf 24740152582149) (lf 8486529186987256873000) (lf 24740152582149) (lf 24740152582149)) (node (lf 1369121227708629008) (lf 8265105231896812109908) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 69825364451415) (lf 855758702970912776) (lf 69825364451415) (lf 69825364451415)) (lf 3211535)) (node (node (lf 14429642899) (lf 8634112148975479734316) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 1117024657037197402) (lf 4094009373) (lf 4094009373)) (node (lf 131407143526567) (lf 7969786155846221561878) (lf 131407143526567) (lf 131407143526567)) (lf 3424597)) (node (node (lf 10625756950164884652048) (lf 116560715481146) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630405) (lf 1130507969470382092) (lf 1630405) (lf 1630405)) (node (lf 13503584176538450182222) (lf 8781505954281794551846) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3408255)) (node (node (lf 2751766537) (lf 14228111444) (lf 2751766537) (lf 2751766537)) (node (lf 990910679573217476) (lf 1130500274902138922) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147497) (lf 9150620974244193681436)))) (node (node (node (node (lf 1204357) (lf 8412535045109425029160) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 15033417824) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061571222) (lf 1130514569895690302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056429)) (node (node (lf 1140957193) (lf 102266124582956) (lf 1140957193) (lf 1140957193)) (node (lf 12685041829) (lf 1035944470984310868) (lf 12685041829) (lf 12685041829)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483)) (lf 3178789)) (node (node (lf 1269787) (lf 12214550582) (lf 1269787) (lf 1269787)) (node (lf 6644392003) (lf 1117018060370149476) (lf 6644392003) (lf 6644392003)) (node (lf 66528037642281) (lf 8191210137324945391642) (lf 66528037642281) (lf 66528037642281)) (lf 3391845)) (node (node (lf 55528357437477) (lf 9150539925943575281722) (lf 55528357437477) (lf 55528357437477)) (node (lf 15705145547) (lf 1130500273559961622) (lf 15705145547) (lf 15705145547)) (node (lf 958563) (lf 8781505959779352690736) (lf 958563) (lf 958563)) (lf 8412490002516081475612))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 954875277229064268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777879) (lf 1130534361642156102) (lf 1777879) (lf 1777879)) (lf 14093884496544902398014)) (node (node (lf 10403111059) (lf 128654404042796) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 8486529212276024311894) (lf 65425170161703) (lf 65425170161703)) (node (lf 59930162520133) (lf 7010510426915794632724) (lf 59930162520133) (lf 59930162520133)) (lf 3211569)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931139) (lf 138001460928574) (lf 13758931139) (lf 13758931139)) (node (lf 7315742797) (lf 891800694129475616) (lf 7315742797) (lf 7315742797)) (lf 3375473)) (node (node (lf 8412490009117514285188) (lf 8634112156672061128762) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989319) (lf 137999044902938) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 8191327250706466537534) (lf 2056403) (lf 2056403)) (lf 837755301054070812))) (node (node (node (lf 1188959098322862084) (lf 8412679160297501147176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1958065) (lf 9150611993433217990732) (lf 1958065) (lf 1958065)) (node (lf 15101305045) (lf 7010510420318724866056) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 14295408773) (lf 9150548925446248644652) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 1117015860944044122) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616103) (lf 7305631311597431685142) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)) (node (node (lf 2214846491) (lf 8855464076158700388406) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 1130525561388253192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 855774096133701668) (lf 15906676909) (lf 15906676909)) (lf 3506553)) (node (node (lf 1035927981128999074) (lf 128656551526476) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14430134467) (lf 1130525563267301412) (lf 14430134467) (lf 14430134467)) (lf 8523800631) (lf 8634031075386093895708))) (node (node (node (lf 81000834017446539126980612) (lf 1026913082473742376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 1008922871206723668) (lf 11879686313) (lf 11879686313)) (node (lf 105785658223678075989245982) (lf 5903633720499123699724) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326223)) (node (node (lf 10805764245) (lf 8855491092258906521644) (lf 10805764245) (lf 10805764245)) (node (lf 1548461) (lf 8855464099248444571744) (lf 1548461) (lf 1548461)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295)) (lf 3408215)) (node (node (lf 15033704604) (lf 125356808634426) (lf 15033704604) (lf 15033704604)) (node (lf 14564253833) (lf 1130534357749841932) (lf 14564253833) (lf 14564253833)) (node (lf 16040943847) (lf 1071947978162110502) (lf 16040943847) (lf 16040943847)) (lf 10469212167)) (node (node (lf 57727649128457) (lf 126458199326806) (lf 57727649128457) (lf 57727649128457)) (node (lf 990910679573102740) (lf 1130512369530224682) (lf 990910679573102740) (lf 990910679573102740)) (lf 17181909238) (lf 1080949680932519964)))) (node (node (node (node (lf 1597587) (lf 819747499614322728) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 136354743648356) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1777753) (lf 104461859881022) (lf 1777753) (lf 1777753)) (lf 2105565)) (node (node (lf 3288473609) (lf 8486340038001930223660) (lf 3288473609) (lf 3288473609)) (node (lf 12617924756) (lf 9150666041026793046100) (lf 12617924756) (lf 12617924756)) (node (lf 15772459235) (lf 792710507210866700) (lf 15772459235) (lf 15772459235)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 128655075131446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 9150666050922397696102) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 972862188887408666) (lf 61030076604459) (lf 61030076604459)) (lf 3359079)) (node (node (lf 11611185315) (lf 1035930175722438714) (lf 11611185315) (lf 11611185315)) (node (lf 1495254455082893324) (lf 1130525562327777302) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 974899) (lf 999895881279586352) (lf 974899) (lf 974899)) (lf 9150359765465805717532))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 8855401037858544992332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777877) (lf 1130534361910591562) (lf 1777877) (lf 1777877)) (lf 17248952545)) (node (node (lf 14161240211) (lf 7822338316140471222316) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 8634112172065223917654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 107598678076773038304280612) (lf 7969849205141493235732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881)) (node (node (lf 10478020867438799962124) (lf 8412679167994082541622) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125907840311491) (lf 138004682154094) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194605) (lf 6494001601647080685604) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 10846928731713944436742) (lf 8855491099955487916090) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1974477) (lf 1130500274231050272) (lf 1974477) (lf 1974477)) (node (lf 1728691) (lf 8781650082664010203198) (lf 1728691) (lf 1728691)) (lf 10469720092))) (node (node (node (lf 1122437) (lf 1026913080728829992) (lf 1122437) (lf 1122437)) (node (lf 1564839) (lf 9150621000632472748108) (lf 1564839) (lf 1564839)) (node (lf 14832803997) (lf 7969759126551875895304) (lf 14832803997) (lf 14832803997)) (lf 3227913)) (node (node (lf 14295408773) (lf 94566456442924) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550665754) (lf 125352782102618) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029808365607) (lf 6493992586751244533782) (lf 61029808365607) (lf 61029808365607)) (lf 3293511)) (node (node (lf 4228112411) (lf 9150620988537844842550) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1130485979237498892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574827) (lf 7010555472807673069606) (lf 69826572574827) (lf 69826572574827)) (lf 3391869)) (node (node (lf 3288670247) (lf 117661971955796) (lf 3288670247) (lf 3288670247)) (node (lf 48933972369429) (lf 1130507971215212582) (lf 48933972369429) (lf 48933972369429)) (lf 16712130791) (lf 9150548916650155622428))) (node (node (node (lf 94568470126724) (lf 9150638995239772962856) (lf 94568470126724) (lf 94568470126724)) (node (lf 131953275011240) (lf 1117009263874228308) (lf 131953275011240) (lf 131953275011240)) (node (lf 15034212566) (lf 8781325796003048243212) (lf 15034212566) (lf 15034212566)) (lf 3211543)) (node (node (lf 14563942551) (lf 1116987274044571692) (lf 14563942551) (lf 14563942551)) (node (lf 69823216705591) (lf 1035951068054077536) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108012517094375590) (lf 7969885235038023893014) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359067)) (node (node (lf 2886000675) (lf 136351925076026) (lf 2886000675) (lf 2886000675)) (node (lf 1777801) (lf 1130494775867523092) (lf 1777801) (lf 1777801)) (node (lf 62129856946225) (lf 7231979454286396899370) (lf 62129856946225) (lf 62129856946225)) (lf 837769590141796359)) (node (node (lf 792726454291169416) (lf 14362329174) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48934106488855) (lf 1130534359763107882) (lf 48934106488855) (lf 48934106488855)) (lf 2056315) (lf 7527046293573482151976))))) (node (node (node (node (node (lf 286725) (lf 9150359772062875484200) (lf 286725) (lf 286725)) (node (lf 96768365985928) (lf 16643981402) (lf 96768365985928) (lf 96768365985928)) (node (lf 103367511405016791359471638) (lf 1130525564072607792) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2056427)) (node (node (lf 139275) (lf 100067101294636) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 8634103163766457532500) (lf 1466531) (lf 1466531)) (node (lf 1585320401457315872) (lf 7010483400919983849484) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244315)) (node (node (lf 14563942537) (lf 8633913996089433210934) (lf 14563942537) (lf 14563942537)) (node (lf 12819316918) (lf 8855473108646722584676) (lf 12819316918) (lf 12819316918)) (node (lf 57731273498665) (lf 7010483408616565243930) (lf 57731273498665) (lf 57731273498665)) (lf 3277151)) (node (node (lf 11476967587) (lf 8486421110491804434490) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130525562193559572) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192107185) (lf 8781623050071129653290) (lf 132507192107185) (lf 132507192107185)) (lf 1035945568885194763))) (node (node (node (lf 1409359877) (lf 9150422822457658785832) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 15436071014) (lf 59926672416811) (lf 59926672416811)) (node (lf 1549304248956297302) (lf 1130522266879852612) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1153058959399813308)) (node (node (lf 1812127763) (lf 112161729380396) (lf 1812127763) (lf 1812127763)) (node (lf 4228309043) (lf 1080981565830021206) (lf 4228309043) (lf 4228309043)) (node (lf 15504007331) (lf 8191210129628363997196) (lf 15504007331) (lf 15504007331)) (lf 3195179)) (node (node (lf 10470252690) (lf 8265060179407863906358) (lf 10470252690) (lf 10470252690)) (node (lf 15235375299) (lf 1117021358905032810) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234498218) (lf 747685506053357600) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359083)) (node (node (lf 11342749829) (lf 8634085135074296856634) (lf 11342749829) (lf 11342749829)) (node (lf 15906480331) (lf 1130496975293464602) (lf 15906480331) (lf 15906480331)) (node (lf 679987) (lf 8781532989073698357310) (lf 679987) (lf 679987)) (lf 7527109337371195686940))) (node (node (node (lf 13221798021) (lf 7896161319033439420456) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 1117004865827717196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040025) (lf 1130534363252768862) (lf 2040025) (lf 2040025)) (lf 3219847)) (node (node (lf 1220755) (lf 9150503889449974857772) (lf 1220755) (lf 1220755)) (node (lf 20938407976) (lf 9150639020528540401750) (lf 20938407976) (lf 20938407976)) (node (lf 129757741858980) (lf 7010456384819777716246) (lf 129757741858980) (lf 129757741858980)) (lf 3522875)) (node (node (lf 103914654638221) (lf 1053942375477100598) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369674949) (lf 1130494775062216712) (lf 15369674949) (lf 15369674949)) (node (lf 15906726117) (lf 765702103586127908) (lf 15906726117) (lf 15906726117)) (lf 3506547)) (node (node (lf 127004935774371) (lf 1116994970625966138) (lf 127004935774371) (lf 127004935774371)) (node (lf 5839167571) (lf 1130534359092019232) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1071975465952804952) (lf 2023543) (lf 2023543)) (lf 131951865233436))) (node (node (node (lf 352267) (lf 8412724196293774934056) (lf 352267) (lf 352267)) (node (lf 26941055115281) (lf 1080976069211586636) (lf 26941055115281) (lf 26941055115281)) (node (lf 69825498701915) (lf 7231979435594699227144) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 10256777044239291965446) (lf 8855464070661142249516) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 1080992560946430042) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 6494019608349008805910) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 1318945) (lf 1080963974583681078) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 1130496974353940492) (lf 15503909063) (lf 15503909063)) (node (lf 69826438324303) (lf 7969849215037097885734) (lf 69826438324303) (lf 69826438324303)) (lf 3539325)) (node (node (lf 57727112241161) (lf 128657088397396) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308434414017740820) (lf 1130525563401519142) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577650871) (lf 1026906485403975708)))) (node (node (node (node (lf 548883) (lf 7822239234749645635624) (lf 548883) (lf 548883)) (node (lf 10994736873683535806474) (lf 128657893703776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122609976533143) (lf 1130534360165761072) (lf 122609976533143) (lf 122609976533143)) (lf 892989)) (node (node (lf 253963) (lf 8855256905078282829868) (lf 253963) (lf 253963)) (node (lf 12282388627) (lf 8634112170965712289876) (lf 12282388627) (lf 12282388627)) (node (lf 15101321377) (lf 738667311682322444) (lf 15101321377) (lf 15101321377)) (lf 3178785)) (node (node (lf 118757323341960) (lf 112162400469046) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 9150639028225121796196) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 792718203792261146) (lf 66528037642341) (lf 66528037642341)) (lf 3490145)) (node (node (lf 15235080355) (lf 8265096210403906191418) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1130493676490096662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952497) (lf 7305766433879904206896) (lf 17248952497) (lf 17248952497)) (lf 92369446043676))) (node (node (node (lf 2483134469) (lf 117659019165736) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 136355548954736) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101272279) (lf 1130522267014070342) (lf 15101272279) (lf 15101272279)) (lf 69826438225983)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 7986405415) (lf 8486511197877514797142) (lf 7986405415) (lf 7986405415)) (node (lf 59930430972003) (lf 1071933684510949388) (lf 59930430972003) (lf 59930430972003)) (lf 3457325)) (node (node (lf 1286173) (lf 9150503894947532996662) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 137999447662624) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1941613) (lf 8781442900588476366880) (lf 1941613) (lf 1941613)) (lf 3244399)) (node (node (lf 15369347237) (lf 8855464078357723643962) (lf 15369347237) (lf 15369347237)) (node (lf 5302214727) (lf 1130512368456482842) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 891817186803892286) (lf 2023635) (lf 2023635)) (lf 8633913981795782049820))) (node (node (node (lf 581639) (lf 8634031081983163662376) (lf 581639) (lf 581639)) (node (lf 1450155) (lf 8486529206778466173004) (lf 1450155) (lf 1450155)) (node (lf 12765696389844703002698) (lf 7969714090555602108424) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3350935)) (node (node (lf 1286293) (lf 9150539918246993887276) (lf 1286293) (lf 1286293)) (node (lf 34638710399019) (lf 1026943867054456922) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 8855446061760190873654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 792723701350400036) (lf 16175177933) (lf 16175177933)) (lf 3424633)) (node (node (lf 15503515811) (lf 123158993305676) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 1130507971080994852) (lf 14430150867) (lf 14430150867)) (lf 8121147447) (lf 8412634117704157593628))) (node (node (node (lf 42334217805837) (lf 8634103139577201721384) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862660481064) (lf 8412679184486756958292) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 69825364451407) (lf 8781505937789120135176) (lf 69825364451407) (lf 69825364451407)) (lf 3244303)) (node (node (lf 14429905047) (lf 8855473077860397006892) (lf 14429905047) (lf 14429905047)) (node (lf 1548475) (lf 131949851967578) (lf 1548475) (lf 1548475)) (node (lf 127008828350631) (lf 792716004769005590) (lf 127008828350631) (lf 127008828350631)) (lf 3473749)) (node (node (lf 10625756950164884652048) (lf 117660227125306) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277897) (lf 1130512367516958732) (lf 13356277897) (lf 13356277897)) (node (lf 132507192090855) (lf 972868785957175334) (lf 132507192090855) (lf 132507192090855)) (lf 3441023)) (node (node (lf 7046766629) (lf 14362034262) (lf 7046766629) (lf 7046766629)) (node (lf 990910679573217428) (lf 855777395541000234) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121032793) (lf 1035913684658733084)))) (node (node (node (node (lf 1335429) (lf 8486322021404397453352) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 126459138850916) (lf 15772000427) (lf 15772000427)) (node (lf 9076770979996205891734) (lf 1130522266477199422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056413)) (node (node (lf 2214731789) (lf 7896044227642150830124) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 8855491114249139077204) (lf 12013838485) (lf 12013838485)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3195173)) (node (node (lf 50031738724379) (lf 123157516910646) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8855491124144743727206) (lf 13356277955) (lf 13356277955)) (node (lf 13282196226605860044840) (lf 855768598575562778) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424613)) (node (node (lf 10773096719422698307588) (lf 9150548933142830039098) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128656552321218) (lf 1130507970141470742) (lf 128656552321218) (lf 128656552321218)) (node (lf 1007735) (lf 7969885249331675054128) (lf 1007735) (lf 1007735)) (lf 8486276978811053899804))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 8634031101774372962380) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101272277) (lf 1130522267282505802) (lf 15101272277) (lf 15101272277)) (lf 14093884496544365527102)) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8855464093750886432854) (lf 105015642742935) (lf 105015642742935)) (node (lf 59930430971973) (lf 747678908983590932) (lf 59930430971973) (lf 59930430971973)) (lf 3178809)) (node (node (lf 33537051025429) (lf 8486457137089800208438) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295802051) (lf 138001997799494) (lf 14295802051) (lf 14295802051)) (node (lf 7315742765) (lf 972865487422292000) (lf 7315742765) (lf 7315742765)) (lf 3408241)) (node (node (lf 1368103) (lf 8855473085556978401338) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1130534358689366042) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 972881980096708670) (lf 2056371) (lf 2056371)) (lf 112160655638556))) (node (node (node (lf 9740061023700435124228) (lf 8486466136592473571368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400999) (lf 1026932873683042380) (lf 1400999) (lf 1400999)) (node (lf 15101305037) (lf 7969741112153366380552) (lf 15101305037) (lf 15101305037)) (lf 3383707)) (node (node (lf 1745045) (lf 963864886713696300) (lf 1745045) (lf 1745045)) (node (lf 34638576050203) (lf 1053967664244621402) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427989127239) (lf 720658410730946582) (lf 65427989127239) (lf 65427989127239)) (lf 3211591)) (node (node (lf 2214846487) (lf 9150611981338590085174) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 137997836943368) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 8781505953182282924068) (lf 15906480301) (lf 15906480301)) (lf 3187075)) (node (node (lf 1384489) (lf 131955086458956) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 1130534359360454692) (lf 14430134419) (lf 14430134419)) (lf 7986798679) (lf 9150539909450900865052))) (node (node (node (lf 81000834017453136398098442) (lf 8855473075661373751336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686381) (lf 1026937269984641108) (lf 16174686381) (lf 16174686381)) (node (lf 15034212566) (lf 6051207673089068548108) (lf 15034212566) (lf 15034212566)) (lf 3195157)) (node (node (lf 10134659209) (lf 9150638997438796218412) (lf 10134659209) (lf 10134659209)) (node (lf 1548445) (lf 9150612004428334268512) (lf 1548445) (lf 1548445)) (node (lf 1108016365720846534) (lf 855766399552307222) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424599)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 1130485979774369812) (lf 1777861) (lf 1777861)) (node (lf 131957436268774) (lf 7010555475006696325162) (lf 131957436268774) (lf 131957436268774)) (lf 11274616843)) (node (node (lf 7046766601) (lf 128657222615126) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 1130514568553513002) (lf 1761367) (lf 1761367)) (lf 140754200477912) (lf 1116978477951549468)))) (node (node (node (node (lf 1597603) (lf 102265856147496) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 15301853284) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 138001460822078) (lf 53332287348821) (lf 53332287348821)) (lf 2105533)) (node (node (lf 3288604689) (lf 8633913990591875072044) (lf 3288604689) (lf 3288604689)) (node (lf 11946721428) (lf 1080980467258097748) (lf 11946721428) (lf 11946721428)) (node (lf 15369789635) (lf 8781442889593360089100) (lf 15369789635) (lf 15369789635)) (lf 3227943)) (node (node (lf 85232590957989897477251082) (lf 131953610063926) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 1080990362862747750) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 1071941381092343834) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408231)) (node (node (lf 125905692565667) (lf 1053944574500356154) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 1130534358420930582) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007715) (lf 8781650074967428808752) (lf 1007715) (lf 1007715)) (lf 774704906270769180))) (node (node (node (lf 11074117765) (lf 11275321384) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 9150548943038434689100) (lf 97318390243469) (lf 97318390243469)) (node (lf 16711885013) (lf 1130525566756962392) (lf 16711885013) (lf 16711885013)) (lf 141303889133792)) (node (node (lf 7748434236364146507923) (lf 8265060173910305767468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 8855473100950141190230) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 107598678058756990325784612) (lf 8191210134026410508308) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359035)) (node (node (lf 88521223397525) (lf 8486466144289054965814) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 1130480481410842632) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693645) (lf 7969741127546529169444) (lf 7315693645) (lf 7315693645)) (lf 3359091)) (node (node (lf 10847144904496058220550) (lf 9150639005135377612858) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16175079629) (lf 1130507970812559392) (lf 16175079629) (lf 16175079629)) (node (lf 1126035161941164210) (lf 1071961172301643838) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 123155772080156))) (node (node (node (lf 11342520453) (lf 1035920280117788712) (lf 11342520453) (lf 11342520453)) (node (lf 1958055) (lf 1035940072937799756) (lf 1958055) (lf 1958055)) (node (lf 14832738461) (lf 7010555456314998652936) (lf 14832738461) (lf 14832738461)) (lf 3260681)) (node (node (lf 1237015) (lf 8634085127377715462188) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1053968763756265562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 56631493189671) (lf 6494001593950499291158) (lf 56631493189671) (lf 56631493189671)) (lf 3342663)) (node (node (lf 6375596059) (lf 1035927978309894198) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 1130488178260787212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129856929871) (lf 7969786164642314584102) (lf 62129856929871) (lf 62129856929871)) (lf 3416479)) (node (node (lf 26940786663433) (lf 14227816532) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 1130511269750145062) (lf 46734814781461) (lf 46734814781461)) (lf 16712130775) (lf 1116978477548650524))) (node (node (node (lf 112160656171140) (lf 1053934680238014504) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466419) (lf 8412724220483030745172) (lf 1466419) (lf 1466419)) (node (lf 1827030) (lf 6272586616372495335436) (lf 1827030) (lf 1827030)) (lf 3227927)) (node (node (lf 14563860617) (lf 102266795671606) (lf 14563860617) (lf 14563860617)) (node (lf 69823216705567) (lf 9150639026026098540640) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108016365720617126) (lf 891795196571336726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391835)) (node (node (lf 6644097059) (lf 12483280954) (lf 6644097059) (lf 6644097059)) (node (lf 118760544960648) (lf 1130496974890811412) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856913457) (lf 7305766430581369323562) (lf 62129856913457) (lf 62129856913457)) (lf 12214255623)) (node (node (lf 96768366002340) (lf 15301640282) (lf 96768366002340) (lf 96768366002340)) (node (lf 65427317907527) (lf 1130507971886301232) (lf 65427317907527) (lf 65427317907527)) (lf 1040507) (lf 8264916056523206393896))))) (node (node (node (node (node (lf 548869) (lf 774711503340535848) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1032282) (lf 1400875) (lf 1400875)) (node (lf 122610110881991) (lf 96765278486576) (lf 122610110881991) (lf 122610110881991)) (lf 2056379)) (node (node (lf 139271) (lf 7527091331768779194412) (lf 139271) (lf 139271)) (node (lf 1466515) (lf 8855464092651374805076) (lf 1466515) (lf 1466515)) (node (lf 193520556769312) (lf 720652913172807692) (lf 193520556769312) (lf 193520556769312)) (lf 3277083)) (node (node (lf 87970997764232) (lf 8855274924974350483510) (lf 87970997764232) (lf 87970997764232)) (node (lf 1597507) (lf 9150621013826612281444) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 720660609754202138) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 12013838499) (lf 8855355991966666555450) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1130534358286712852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248952559) (lf 8781650071668893925418) (lf 17248952559) (lf 17248952559)) (lf 128649974726663))) (node (node (node (lf 2483101701) (lf 837761898123837480) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 131957099724906) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709622509781) (lf 1130525565414785092) (lf 123709622509781) (lf 123709622509781)) (lf 69826975227999)) (node (node (lf 3422773267) (lf 116559775957036) (lf 3422773267) (lf 3422773267)) (node (lf 4228309031) (lf 1117010363385856086) (lf 4228309031) (lf 4228309031)) (node (lf 15772442819) (lf 8781505939988143390732) (lf 15772442819) (lf 15772442819)) (lf 3244331)) (node (node (lf 12483526811) (lf 8412634131997808754742) (lf 12483526811) (lf 12483526811)) (node (lf 8338874188302428700867) (lf 1117024657439916144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234301610) (lf 7010555469509138186272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391851)) (node (node (lf 15369314469) (lf 9150593969139103825978) (lf 15369314469) (lf 15369314469)) (node (lf 13758980237) (lf 1130500273828397082) (lf 13758980237) (lf 13758980237)) (node (lf 111830139851395718072385586) (lf 7453376422963449479230) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837755298638151708))) (node (node (node (lf 73735) (lf 8265096200508301541416) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 8634085144969901506636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909905947) (lf 138004682096744) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 14295408787) (lf 8412670155297269645356) (lf 14295408787) (lf 14295408787)) (node (lf 20938948662) (lf 1053959969005453398) (lf 20938948662) (lf 20938948662)) (node (lf 125909249589412) (lf 693636812966674454) (lf 125909249589412) (lf 125909249589412)) (lf 3211583)) (node (node (lf 6936696433977169445004) (lf 1116992771199811638) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 1130496974085505032) (lf 14295801989) (lf 14295801989)) (node (lf 15906726093) (lf 7010555471708161441828) (lf 15906726093) (lf 15906726093)) (lf 3252619)) (node (node (lf 12282306727) (lf 116561923440716) (lf 12282306727) (lf 12282306727)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (lf 8523817079) (lf 136349911810076))) (node (node (node (lf 614411) (lf 8486511172588747358248) (lf 614411) (lf 614411)) (node (lf 62125695672361) (lf 1117004866230616140) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701911) (lf 7969849198544423469064) (lf 69825498701911) (lf 69825498701911)) (lf 3260685)) (node (node (lf 84023517546408279781031942) (lf 9150611975841031946284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 1117021358502264922) (lf 4094124077) (lf 4094124077)) (node (lf 108203214755541699262988326) (lf 765694407004733462) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375445)) (node (node (lf 53328528777233) (lf 1116992771602710582) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023044291) (lf 1130500272888872972) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503521126143666995278) (lf 8191210143922015158310) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3359103)) (node (node (lf 3288670245) (lf 131955623329876) (lf 3288670245) (lf 3288670245)) (node (lf 12544308436063486509076) (lf 137999850209318) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1117028512710705334) (lf 8634112140179386712092)))) (node (node (node (node (lf 548899) (lf 7896026211044618059816) (lf 548899) (lf 548899)) (node (lf 10994736881380184383498) (lf 131956428636256) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9076798002144061571270) (lf 1130511271360757822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711434936395595836)) (node (node (lf 647199) (lf 9150404810258172526636) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 8855473099850629562452) (lf 12550824099) (lf 12550824099)) (node (lf 9445746397716005191840) (lf 7969741114352389636108) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244321)) (node (node (lf 118757994446984) (lf 116560447045686) (lf 118757994446984) (lf 118757994446984)) (node (lf 6644359235) (lf 9150666049822886068324) (lf 6644359235) (lf 6644359235)) (node (lf 62129454227497) (lf 8781442897289941483546) (lf 62129454227497) (lf 62129454227497)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 8412670162993851039802) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 1130494776001740822) (lf 129206375243971) (lf 129206375243971)) (node (lf 1153054011731837104) (lf 7969849220534656024624) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9150341751067296202780))) (node (node (node (lf 4630618117) (lf 11275026472) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 16107159664) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272279) (lf 1130525565549002822) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 8855446079352376918102) (lf 34638307680295) (lf 34638307680295)) (node (lf 57731139264581) (lf 7010456383720266088468) (lf 57731139264581) (lf 57731139264581)) (lf 3522861)) (node (node (lf 18143888236565) (lf 954863182601158710) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 137999716098084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584194667) (lf 7969849211738563002400) (lf 7584194667) (lf 7584194667)) (lf 3285391)) (node (node (lf 125905692565637) (lf 9150611983537613340730) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8781541996272953114686) (lf 2023603) (lf 2023603)) (lf 8855274910680699322396))) (node (node (node (lf 1122313) (lf 9150539916047970631720) (lf 1122313) (lf 1122313)) (node (lf 1450151) (lf 8634103159368411021388) (lf 1450151) (lf 1450151)) (node (lf 12765696389844703002650) (lf 6125057697579801018376) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3449251)) (node (node (lf 14295474325) (lf 954857687458938924) (lf 14295474325) (lf 14295474325)) (node (lf 34638710399003) (lf 1035951066443415642) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731273482279) (lf 7010483406417541988374) (lf 57731273482279) (lf 57731273482279)) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 8486529194683838267446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1130514566271811592) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 7231979450987862016036) (lf 16175177901) (lf 16175177901)) (lf 3449251)) (node (node (lf 127005875298467) (lf 125358016593996) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 1130512369127571492) (lf 14295916739) (lf 14295916739)) (lf 8523800679) (lf 8855355975473992138780))) (node (node (node (lf 80999653353768227677749252) (lf 8855464068462118993960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914660876304) (lf 8855401042256591503444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 69825364451359) (lf 972852293282758664) (lf 69825364451359) (lf 69825364451359)) (lf 3260687)) (node (node (lf 118209782145171) (lf 9150620983040286703660) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107373) (lf 136347898544218) (lf 12685107373) (lf 12685107373)) (node (lf 135805726941383) (lf 8781442895090918227990) (lf 135805726941383) (lf 135805726941383)) (lf 3490133)) (node (node (lf 1297089471455674384) (lf 12482986042) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1777863) (lf 1130514566540247052) (lf 1777863) (lf 1777863)) (node (lf 16175194347) (lf 8781623047872106397734) (lf 16175194347) (lf 16175194347)) (lf 3473791)) (node (node (lf 3288670217) (lf 123159664394326) (lf 3288670217) (lf 3288670217)) (node (lf 972894631594852500) (lf 1130507971483648042) (lf 972894631594852500) (lf 972894631594852500)) (lf 13872496543863466164312) (lf 9150638988642703196188)))) (node (node (node (node (lf 1597573) (lf 8633895973994342301736) (lf 1597573) (lf 1597573)) (node (lf 129205167038635) (lf 128658162139236) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061472918) (lf 999903578733396030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056381)) (node (node (lf 3288473613) (lf 837764094731173932) (lf 3288473613) (lf 3288473613)) (node (lf 12684927125) (lf 9150639019429028773972) (lf 12684927125) (lf 12684927125)) (node (lf 7181492323) (lf 7010555458514021908492) (lf 7181492323) (lf 7181492323)) (lf 3309861)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 9150639029324633423974) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 8781505947684724785178) (lf 61030211084363) (lf 61030211084363)) (lf 3457381)) (node (node (lf 11342749859) (lf 963872583295090746) (lf 11342749859) (lf 11342749859)) (node (lf 15705137346) (lf 1130512368188047382) (lf 15705137346) (lf 15705137346)) (node (lf 974947) (lf 972874283515314224) (lf 974947) (lf 974947)) (lf 8633850931400998748188))) (node (node (node (lf 11074084997) (lf 128654135607336) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8855392030659290234956) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101272277) (lf 1130525565817438282) (lf 15101272277) (lf 15101272277)) (lf 17249018097)) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 9150611998930776129622) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 57731139018789) (lf 7010555462912068419604) (lf 57731139018789) (lf 57731139018789)) (lf 3227961)) (node (node (lf 18143888187405) (lf 8855392018564662329398) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 138002266234954) (lf 15369543875) (lf 15369543875)) (node (lf 7584194661) (lf 8781623044573571514400) (lf 7584194661) (lf 7584194661)) (lf 3441009)) (node (node (lf 56627600613411) (lf 9150620990736868098106) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449862223) (lf 1130494776672829472) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8781623061066245931070) (lf 1859795) (lf 1859795)) (lf 116558702215196))) (node (node (node (lf 1188972292462395396) (lf 9150548923247225389096) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564843) (lf 8634112166567665778764) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 8191102041038283653128) (lf 15101304989) (lf 15101304989)) (lf 3178761)) (node (node (lf 10537312389) (lf 1035922479141044268) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 1080989262411497562) (lf 32439015923739) (lf 32439015923739)) (node (lf 65427989127207) (lf 8781370837496880168982) (lf 65427989127207) (lf 65427989127207)) (lf 3227975)) (node (node (lf 4228128799) (lf 8634112154473037873206) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 1130534357481406472) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 972867686445547556) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 2751782949) (lf 136353133035596) (lf 2751782949) (lf 2751782949)) (node (lf 963886882651390098) (lf 1130496976098770982) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986798647) (lf 8412679153700431380508))) (node (node (node (lf 95118293049477) (lf 9150620980841263448104) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686377) (lf 1035944469373599828) (lf 16174686377) (lf 16174686377)) (node (lf 15034212566) (lf 6272568601973985820684) (lf 15034212566) (lf 15034212566)) (lf 3227925)) (node (node (lf 14563860629) (lf 9150666019036560490540) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 1026943868799320160) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846502) (lf 7969876227838769135638) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490135)) (node (node (lf 2617548835) (lf 128655343566906) (lf 2617548835) (lf 2617548835)) (node (lf 1613961) (lf 1130488178797658132) (lf 1613961) (lf 1613961)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385)) (lf 837764092583575559)) (node (node (lf 97318121824421) (lf 131955757547606) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232775721031) (lf 1130522265135022122) (lf 52232775721031) (lf 52232775721031)) (lf 16712122584) (lf 6715389554328785485864)))) (node (node (node (node (lf 106663500726404) (lf 837761895707918376) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 128658296356966) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882133) (lf 1071961172771455038) (lf 66526426882133) (lf 66526426882133)) (lf 1941725)) (node (node (lf 1204243) (lf 8855274919476792344620) (lf 1204243) (lf 1204243)) (node (lf 103366039732372) (lf 1117009264277127252) (lf 103366039732372) (lf 103366039732372)) (node (lf 15369789603) (lf 7231979437793722482700) (lf 15369789603) (lf 15369789603)) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 136351656640566) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1117019159881777254) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133265261609002) (lf 6494001599448057430048) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424615)) (node (node (lf 15369281699) (lf 1116994970223067194) (lf 15369281699) (lf 15369281699)) (node (lf 1495254455082844172) (lf 1130491477735243802) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1007699) (lf 1071953475720249392) (lf 1007699) (lf 1007699)) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 8412634124301227360296) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 963882478899740748) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950553) (lf 1130534362850115672) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 1220629) (lf 8412634126500250615852) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 9150621006130030886998) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 107598678076771388835266596) (lf 8781505944386189901844) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803)) (node (node (lf 88521223397517) (lf 8855401025763917086774) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867589) (lf 1130485978969063432) (lf 14295867589) (lf 14295867589)) (node (lf 7315693613) (lf 747687705076613156) (lf 7315693613) (lf 7315693613)) (lf 3391859)) (node (node (lf 10847144912192706764806) (lf 1053944575842664506) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1974497) (lf 1130512368859136032) (lf 1974497) (lf 1974497)) (node (lf 991349) (lf 1071964470836527172) (lf 991349) (lf 991349)) (lf 125354795368476))) (node (node (node (lf 1384585) (lf 1053934678895706152) (lf 1384585) (lf 1384585)) (node (lf 1958079) (lf 8855491109851092566092) (lf 1958079) (lf 1958079)) (node (lf 1008927826794610844) (lf 7969786148149640167432) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 9150593961442522431532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 1080990361923141722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65428391780391) (lf 7969741119849947774998) (lf 65428391780391) (lf 65428391780391)) (lf 3195211)) (node (node (lf 4228112407) (lf 8855491097756464660534) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1130491476795719692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 8191147093527231856678) (lf 69826572574823) (lf 69826572574823)) (lf 3441021)) (node (node (lf 57727649128487) (lf 123159530176596) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (lf 16712130743) (lf 9150593952646429409308))) (node (node (node (lf 112161729912964) (lf 9150666016837537234984) (lf 112161729912964) (lf 112161729912964)) (node (lf 3959873587) (lf 8486511196778003169364) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 10805747849) (lf 837769592289312822) (lf 10805747849) (lf 10805747849)) (node (lf 1432179320012849182) (lf 1053965466563592288) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9076870067985174806694) (lf 972859989864153110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 3422904355) (lf 918836584605384762) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 7969849217236121141290) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 12214255627)) (node (node (lf 792726454291169416) (lf 15435874394) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 52232641372183) (lf 1130512369932877872) (lf 52232641372183) (lf 52232641372183)) (lf 1007723) (lf 8412490009113151242280))))) (node (node (node (node (node (lf 286731) (lf 6863008542915004121128) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110881943) (lf 138000521297968) (lf 122610110881943) (lf 122610110881943)) (lf 1007677)) (node (node (lf 253969) (lf 8412535047308448284716) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 9150611997831264501844) (lf 12550856883) (lf 12550856883)) (node (lf 15101321433) (lf 7010501415318493364236) (lf 15101321433) (lf 15101321433)) (lf 3490077)) (node (node (lf 972865490509791368) (lf 9150422830154240180278) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4765294659) (lf 1035953267077333092) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243881) (lf 7969741122048971030554) (lf 62129454243881) (lf 62129454243881)) (lf 3408225)) (node (node (lf 15235063971) (lf 9150503897146556252218) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303419363505) (lf 1071950177185366058) (lf 141303419363505) (lf 141303419363505)) (lf 126452293746699))) (node (node (node (lf 4630585349) (lf 112161460944936) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 136355146301546) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384981) (lf 1130534361507938372) (lf 14564384981) (lf 14564384981)) (lf 69826975227967)) (node (node (lf 5570256915) (lf 117659287601196) (lf 5570256915) (lf 5570256915)) (node (lf 4228309015) (lf 117656200626262) (lf 4228309015) (lf 4228309015)) (node (lf 15772442787) (lf 972854492306014220) (lf 15772442787) (lf 15772442787)) (lf 3260715)) (node (node (lf 102265051635858) (lf 8486421108292781178934) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 137998105485324) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 7969786161343779700768) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3441003)) (node (node (lf 125905424130181) (lf 1008908579568877626) (lf 125905424130181) (lf 125905424130181)) (node (lf 13758931085) (lf 1130507970409906202) (lf 13758931085) (lf 13758931085)) (node (lf 2056439) (lf 7969885257028256448574) (lf 2056439) (lf 2056439)) (lf 8412553052910864777244))) (node (node (node (lf 188423) (lf 8412670153098246389800) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 8855446073854818779212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 10537312403) (lf 8634031084182186917932) (lf 10537312403) (lf 10537312403)) (node (lf 171531867439144) (lf 1080981566769725526) (lf 171531867439144) (lf 171531867439144)) (node (lf 1062975421309026468) (lf 8781343815899115896854) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244351)) (node (node (lf 8117288054694580748428) (lf 100064014581814) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 1130500272620437512) (lf 15369543813) (lf 15369543813)) (node (lf 15906726061) (lf 7231916400593078714404) (lf 15906726061) (lf 15906726061)) (lf 3375481)) (node (node (lf 15503532199) (lf 117661435084876) (lf 15503532199) (lf 15503532199)) (node (lf 5704933395) (lf 1130496975964553252) (lf 5704933395) (lf 5704933395)) (lf 8121147495) (lf 10470015004))) (node (node (node (lf 1155085) (lf 1008898683964227624) (lf 1155085) (lf 1155085)) (node (lf 62125695672337) (lf 963886874530332756) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701903) (lf 8191210127429340741640) (lf 69825498701903) (lf 69825498701903)) (lf 3162383)) (node (node (lf 12282159251) (lf 1026915281496997932) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 128651317035098) (lf 4094124061) (lf 4094124061)) (node (lf 131407143526599) (lf 7305703369191469744150) (lf 131407143526599) (lf 131407143526599)) (lf 3391829)) (node (node (lf 1297054836638056464) (lf 112162668904506) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 126458200121538) (lf 855760903269236748) (lf 126458200121538) (lf 126458200121538)) (node (lf 13503584177088541540430) (lf 855775195645329446) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3383707)) (node (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (node (lf 117112149942421) (lf 1130534359494672422) (lf 117112149942421) (lf 117112149942421)) (lf 2039929) (lf 8855473069064303984668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264961092519480180776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 136354475212896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 1130512370872401982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105595)) (node (node (lf 9961593097067841011718) (lf 819749698637578284) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12550824083) (lf 9150621005030519259220) (lf 12550824083) (lf 12550824083)) (node (lf 1859683) (lf 7010528436916257636364) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 118757994430600) (lf 117659958689846) (lf 118757994430600) (lf 118757994430600)) (node (lf 5570650179) (lf 1080989263351119972) (lf 5570650179) (lf 5570650179)) (node (lf 66527500738601) (lf 7969849208440028119066) (lf 66527500738601) (lf 66527500738601)) (lf 3375461)) (node (node (lf 1351717) (lf 8855392020763685584954) (lf 1351717) (lf 1351717)) (node (lf 13691871426) (lf 1130496975025029142) (lf 13691871426) (lf 13691871426)) (node (lf 974965) (lf 855780693203468336) (lf 974965) (lf 974965)) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 16644030584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711885015) (lf 138001997692998) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9150593984532266614870) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139264549) (lf 7010483405318030360596) (lf 57731139264549) (lf 57731139264549)) (lf 3178801)) (node (node (lf 18143888236557) (lf 8265096208204882935862) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565910645915652) (lf 138000118751274) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742821) (lf 8191210140623480274976) (lf 7315742821) (lf 7315742821)) (lf 3309935)) (node (node (lf 15369281669) (lf 1026922978078392378) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 1130525562596212762) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 7969903271426765963326) (lf 2056419) (lf 2056419)) (lf 9150422815860589019164))) (node (node (node (lf 9740061023700435124228) (lf 8265105207707556298792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564849) (lf 8855464088253328293964) (lf 1564849) (lf 1564849)) (node (lf 12765696388194831515674) (lf 6494001586253917896712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3482023)) (node (node (lf 1220741) (lf 8634040091381441675308) (lf 1220741) (lf 1220741)) (node (lf 33539064422427) (lf 1080987063388209242) (lf 33539064422427) (lf 33539064422427)) (node (lf 61029942616135) (lf 7231844335302459260950) (lf 61029942616135) (lf 61029942616135)) (lf 3195205)) (node (node (lf 8117414157133615890572) (lf 8634103147273783115830) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 1130522262853320712) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 7969849213937586257956) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 15503646887) (lf 126457528238156) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 1130514568150859812) (lf 14295916691) (lf 14295916691)) (lf 8523800663) (lf 8412670146501176623132))) (node (node (node (lf 81000833945388945089052676) (lf 9150611973642008690728) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369155862660448272) (lf 9150548947436481200212) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 105785658228184424664121374) (lf 7010429357724455305228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293455)) (node (node (lf 117659959222418) (lf 1035922480751755308) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685107357) (lf 8486529217773582450784) (lf 12685107357) (lf 12685107357)) (node (lf 135805726941351) (lf 7969849206241004863510) (lf 135805726941351) (lf 135805726941351)) (lf 3359063)) (node (node (lf 15100813469) (lf 123157785346106) (lf 15100813469) (lf 15100813469)) (node (lf 1630345) (lf 1130525561656688652) (lf 1630345) (lf 1630345)) (node (lf 16175194343) (lf 999890383721447462) (lf 16175194343) (lf 16175194343)) (lf 3506559)) (node (node (lf 7046832169) (lf 125358687682646) (lf 7046832169) (lf 7046832169)) (node (lf 990909030104334484) (lf 1130511270018580522) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754200477912) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335443) (lf 9150404808059149271080) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 131956697071716) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076798001593970114710) (lf 1130525565012131902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105581)) (node (node (lf 2214731785) (lf 8412553061706957799468) (lf 2214731785) (lf 2214731785)) (node (lf 12617924772) (lf 1053958869493825620) (lf 12617924772) (lf 12617924772)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779)) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 126456051843126) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1053968765098475622) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 891797395594592282) (lf 61030076801099) (lf 61030076801099)) (lf 3506533)) (node (node (lf 125905424130211) (lf 1026922976333479994) (lf 125905424130211) (lf 125905424130211)) (node (lf 1679437) (lf 1130514567211335702) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8781623053369664536624) (lf 974931) (lf 974931)) (lf 8855211860285916020764))) (node (node (node (lf 13221568645) (lf 131952670539816) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9150539935839179931724) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711885013) (lf 138002266128458) (lf 16711885013) (lf 16711885013)) (lf 17249018081)) (node (node (lf 12013756563) (lf 11543756844) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 1026938371241181270) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 107598678076773038304280644) (lf 792714905257377812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 10478020867438799962132) (lf 954863185017077814) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289283) (lf 138003608412254) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584194637) (lf 1071944679627227168) (lf 7584194637) (lf 7584194637)) (lf 3457393)) (node (node (lf 56628540153895) (lf 1035930177333149754) (lf 56628540153895) (lf 56628540153895)) (node (lf 1843405) (lf 1130496975696117792) (lf 1843405) (lf 1843405)) (node (lf 1859763) (lf 999903577860980798) (lf 1859763) (lf 1859763)) (lf 117658213859356))) (node (node (node (lf 1188972292932182022) (lf 963862687690440744) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1958059) (lf 8855473095452583051340) (lf 1958059) (lf 1958059)) (node (lf 14832804045) (lf 747672311913824264) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 14295474325) (lf 1116987273641672748) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665770) (lf 1117018059967332442) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 6272631657866327261206) (lf 57731273252903) (lf 57731273252903)) (lf 3260743)) (node (node (lf 2080595991) (lf 8855473083357955145782) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 1130484879725854732) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856929895) (lf 7969759143044550311974) (lf 62129856929895) (lf 62129856929895)) (lf 3375485)) (node (node (lf 22542605918217) (lf 13691240524) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369477) (lf 1130500274633703462) (lf 48933972369477) (lf 48933972369477)) (lf 7986667575) (lf 8634040082585348653084))) (node (node (node (lf 112711552966797) (lf 8855491090059883266088) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 1053958868151517268) (lf 132503030833321) (lf 132503030833321)) (node (lf 1835231) (lf 6493929530858903093260) (lf 1835231) (lf 1835231)) (lf 3162391)) (node (node (lf 10805764233) (lf 1080958477025542188) (lf 10805764233) (lf 10805764233)) (node (lf 1564735) (lf 9150621011627589025888) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 882787997316579350) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277145)) (node (node (lf 2885984291) (lf 131953878499386) (lf 2885984291) (lf 2885984291)) (node (lf 14564237449) (lf 1130491477332590612) (lf 14564237449) (lf 14564237449)) (node (lf 62129856946281) (lf 792726999885283370) (lf 62129856946281) (lf 62129856946281)) (lf 1116987273641295879)) (node (node (lf 92919941079177) (lf 136353804124246) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232775720983) (lf 1130525563669954602) (lf 52232775720983) (lf 52232775720983)) (lf 17181909208) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 8486340035802906968104) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 131956831289446) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526963769431) (lf 1130534361105285182) (lf 66526963769431) (lf 66526963769431)) (lf 1941693)) (node (node (lf 1543675923) (lf 9150422824656682041388) (lf 1543675923) (lf 1543675923)) (node (lf 12617810068) (lf 1026938369496268886) (lf 12617810068) (lf 12617810068)) (node (lf 15772475619) (lf 7305766414088694906892) (lf 15772475619) (lf 15772475619)) (lf 3309863)) (node (node (lf 102814874558611) (lf 12214845494) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 9150666053121420951658) (lf 15235342531) (lf 15235342531)) (node (lf 109412288167125515646877738) (lf 7010510433512864399392) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383)) (node (node (lf 11611218085) (lf 102263037837370) (lf 11611218085) (lf 11611218085)) (node (lf 13758980293) (lf 1130493676758532122) (lf 13758980293) (lf 13758980293)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091)) (lf 9150404801462079504412))) (node (node (node (lf 11074183301) (lf 8855355982071061905448) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1026932871938129996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843417) (lf 138003608305758) (lf 1843417) (lf 1843417)) (lf 3187075)) (node (node (lf 1243008891726479364) (lf 8633995055385167888428) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 1035945570495938646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304034852) (lf 1071938082557460500) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473723)) (node (node (lf 86322065875085) (lf 9150548930943806783542) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 1130488177992351752) (lf 15369609413) (lf 15369609413)) (node (lf 7315497005) (lf 7010528450110397169700) (lf 7315497005) (lf 7315497005)) (lf 3424627)) (node (node (lf 10847144912192639614982) (lf 9150666026733141884986) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16107962572) (lf 1130514567882424352) (lf 16107962572) (lf 16107962572)) (node (lf 958565) (lf 972886378143219782) (lf 958565) (lf 958565)) (lf 126454307012636))) (node (node (node (lf 106507) (lf 1116985074618417192) (lf 106507) (lf 106507)) (node (lf 1071961176731369638) (lf 9150639015030982262860) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1826911) (lf 8191147077034557440008) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 1008900882987483180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 1117019159478976602) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 8191102048734865047574) (lf 61029808136231) (lf 61029808136231)) (lf 3260747)) (node (node (lf 6375596055) (lf 9150639002936354357302) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 1130493675819008012) (lf 14430036163) (lf 14430036163)) (node (lf 69826438324327) (lf 792724800862027814) (lf 69826438324327) (lf 69826438324327)) (lf 3473789)) (node (node (lf 2751782921) (lf 125358553464916) (lf 2751782921) (lf 2751782921)) (node (lf 12544308436063486623812) (lf 1130514568285077542) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975) (lf 8634103132980131954716))) (node (node (node (lf 112161730035853) (lf 1080956278002286632) (lf 112161730035853) (lf 112161730035853)) (node (lf 1499315) (lf 8855446078252865290324) (lf 1499315) (lf 1499315)) (node (lf 53332690018337) (lf 7010456379322219577356) (lf 53332690018337) (lf 53332690018337)) (lf 3293463)) (node (node (lf 14563942549) (lf 8412553067204515938358) (lf 14563942549) (lf 14563942549)) (node (lf 1432213954964701214) (lf 1080987064327864416) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 62129454243941) (lf 8781623039076013375510) (lf 62129454243941) (lf 62129454243941)) (lf 3473755)) (node (node (lf 6644129827) (lf 8265060181606887161914) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1130507970007253012) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577312605488510992432) (lf 8191210146121038413866) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12482723847)) (node (node (lf 92919873962120) (lf 15704342618) (lf 92919873962120) (lf 92919873962120)) (node (lf 103367511432038939215151174) (lf 1130514568956166192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007707) (lf 8633850937998068514856))))))
set_option maxRecDepth 524288 in
private def p28723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38b40478093177239f415d4e818c060ebc1d98e7f97fe38045fe4e7d96ca017c6f38c03076a023c04880f7168d38b67168e49174a39ee0ad8151180639e66f38bb89cef38046164e75975638045d64e73809e000406e4e7180da09a43308e6f8eaa1ac2734c57b1cd139b6731808e9cd71d1433d4e698c0628b4512855f143d399e04d8e3a9ccb1844307858c9cc719ec72fc7450cd5396e00283589cb301840318ba29c9f2e940ab8b909c8f2e8c0ab8b8e828305047184e418dba0e1a71fc7530ced38d6027808f056738d432a426b9cb20acc13586150c22098412a82409c670124302808f0cd61914181869b054206e2467ce430e630a8418142b384b20acc5aa8be70e6239045e147319c6609ac11d8c0b05662d5404c823717f22f9c0bc8e3f0c0a0c0c5f380490b66169c15082bb0372396c4678696856738cc135823717f22f9c0bc8e3f056604ac72a8bb31c8e012407b8b9b0e620aa40ab8e4e9c8f0acc0958e55176616cc2d38bc31c5604b415d80f3170938fe719826b0476302c12c81d917cd0ace719826b0476302c7238b5503da38cc71f8bc3027a2ecc71582a11c8e2d54022826b046e2fe472f863f0cee1a5c7218be705662e6c3988e6182ae037272fce2b1c6609ac11d8c0b1c8e2d5404c8e3f178616cc2d386551cb6393209ec13d1ca9396e02280f1009e008c5c24e478c0a0c0c71f8bc304b216cc2d380f7057538fe719826b0476302c11b8bf91c7e026c12c8be702f238ac1508e5e9c8318141818e3304d608ec60581db046e2fe40bc80490136086c7204e3384d6093c342c6150c220954122426b84aa2fe4719824f181609ac1108b71043a2f4c01d8079027a2ecc095826b04aa2fe4719824f181608845b8821d17a600ec03c807d0d0a0e9461c84471c8d1b7e3a986d08d0b302c1108b710d0a0e9461c4685981608845b88141170a028403183971bce0e9c6218c27187a056c1848119070a1a1439686de9c672f0c72d812b1caa38cc5d94e5b84aa2fe47158e5705662f9c0bc82a1178638fc72d8e591cbf01240ec81b902ce1a5c3a9868a9cbb023c71a868a9cb72f0c04d8e59849e302a72bce2b0b66169c7264e558c0a0492729c63f0caa013a727c0dd037219f4396869c9c1703740278677119f1d4c32a48938eaa19ca135c26b04b2093c5f381d9181509ae454826b116d19d671683028ca71d9c39d4373874a0e42135c6530cea0dcc45686050c060c0c15082b3049e09545f38e4918162fe4024817903722ecc03186970d321a6c31f86430c8a1abc351866b041614bc1358c43187a111c0478c39012a0e441d28b7084d72f9c2d785a708be11ec2058c3109fa22bc13585cd09ae382a329c6751736194c621825508f62fe41f988930e63027405187308ca72e6c33a860508d2194c2238bb30252095404e8bf91127011c3028303054209640728be70cfe05e40dc86490d3d194e234845f06e622b459c86050c0617e42d885a71872380412a841717f2224c46784930a5e146c39186530eae393c5d98e51825200641ca4e4f8a5e0b3c3064e4d84b20aea392c75b0e49392e34f808f0c9219ba724c6051c79391e6f38c428ceb38fc5e186751766055c5cd80f11c8b18542d982988ceb38fc5e1808b010e18140928129027604ac09e809d170a2dc4014806d0cc6191433a80be9c7f18140a881531c7d390e0bc81b89c830a840dc86970c7e1abc1344e3f97362ecc71ec0b1025138ee1348e39811e38de3578e358ea6199a719c12b025a04bc5c28b711c6300e403c4c3d8c060ec41d687379862380461c464f8c9e1cda1c9cdd30bd90dce1c986110b5e0dcc2604393987a0e4a398ce2f17650e4e308860f0c0616bc2d384c10bde0cfc19a88f311ae230c1c9837f187119363b2876b0ca61934398871d0afe07642714e2f8c0a04a261ecc3d0bd63112716c5b30b4e0aea715c605060538a619e8e2788ae0fa20c5c189031616ea328c6510ea1389607582ba826f044c09b4e238b8a3842710c2f30196387e13f82989c3b18d42f74185830a007270dc5d10c61386617780cb1c2f0a0414c4e15879610a4709c459019a0faa708c5fb0c61383e14080d305311cfe39f85a48dd31d343744e0d8bb217c2360c7010e1a1b0237cc7670df11bbe3b386ee9c1717ec316857d0eca1d9c3984e0989021c263a5874d0e11381e260861d07d1381616f82551bf5380e18d838e9c030c6c1ca4a4b9496380427f850b14b13806530850114ad292e5288a4f0a0a292a6ffc6370bed37f613686970ea61aba170c60505da0b826fdc60505c137e6396867c9bef0bac14082969beb16fc25f81878c1a1c4c3a6875c830b06140c385ba9be702bc1ea4df18bb217d26f7cde71bd537b630186051379105606181990039103e20a85ab081d37ae5a6844716a137a60d284c8873f0c541cf4de7891611da1cfc39f071d37960d7819d0039378e22d86229bc317fc1bf85310896183437c8ddf8ece1d5a6eec7490e231d6c3884ddb845e376630686ab0e721d7a6ebc4530c4537562ff837f089d374e3a38dd18ece1d926e7c0b9024529fe2da85ab09f2096c2794a6d94da29fc20e8aac94db107c2108a6c9b9b1f0c17389769b970ba44594dc9879a0f3c00e4dc78bfe11841e4844a9b8b3714160890f083e244a6e2c82b083e20ba2f6c5bd0bd9) (q (ReplayFast.packedGroup 6 0x2edc0a88153174639245c74565978e15945b14e9f87662ccc1b786709d3b180c5f98e0117e138ce0bc8e3280df180c1c88b33072e00840374e9b82f2137c0df4e998e8a1a6a5e3c22d04422f1a74bc68d0cb31d1432c44d98092076c26c4e6f8a322f7a72bc603075e0ecc71ccbdf1c022f726f6c047011e398c0724c2f87e60ff423d8be28d771d9c35d4b5f85522552599c6031c020e441d28b6a9627133c589426d9cde09b22b2c21d16bd020e0418e5689b3008c027408384aa020a042cbdf09be30a2041c08504b21364041856517bd1e2671c826c8acb096413586031c02190a133ce7b16c1020e1358259010a1364133808303a61594135873189be134461746458c062e845d684df1c022eaa26cce49010a096413584d9174213445d844d984d6099c28c808504b213643988be31cfa190e5ee84dd899e2f9226cc26b04ce14647248e59010a020c17b84dd09b2137c3c486430446087c3228449166617e474a8ddf05aa37b2599cb331cfa2cda6efc5a50c1a377c39d4e958eca18c2744c5bd1c461d963068ddf0ec91916308860f0c061912467cdd10e1d1a665b58e7d16dd190e0bc80490a32074c302820b0d46190c34c88ce9cbf12e4329c5a50ca61c3a3c4c08504d6099c28c87318c22183c30184470c8b2b9c2ae858d15c5099e7248e59010a09ac04181d304b218143018bd51746012426f8bf11c0239f43c48bf317ee0ebc0ad8447011e19a433586430c8a1a0436e869b04ce397c39881b89cbf086c30184df17e238045f983af001200340ba8119070a2f1c095806b16c618fe01d807884cf01241d7808f0cd2190c36e86670c7e1abc719826d001a155c1c540859c9209ac04181d304b2180c0428e011cfa099c12a8bd517ee2e8c5f983b51c8301943c480491cfa2fdc302815b011e19ac32283030d360a840de478981320dbc5a245698436019402486690cd6190c32286810dba1a6c0dd8009001a04641c2812b072e01ac03f8b6284cf021473e8e4904d6020c0e9825904ce159428c8785174215a45f1478580c601240bc8c2304161a643aa86a28ad309ac12c81d3010602142b28519088e180c4ff456580c639f43018e011c922eb45ef8c3502b605e41da8e3301320dbc5a6426780c639f43018e011c92074c10d821d044215942bd82670ad22eb45ef8c3502b6012461183b51c951cae72f869a8ad3074c30183af0a321e242b480491d2a1e122b4c1d3075e14643c480630ad2191434d8c2317c915a6301866b0e56023c2b4846d13fd1e260318b6f17a22f8c01d804900fa308c1cb83a70d32309432183091c81159673e8e4903a63a241d785190aca1cac322869b0f122f8c0248c228f13074c308860f0b1a180c3c48ae318463a562238ba09d13088410e821b00c639f43018e0116da2f7c5e78c350092308c01d83b50d321a6c32186450d0219ac3958565040e180c7008e49175a01e473e812b186a0ed40ad808f022e026c0508bbf02822e02743c55915c137f65ef8b4d184602646fe4b41811e01bc477c6670ea6197a475c03d00f923a601880788db7181430189b70ab226c2324c6150c2600c4019814c810b0964044826b0106074c36d8255010a2d8c5ea8bf1012a0ecc324805d168919260108c2b00a606ec32a800d0c7e1b441ac40859c921b6c34282551cb209642d385af09fa09ac04181d30c06021402e864907220ee45a0822111d223bc2ac88ea968302245b08b6b1676308c1d98c2a810b074c04d8099012a2d7459d8de701091b6e12c85a70b5e13f4724808303a609ac02e82551cb23a1c73d86498c0619c4324809b01322d0459f8b4d1bde146456d4671875e0ecc614464981121814301864917ba2eac6148c230a321a6c4d88adb0c8a045471646498ce2308c34f8c2b0c922d3436c8e888ce318143018ba117be146418589b115b60d6408a864b8db6023c325867098571a5c34f863f0c92195436c8c2a9d0f096412a808904d6020c0e98bd517e22d141d980991cf62fcc18583590da21b6431f86490caa1a7c72dc053000606ea727c6451c5b19ac0474c3b811e199c335863f0c8a195436a8c2b9cb6014a5f0c08f06b219ac390c7450da9144e34f87050db10226024804b17b90216042808917c6308c1bc8697187630fc31f85eb0af61c842894089810a183c2d885a70112308c5ee837917ca17c45f0840d0bd60fd455e4c2382f206ea044c089010a1a5c34f863f0c921c8436c8c2306f230ac61785eb0af6144a611c35906b60c1c1fa837506f2308a041c1d304b209ac5eb8e2d1c9e020c72b825517d23a1c1004e8986160d62743c03102f239245d28e890d321a7c32186491d0e1b646018e939d02012473d8bff08f639f41f98e9197fa3a3e26f830b06b93a260248e8e9d0f3a0435186dd1cf62ffc28c844704160e2410d839700f939ee30183728ceb181433a4e4f9c5a09645eb826b1d1209545f48e7b1c9e3a1a73dc1790092074c73d8e8f83763a362688c069cf739245d28e8100921a6c322866b1cf6023a745c4df06b13a260318e829d0f2e44740804903a6023c33586450d360aa40248e431d0709545f44e4f9d06393c742c13d177138b63028e2d06053a0e0a88153174a39245c84e7d881611ea716c25904d62f5c12a8be902f2074c02482a103721a6c322866b16ca017c74085b30b4e) (ReplayFast.packedGroup 6 0x88c7968bfb17b23c5c60d422384ae096c1288445088e056c47780610c06088c70083911cf60e5418284cd0d420ee402286030ae6132c26a8bdd17fa076c23544d5808a0ec472784d48d4302640488b6489ab011476544cd888e056c03080451dd62fa474e8bd5012200841d881db1c69088e12b825b04a201142fc8b3517e62ffc5ef809902f2076c61b8f1718520da4610802700a619543a986970d42308c0dc820909aa13341568223043e377a78bc0990762135c78b446b82f2180c2b984cb0376392c34d846b0e8a1b1c17f4f4783b6392a7a2c24f17fd3d0e1108f0c91df23bc12e8f43182d2d062ba826e91df044c08a8061008a2d04128825d04ae3c445f68f0917f60244010822111de01b27a1c2d304ae2fda5a0c2d31682095c7954b4185a6111c089811500c2011430183b104ae2fcc7758391012200841cb8b4088230db42084f4198860ff45cd4f3f9cf62dba788cc1716d2111c7884eeb97ee2d8c2238eea9e7b2e4c5cb8f3b9e320e2a79cc0451e6f00140284f018cda1cb43818bed17e22edc5fb8bf90c5611bc23f8f0096f318ac5bc4f358c562812790c2d30bf2180c3028519088e112478c89bd041a083c1c38b370c4e0ba47904f339732111c5cb4f3197360ebc5cb4f2f9d3a0ebc5fc47378c061cda796c603181e305c700844718213cae74e844717ed3ca600080509e4f0ff406f4f25872e0e42791c04501bd0fee1fd8dde9e4305fc0be8f1f8a7e377a756ce4d1d5a2eca1c5c51907153ba67748ba89e3b0fcc78dc0a301bd3c66169800b001a04741c1820e9e2f07c461dc04518753c567008c348ce319c461883ab18713c4e333808e9e2339ec6084f0f808a015a786c2d311213c2e72c8ba302f2392a73ac603075a0ec473a4e37811e38dc1374f098c060eb41d88c111e0f38046074f059cf62dc273bce7718693c0e315844714093c061b68bf49dff2fb45f9862b088e2b8277ec5191335392e72581ba9dcb180c1d783b31dc91cf63ad873d0b493bee3028911140a3be617c896c9def01140eb8ef5804a013a779c2d305f93bc604b81db1c153bbe5fc8ed917a53bb602280509dd739ec5f94b798a3230d209fc02100462d8409f8b789dd3009c0284e398c0638e2773c2a71821382e0228e730e0a1a7c0dc80090006382a739c0450cba19fc7394c3d876a30f2395c72b03793b965df8e0117793b8e39686c89dc32fec1578b908d5319bc10487050d513b660c18ed89dbf092c5ea48ef91de023a76ec023008a025c09680511ccb399405f4edb97d20b4c5fd4ed98c06181411a82189daf3a5c0b34ed5808a024403680510cc719643314ed3879211842264ed188c22bd2767c06304113ae675c808e9d9b1da435ec75b0d793b1e022809702a6059c06e8e679cd61a32726c1f51c92399c2d985a71c8b393415c41f59c8a2e940fa81ef176139167228b751cce16cc2d38ec701e6093c15c4ec79d8e2cfa765c6d506b13b262d985a7056d3b1e5d881f303e908ee11d863e9d8b093c5d24e45817a3912760c60d0e921d6c3ac4ebb811e0ace15980509cbb39740b54eb98e5a19b2755c30b06ad399e75e8e668ca319443764e678c0a0c0c5d387858c2a16cc3028eb905311d2e3b486fb8eb61bea37ac74d0e951b9e5d38e491725198637a870d0edd09b63ad86e683eb180c41a81f51d763aac7608e491d8a2e4c3308bbb02a6011c5fd86150c2618140948125003202ac0a78ec717f62fb4031809b0c060e546088e6704b62f643c281790996082c2b986a30aea09b2733cbfb17da018c7338c1e9d8f39245c98153008e180c339807704ae0e4460f8c1100ca399e1d78e668cc33b147248b93008e2fec30186050252049409e8019015604ac5b48b7f00be0254014806d0cc21d543348ec704ae0e5460f8c11075e023c6f3815f182d3b1e30a86110c0609144584ec59c923af42d985a705713b067558ba71d7a3aac2d985a7038a0ada75ec6030c0a3adc4ba4ebb83ea09c430188b09d6f180c75b8eba83eb07d475ac6030c0a25d2358c20f0d4a1a8c3a287550d361ac4759cc231d63132c757c26f0aea15ca0faceab03e918c62e784650c6107d675a81f51d662e9a0faceb51d8207d47558e4905522e4a5e5cc11075e307a339c6030c0a3af20face491d562e4c023821b0c0618145ec8ec5179607dc0c081f5169208645fd8eaf17da0264110804f16d2195c09f875516fe19cc04f8eb09d8b16cc30a8ec3831e0a5a760ceb5174e0a847154ebd8432005c7174eb9815604a275ac2f71d6a3ae475e4ebf804e014a75ecebd0b66169c30786031232069415b8a15039228742f88bb10a02289a75ec6150b660a5a75dc60312313ae63018eb69d6b180c75a8eb785f228a275ac2f71d6739242d985a70c060ae448c4eb18c0a04fc5bf80bf0256049209fc605027d3abe302802100462da45bf813f815604fc0934eab84ba093c0414ea384fa0be416c43a7874e01f2732c6730eaa195a402c2610c063a8c12e826b1d5620143ff85591cca2002756cba30a322eb2755c25903b207bc5f24ea983b22e826f5cdeb167d3a9e0ec8be288db04542368bae9d4b07bc61f4ea384c209740414e3987620eb471c41e783ce2f125bbc0ab1c5d2d5e5bb8ea316ae04b45ad4ea3826a04bc5ba4b7796ee2e740988b5c9d432efc0a98b96978f))) (q (q (ReplayFast.packedGroup 6 0x180c3028bfd03b609a410d821903063bdc5e6466f80c20564022808f0cd61d1434d86670ea619541a9866f17be02145ff81db1cb519be0308045011e19ac3a286d5061619ba4cac06102b20114047866b0e8a1b545f98bd5166a2fc473e8995171d2cd6022830b09be135626a835c962f01bc17f82f70b66169c301860517f230e41298be7162e19c41c08e7d057e2e6c6f380a3055e2f0c48181131d8d2c5e5fc825317ce05640308045011e19ac3a286d5104230c473e8b9b132b11ec05182af07e637b2410c30b0e5f0114337c35709ab0fcc23d44cd8cce1d4c32a8bf904a62f9c77b8eee85ff096c0ac825105fe0c3473e825717aa2fa45c7846d83b60fee1578e0a861b0c34111c3ab04450bfe0ac8061008a023c33587450daa0bfc186847b07e605640308e7d04ae2f540398b8e861b095c5f842ff88f60fcc0228eab0447095c5f9407381460abc6f6406f8b5e169c3018605044601bc62180731c0230b41fd846d088a305c17f8115049e300c12c80831d4e2f8c27e84df103d0bfe62182ff076601840228179049e137c1868e4a888b11b40308159088911b60488f3e888b310c3018e01185a0ecc022808f0cce1d4c32f8445180639ec1338b6e888b180c7008c43185a0ecc022808f0cce1d4c32a866b0e8a1b541268c43185a0ecc0228be309be3cdc1ac43fb844601bc621860300e6380461683b300c22fdc1298be309be111412a8c1702b20fea222c06f17ee02641258c0287f7094c5f186031c0230b41258c3b061b076c6014073844601bc6218c3500e60264601824f182e092c5fb851905a609346218be3061a134461f430d8b5e169c301860509ea26c2180cbe3188616bc2d386030c0a30b427e81bd89be26c2039c22300de310c61a83af00e6305c12a8bf70a3206f417fc25917c506f6111806f04aa2fdc03081110c0618141278c030106076c43d8e3308da2082039c22300de310c1d78061008a056404786690eaa1a0435186dd00e6094c5fb851905a63c841078009022d01ce111806f18860ebc0308159008a023c33487550d462f8c0398bf70a320b4c0bc820e80e701bc5f1822318860ebc0308159008a092c60181db1c6e15ec61f407185f215740de406f84462cd4037807100e60bfc04882591e210bfe0378223166a01c40398c3d02b601840228603011e199c3a9865f05fe09645fd82671e210bfe126807080e7056c03082d3049a01cc1268c3d008a023c180866d0c560bfa180cc3d008a023c33387530cbe302c3018f0504cf088479283fa80e301bc59a822304ce01c40488f11049e01ca038c223166a01bc133817b0c060e5418a83051c0230f40ad8061008a023c333866b0ea61d1432a86d50602093c03884d509be2f5c5ed802703da014a180c22302f601147968e8b17b1099e3018395060a169c70085af09fa081461e815b00c2011430282f705a6097c180808f01222ccc782862b136e137c13343018b4e16bc27e815b0c061814336872d0d920c343158301136e26f42ab89c104ea20940db8642861b19b439686c90cd61d1436a8c3d008a2f9c6188e3508d20d5a038cc0f17ba23bc5fe406f80de01c4129825917d901c6111806f02f630f40ad806100e209541258f2d17b22fec26f809903b630ea0bdc26b183d01c60378bed049e1332037cb35044630f40ad8061008a1854308860307220e541cb801b002a0c1418a806f04a609345f78be9004e0264775808f00ce199c12287530cbe1954366807100a60cb42b281d3095206c2037cb350c060e5400d8605061a092c10c806f00e739ec350406f8436088c2d38603166a38042d784fd072a0c541c88445187a056c0308111008a185430986050b62023c33387530caa159c3158e7b00de26f44db855713820eec4d38461132a105c20680f901ea052c5ab87b080df0184022808f0cce1d4c32f860307220e5c2fc811305a20b34039806f16c22c9c5b284df03b605ea2b3c04517ce302c61381db1d7d0c361118bf9061a024477543fb804201c2186c62b044630f4030815b008a023c33787050e5e19ac3a286d50b4e180c59a8e010b5e13f422285f90c0a3cac5978bd509be2c5c4db856705a20b34296804508d60d6c18683fa966b111c1118c3d02b6018459a8bf31c9e304412c824f184a3082727c447166a2fcc1118c39187a056c030804505a618ac727824d17fe0264047866d05ff1cb436482fe9c9f088c2238c390c562cd45f982d317be0a9417b85b30b4e181415b8908966b088c2238c39187a056c030804504aa094c1258c1117be2ffc3158099011e19b439686c9166a38d61528300966b088c61e806102b60114223824b17fe02641298bdf03b630e412a8c110c562cd422285f905a20b340bd857989a230da0bdc08f0cde1c14397866b0e8a1a6c72581bd0ace05ec15885791bbd309604c8f448d6330e42d785a70c0a1ac2610cbdf17fe23be0ed8e328d6313f404289b68cb30a945ef422380c2011430188ef04461ac412b839517ee0c5461280271cf62dbc048825104b6300c5f1822102f2076c10480530cb21a92358c22311de01840228603186a094412d825d04ae300c5f18c1717ee02640bc81db02b230846168e3507021ac271ac045011e199c3a983690caa3afc6124c218756392c26b8c3e88d701141ac422380c2056c128825b04ba) (ReplayFast.packedGroup 6 0x3c1a167c0a500de018402282cf182e30dc0a8825108f605a41f9808f181e19ac73e8745172619ec71942cf814a2cc45ec806f00c201142fc86030c0a056c128817b011e19a43aa86a30dba05a46078e011822092c5f681790a320e2c4cd8ae704160e24187831105aa0b3c3128f1e82d305ec5ec85af0b4e180c302835309be13f456d899915c215641258add17da09cc10388d4814b01bc2d985a70c060564052816908ee094423e846f041e380473e82bf1e6211c472b82af128e158c4a14471965a3082107c4770c06083a237c4770c060d4c107c8210ce105a63018251187a310c1d983af1e2a207a052c15900c201140528251011e19ac3a286d50cf6029c3978c1f014a0564030804504a2023c33587450daa19ec053872f0cce1d4c345865508ee11f423d83f300e6379c0b48e7d02da2e220b4cbbd02d23bdc095812f179a08ec5b540a788f60fcc022820f18410296037860504a202945f18be70c56267c1698ede814b0564030804504a2023c336872d0e0601bc3018605014a0d4c70084cd014e0b4c4cd8b79133d029e053815900de18ac238846f049601bc2d3860f06da2fd42f7841f15d913360ac8061008a023c33487550dba1a8c340806f099a1cdc16981791e320e1408d8209072e01ac095821b00fe2dc2052c06f0b5e169c30284fd103e029426f899915c20b4c26dc62b014f092c5fb40a58cd21d54351868102b201bc03085f90c0618146218b39099a0b4c0bc899b133e046c08e8209133218a405380a505d214cc26d8dde89bb18ac26e8ae09c6b1d5436e4e2b9e52047261dc2a5037d207e3028c2d186218ac4cf82d304962fc2001c045011e199c3a9865500a6000c72544718c5611c233acbe7090f135c622420f86a60d5c1ad8305061621fc0428c3882fb092c5f6406f80de05f41078097013230dc1278e78841f083c12c820f103e05f43018c0f1c02096c5e58c3a841f01bc23b847b041e121c7158e7d0ce938ce0518f229c57169c2d8841301d638aa107c20f0aaa207c0be8603181e30ec7008bca841f05f40bd825d00de05f423d8477103e11f41f980610c062f646078c371c0239f412b815118222e4c5f68c3b0702028c0bc8f230cee19f43a9872d0d161a9c0b48113041d30fe21584129877207c037847b07e605f40308045181e39f45c980a302ae2fbe0478e6301bd207e037847b07e605f40308045103e096c0bd8259076630dc0a8808f0cce19ac3a987450caa1b54028800506ad207e5f7835302fa01bc03080450b5e169c3028c3b02f613f41d9872f0daa1d14335808f02a2045473c8c370106379c5da84df03b6207a61dcc3b075601bc23b817d0c0609744108c1098772fbc037847b07e601840228c3b011e199c33587530e8a195436a8357060a0014185887f00a62ffc0ed8bde987705f4037815104ba30de6f38bba97df09340be806f00c20114128817b07661cbc36a87450cd6023c0a88de7049e2eea397c3b306a611ec1f980450e5e0c14185887f010a0d6a43fc60307291cbe1d9872e90ef15d43018605137a157433746db90e621dc2af887e8cdf181436d89b282fb01bc2d985a70c06181417b817d012e02640488e790cde0b4c5f7824d1666379c5df8bbd176a39f412882bf17122f0c157851912052fbe037817d012e024461b80991cf219bc169824d1cf62fba61bcde716b92fbe1a985af0b4e180c302825109fa379c5df8bc3176a14640de466f9bce092c5db417d82fa180c58b806e82fb0564037804502fa11ec23b83f308fa05fc3378c291cfa2e5c05180df0cee1d4c3458de702da2efa337c66f02fa0b4c1c08eb4965b19dc6f3875317861a2c0b6417f88ee11f40ac804506a60eac3388de7177e094412d8bff17be076c02b8e9702d905f6337815900de0184022808f0cd219ac3aa87450d021a8c36e867b02fe2cb40be8c291cfa2fbc5cb4b2d82fe01840ac8045011e19ac3a2867b00de308412d8b2c984311ec1f980451e360832596c06f08ee11ec1f9866f00c20564022808f0cd61d1433d8603183e05e4039820d04a211ac593c3bd0ae511ae02284cb1c96076c0f18c06841b30c473e8b9a80e70564030807282ff19bc0308159008a023c33487550d021a8c36e8c2102fa01840ac8045011e19ac3a286d50cce1d4c32a8f3908d6133c61b417d85a6056403085f90c0618142248f190a320e1c107820d137a0e5c29f800902ee05fc0be821b0c4e045c09582e900d6377c5938b2d184f00ec0404c21984e308412d8c38984f309c337806102b20114047866b0e8a1a6c6108bdf17fe076c1528e42984f30841288c38984319bc0308159008a023c33587450daa19a43aa86a30d0201bc78c872e8cdf01bc3378b358c062c5e23b8821876e0e42337c15900de0bfc58b866f076619c41d78f2f1cfa094c7988de71cae0abc5df8ef104962ffa337c15900de0184022808f0cd61d1436a867b0cde094c5f9882117e239f45f78b8e8cdf2c5c0378995049619bc037815900c20114047866b0e8a19ec59a8c1f808a2f7473e8b8d17df3c7423d4b8b87e6037a59ac045011e19ac3a2867b0cce1d4c35782f70c06181423d83f3166a39f45ed81db171609a610c821b04d12e2e33587450d36199c3a98655008a05cc0c181b9055e3bd45c54bdb808a3b840718b90966b199c3a986af0caa)) (q (ReplayFast.packedGroup 6 0x169c1a984df09fa136c570400584a2000404c806f17f63bec12d8ec8800301bc0528001000a05fc13582590106002c1d98e5704aa3cbc0ed800c82ff0974002411b97fe0eb4601400580de181400288d50002046c61e86031796305c700820e8237096c08d8001011a01140bf82671e122f6460b8c0f03b611ec20583f31726028c79186770ea619545bc426780de088e7648efa82ff046c00280010c060eac1d8817f182e2c5c608417f80020ec41d580a500de0b4c1118b3502fd088e10286150c22181461a8e7b048a2dbc11088948237096c0528bfb000201bc2d985a702362ff41c283ad1806082e73e82bf1df5046e00080a507560ec45ff8b3518050016000806f0b66169c3018005187a029c1d983af1e5e094c08c820f1c0239f415f8efb182104663018e76814f16cc2d3817b17f2094c15b8efa80173a0460540058002095c5f680051d3a0df41d682ff17ed00161d88223166a2fda000c0a500de207c000800504d60964041800b03da0036022804d0b5e169c3018605103a218442e855f040e14642ac885b1bfa380427e400b814a00040028259010609ac40f806f00c2044402285af0b4e180c12a8bd503b6218442e855f0ab2216c27e83531d3a3904723808f0ad21e22002c25d0003207c0378061008a180c395800104a6023c33487550d021a8c36e8005014e099c08d817b181e3804608851907160e24005800d072e0464105812b0436088403f8b6882371cac03086030c0a0b4c4cd811d0236002405080a30256082410d8221043a2ccc2b38f3d099a14642378e7d1851099e05380050e560184022881f011e19a43aa86dd0cce1d4c32f806f0c0611140bd830f182239ec1338b68888b029c002872b00c2011440f800104a6023c33587450daa19a43aa86dd0d461a0403786030c0a0b4c4cd899f023a046c0058009014204ac104821b044208742b384cd0abe13542224567970a2dc45e9803f00f1029e002872b00c2011440f800104a6023c33387530d5e01bc5fc860303da27fc502855904dd001612d80018e56207c0378061008a180c31f808f0cce19a43a987550caa1a0435186dd014e00140008c0f02f63804608838b06120da4606400180de1cac03086030c0a0b4c4cd811d001208241108b33000239bc5f340018e56018403782d3023a000402281db009d0016053872b00c2011404786670ea6195440f8005178909a62d785a709e90016053872b00c2011431f808f0cd61d1433d80a500de183c308800517ce307c4108be2800b029c3958061008a18fc04786670ea61abc40f80a500de183c308860303b6159c13480050e5e2b9c2ab858d15d51cbe2ae826e800b207c0ed8061008a023c33387530caa001439b4567814e18fc0378bf91d3a0df44ca8f3508dd09a604786670ea61abc30186051c9605cc13440a78e560184022863f011e19ac3a2869b0cd21d5435186810cce1d4c32a881f06a6029c2b382d317b205ec0ed84df1845159e2d385af09fa029403780610c0618144cd899f023a046c4cc8009014204ac2af8209170a159c10d8221008218a603c8b70814f169c31f85af06a613f4395881f00de018402286030c0a029c5ec8bed02f6076c26f8adb1c962b840b9855909bb086410d8788814f01bc31f85a70b5e0d4c27e872b00c20114047866b0e8a1b540538be70e5e13745f140a78c7e1cac0308045011e199c3a986af103e076c5a085a70b5e0d4c27e806f0c06029c26f89470c51029e0308045011e19ac3a2867b0daa207c0538c431e2e311231fc72b0c7d2f166078bd903b62de61b48ebf18192dae022808f0cce1d4c357860303b611ac7574b2d84ae2fb2395c15902a230dc16a463f8e56207c0378061008a023c33487550d021a8c5968bd905a6047408d80090256082410d8221043a2d8431f8bc4965b19ac3a2869b0cce1d4c35780450c06076c75948d585a625b2395c81f04ae2fb40ac872a903f02940378603103e2cb4605825901062f5c46a8385167309545f4851903be217246ac25917ae302c30a85af0b4e1844301860506a6137c27e8adb13323a0c1028519040e2ffc46a8e7b04892cb612e881f814a01bc030804517f6056459c8c0b011e19a433587550e8a1a0435186dd0cf6207c5fe8385165a094c79d8be8965b2fec605815900de183c3088bd7165a300c410c62b0b1a180c57385af0b4e2bac2ab84f515c1207e0528bfb02b201840228b39011e19ac3a286d500de207c605872f1041207e129881e967302945fd815904ae207e40f8be8870b180c73f400580a60184022808f0cd21d5436e868100de007c002800100420e1408c8b3916e20e5c095821b01012ce60308b31808a076c71d4b2d88f6102c1f98bda928f3a1c56d482186a6169c2d784fd17f62f5c6058c030c56137c570481f80c20114052808f0cd21d5434086670ea61954102806f1db638aa395c061008a023c33387530d5e180c5ea81db1d62000a381cc0307fa2e42314c60315d62b8c2af8adc8c4b2fec2668c0a814b093405244cd8c0a0b4c315899e88e311ec61f847688df180c3028c2d17ee310c70082d31dfa30d2222c06f00c2310c5fb8445061e30d2188ce6702d90c3e185838a80a3008c02842d582b2056c60b40578ea6195402b40a5849e0292167c72b011d02960378603014a0b3c1288bcb02d2) (ReplayFast.packedGroup 6 0x2640008e4d008a180c302808f0cce19ac3a987450caa1a6c0f18b87055e0b3c0dc855702e613720f1c1db013200040f180a909b22dd20f1c001008a3bdc0278b9f003e009c0c1801d06262ea2045c05701c20004726808b04a6136c72485690716136c302812901560d4c338804503c60ac42228bf285631814094809d1c920004726804500ca07c4047866b0e8a19ec5c5847a83c7136c3028129013a39241a986710002393402281e300ca023c33587450cf607c415885191e82037a158c0451e4e2fda0f8c3891735078e0228bf3172e30d403183fd17dd046e5ff8be90a32302a045c35300ae03840458e490912038402b808b0b4e39241a985b108e2015c070808b1c9215a43028129013a0d4c338804503e2023c33587450cf6159c02b80e1011639240f88605025202742d985a7057e15a41a986710236078c339826784362cc20f8c5b10b4e0d4c20b85af09fa019461c8b97186a02141fe878283c72ffc7708b910e0601946f6411b811639242b483530ce2011426a826705622ffc0318179010a3d1a045c3530ce200045d98bad17420e5426f806500022e940ed8099008a0a94167405784b6015c07086050816392472a8129025602ac12b811b011605740aa8b9116e62e3c5c48023027a2d641108ed48237038402b840b1c9215a4302812904ae0274022811b08f60fcc0f18bd5171a2f7c03180df0cfa1cb433681f1011d078e08d84770c062c9c08d847b07e6038402b840b1c9215a4302812904ae027402284cb03c6076c3128c2300c605e434f846b0e0a19fc0f88b9707f70abc07241f18b66169c15f80011c9a0e0477d41e381c23b845c88c0703c6382a08dc0e100ae102c2b48257008a046c5eb8bd5027e2f8c0318e39011e2f9433381f11ca5046e0708057081639242b486050252095c04e80190236076c312863f082215e41fd8b968c7f0fec5ca44118b4e16c420883668af305e40318045099611ac61183ad0d3e2e6438282af1ce5046e0708bff17fa3b845c8811b00ca37b42bc83f306cd18961fd8b8e8af32fa408d817908d5102e0008ba5175a2eac5d0809903b615e423d840b170e05741fd45798002095c5d1817900ca2e9404c8005175e39d45b5405784b60d4c02b8e49091203842b4825709aa2ffc236cbdf08da2e5a244c0010b4e16c40ae8155000a2e2423d84770912104a2b4c09701323a1435044d586160eac0328605025202747248045011e199c334866b0ea61d543a286550c8219ec34d846f09aa159e5c68c2f01bd1356302812901560274724804502f2003c0118b7d16e6076c1578e4288df181409480ab17d22dec26c8bd480af00045d6825b00ad0e560aa80051bce2e7202bc30b075603840008ba501322e840ed839508f60fcc022835700ae1b421cac0011742076c12b8ba302f20eac0328099008a180c002808f1c96199c26587530ae61abc5a0417d80a22dea070c0011c9a180c302825101c22e9c0bd8129003205f428c82ad872a30420bec17d01c3093400086030c0a0ab40708e0102330e545d580190251038615682510002393402285b30b4e18142b38e4902520afc04e824b023211ec1f9832b08de14645ef8b9702f20abc070867d0e5a1a742bc81be88df39245f98b8f02ba0bfa195c04517362fe45f3815d055e11bc33e872d0d3a390c0f18c448233092c3028129013a39240008e4d008a001415882ff1d3a04645ef8b9702f218ac157890901ba081c33e888f0e5a09cc34e89630aae06fa17fc6050252027472480011c9a011403283af0a322f545c782af01ba19f4396866d011e025c0488bb7027a2d8a158c001000a1814094809d1c9201145fc8c4308de018c61e867d0e5a19b417f808e855b094400080450c06135423d83f30ad20df41c88395072e006418283151c5e2ea45d98ba10c8a009c1d9835d0da21b4c36c87530eaa1c1436686410d3e0cb4195824b000239342978493165201142fc8e59174605e46118e9b001e078c0eb82b1055a0f1c72f456989aa11ec1f9847706a609442d385b10ad2392461f456986a619c4000804517662e845d684db09be0c2c76c835d173e1b640ba81d70e0a1a7c0dd44d58b4e09442d7835309fa00040228603000a13541be839500320c147178bb3175e19141d9862b06b21e1c36a87450cd6023c0488e7b16b513562d382510b5e0d4c27e80011c9a16cc2d886710ace392415f84170496099c03185690a32021461a8b970c5613522b4c605025202747248001000a2e6c7a08be7055e37b417fc09701220bfa2b3c24b09b7000475644d587fa2afa133c5a70b5e0d4c27e8bf704d2099a237c04517360c3c5f344459702018c0118eba871705745cd8b97071314645c7430f855e037217fcbc3027a2dc2134cbf909be2f52133cbf917aa2e3c31582af12b5083e26b8bb0814b0d5c037c6df0ca900160ae8161173239245d740018c0601bc0008099000a02943508e7b184a0974135825901062ce45eb40a5849e00160008099012e01bc00280a5041e39e43128c02841f0934052806f00020244002860304ce2da40bd8e7b182214644ff417f97b205ec2d785a70c0613f460784df15b5029603780010132001404b80a51cf22fec6058be91806094c3158bd702fe3a34570417f80020264052800517d2094c13440a582fa0934133400d8b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x2361528ef2811713e42b94085843623a40a0812b1706028408b405380122dba002c24b0009007e16882cd0c4e377a002c5af0b4e180c302800504a23ab40ac815705aa30445ec8bed02f62e4c73e851909fa303c0bf84df022a26c2002ce590b66169c00282bf04a23ab40298085003e30445ec817b1726146415480a302f201241a9860312863cb423d83f301ca19f4396869d037e134460d401f8b66169c15f86030c0a0b4c00f8bdf172e30e4024817901460abc48489030c56157c61a81bf08f61a7c1f987050cfe039200fc5b30b4e0afc00f82a5013901a62238f33055e2f8a00fc2d30c0618143bc88fd12060e0422381f10a320e0c0518be7188605e423d83f300e6039433e867b0e5a1d1432386a70d06003c1048117003e01a410d812b0c51021602982510b66169c00282bf0b5e180c27e808518222f64607817b1726137c28c8b5e810b169c12885af09fa014c75685b3000a0afc30282d301162f7c5cb8c39010a0abc480408b80a6094475685b30b4e001415f82d30116169c2d784fd011a02761538b8c811b180c30282af172a2e6c0f881bc8117169c2d784fd0c06181448189010a322f9c2438c3080a7094475685b30b4e001415f8001168a2fb45f98bd5171e0abc1b78bf9165e16bc2d385f90c0618145f884fd04d224044a0895b12aa014616882cd0892189c003c5170a2a377a002c00504a23ab4003836f00a1001e02880f70b4e16bc27e80510c2a184c301860500a630445ec8c0f02f605a426f85191362044c00387e480a7169c2d784fd05a6014c5ef8c2918721ac426f862b0cde30d4043c3bd08ed014e16985a70b5e13f4301860500a611dc043851913621cc432140878b4e16bc27e86030c0a2f9c6188c4509ae26644d8837f076e260a029c2d30c0618140298519137a18ac18040538b4e16bc27e8c311886111c02940578a3221dc4dc40538c0a0b4c26686751331014600085af0b4e180c3028b4316922d345aa82d30a32266c6f58e7d09fa06f45a5400580022d1407b8004801b2fdc004c447044500165f9825117f20ebc5ea804900022d145d18e590c2a184c2d785a7176e0014047809316c600c41b784f50e623bfc5fb8477076e01ec003c0f3029100165fc83af17aa012433587450daa001473e847b17e20fcc185826906b900165fc83af17aa2fb45fb8447001a3c02001c209001205e408e8bdf088e2f8a000c00304b2180c30280071ca2000c000800504aa2e8a002c00500022e945d081db0c06001c7008bab06fa0144046808700060114029826b0c8a30ac6114007800609540038e49000a000c0008e4d00a609ac08d8057027a1a14402808b0a3208845b6408b8c0a04a404e8e5502562ddc0028051010e2dec23780231cc9015e02880011c9a2f1c28c8ea080a3000c02b825900a1015e045800280a3014430186051ca2014400286031c02000c000804517422eac5d281db00ae09ac1d984df04aa3c2a028c00304b2000c028808b8116093c2b4408b8132000c0008ec480a3000c12a8051000a000c0008e4d008a0134302805304d6020c08d83b3075e395c2b0855b0ac63a740ed8825040e37f2029c25d00050146001825500a2018c0328bf280a3000472680050006001c12a825d023609ac022808f0cce1d4c32a846f0a3223bc5ef40078006095412e84da800b093c001c0010c0618140018ba7025200641568001000639340028bd904a62fb428c825b02f5001600080030dce00140af8153186e305a002c0e100062fec00086e7174e181409480ab16fe15a426c86550ea619dc3338065013a011404780df075a0fcc23d8c1680070384000860300a23804001825304b6001c0aa800508ee1224724848b1739001e3018e010002181408c86030c0a001c7288001008a2e945c38e59176602641d9808f0cd61d1436a887f060a0d5c1f983fd08f62eba003c001008a39245d28e59176602641d9808f0cce1d4c32a887f062a3ba2001c60300a238040708001008a000c043808d000a11ec43f848907e60c1418a8e4917522e945d58ba1004e076c05280528007038430180511c020df40008003070a2eac5ee80991c92076c31f400381c2014430186051ca2015c1be8001008a2ecc5d28ba10c8a0ecc04c81db000630ac00381ba80af180c7008001008a095c43f8019062a38bc5d48ba517562e845d180270132076c02986550ea61a5c1078c2280a300047268057014e094c26d8e490716015c053825309b6181409480ab01c215a4724808b008a01340288c2917022fcc011806302fa023c61e813f186905f602282b280a3015c053825309b6181409480ab01c215a47248045009a0194028808f0ce20eb41d78c43027f11ec6f38405020d01460008e4d04a6011433387530caa014428c817c80a3199c3a98655008a01445c240a78116015c07080010372392472a80a702ba05540028b8902de11da053c0e100ae022c0dc85691c92029c2368384814f015c070808b0372000472681e3040a04fc1d78381014d04fe339821b00ca1814094809d1caa04ac2b48e49008a023c333866b0ea61d1432f86550cf60ac4133813f00da2d84027823703cd099e0328266856301145c8830f17ad078e3028129013a392417f832a837300045d984db174a2eb45d58ba100ca0ebc0dc815d000a39f45c341b983b6) (ReplayFast.packedGroup 6 0x15642c68976800b000c005836f00060024005805100a60b4c0068671003e017400582d3001a094c30a86130b5e169c30885b106ea0c941bc84f30982001402b824100fa23a41db814908ea03cc20940578b6616c40c0806903a2007420a803781ce02ea00fc2d302b2094c72c85af0b4e029c02b81d303ee13cc01b801f00e1015e30a82530c22091416985af0b4e180c3028375010e13cc260806900ae01c630a8611048a181460585651e1901a60c081b080a7094c5fc836f04a62fa45db8f0317ee026c1d781591cb22fc4025808f0cce1d4c34580e5075e39640ac8be9176e026c025808f0cd61d1436a830b1e062fdc30a86130c06052c5b18115025e11f43e087c708ea157c1f9835c803f007c28c887680a3096c001401f803e01445dc809516b9014604d809316c900de302877e803f023c33387530cbe007c5dc8bc916ca04bc015822700d9007e2b28788801b184c30886030c0a00cc0188649006e2d5c1d487a50f560dfc3d1400b84a6096c0294009849a000a003c36308250016169800a800700146f3800317422e9c2d985a7175e001c5d9862b056e0022003cbaf00022cfc5d08ba70b66169c15b8223054a247c231800d122500160018ba100922eb40328005174e2e940fa86030c0a2e740aa809b00a2007c7568bb3075e023c33387530d5e001c71d826f0436155c10c81731c95007e5d38ba103ea16cc2d3801f07560e041058baa803f026c0aa806500d215d4003801e80d3026c0aa8049011e199c3a986af000e09ba028c00500062e945ce809b174e05545d08049175a01942d985a70c0618145d78e75011e199c33587530e8a1abc34d82b71d520a9413788fb123e0b3c2ba8071099615cc5d9401f8092180c2b9825709963c2a003c1dd1761000e0018c11000e379c60b85a7088e00045a4860f06f2304c2f98c1b0bd6280a003c003000a3044003817b17f616bc2d3860f0c22163427a8e691835001e5fd8bbb013605445ec804900022d240ec801f000e305a00fc0610c0618141d684471c7625b44ff82071659001e00684768007001c6f3800280130a9448f4003800616cc2d38009187230d431582b70cb2247a004c0030b66169c046800917c62cdc15b82a51df611242fc8605003e3af2005c6030c0a25b44ba84470a32310a003c005000605640308001000e2d345ef8bff18722efc024809b001630d4028806708ee0274347872d0cda3a7c047405197fe2efc04d80610c2a184c3018b6d029604bc3e387c108ee158c23e8e5c801700045a68bbf187205640308605187a18ac0478a0512f6199c08987530d1605ac23f83791865001e002800300d2002c003808500e62f0c5958bb50b66169c2fc860500a239f415f8b891df63af41578449003f145c28a88fb003e247a028cbc316562ed42d785a70bf2180c30284fd177a137c4fe89731446014450e407382b20184000809b00e62f9c5a18e5708ee0274347872d0cda023c02380891cfa2e32039c09b02b2018402480df075e023c33387530d1601cc072c09d08ed01ce0ac8061013601241d7808f0cd61d1436a800108f60fcc0398b3d1cfa3a3c5a540df8092026c0ac806100022d5423b847b07e60274346868f0e8a1cb433d866d011e0eac10680a307f5027623e803102d604ac045c3b700f5021622f815900c21854309814b08ee11ec23e83f3010a2ed45e18ee516ba012404a808f00e619ac5c487451cfa1b547478bbc810b0564030809b01162d8409787710109022e0ac8061009202140978b71075e01cc0478b590cd61a643a2830b09be1b541ae40858c06037a003c0030116021404e808d04460564030809b00920ebc047866b0e8a1b54004836f08922cdc1d780490b5e169c2fc86030c0a13f4616830b09be0d744b98a23143a173c16882cd000d02360048c42811700045aa8deb1e6a2d42042c0091781002e0008b4717ae2ee40058c0b0012300c042847708f610ac046836f0b4e16c45fe841309be3a4c289808a811b180c302817302ea086411b8bc88117012461d4085809205640308b650126023c33587450daa11ec1f98073172239f47484069800a000c12f40538002180c3028b55168a146416989748007095c2d985a70c0a000c5f982d3056e196447d400d8b5e169c301836f077a022a001c005011a379c00680e500a6045c11182d31bce056422380030eaa1b146f381591de603dc034400380c21a0435180850005045e6f380011bd6088a029c2d3000a056403086150c22180c302824500a6088404a88950eea226c223838117c6023c0bc86a881cb379c072400d9bce0032046c6030c0a02345ea82d312ea25b41bf844712ce2f8c1db8476811b0014024808d08ee045c16982230c06181408c411788ee11f4301860517d22edc04d8223022e04664ba837f076e259a08bc15900c216cc2d3811302d61a3c396866d011e0e041868eb71cfa0afa08ac15900c2180c5f48b63176e04bc04a80df82d61f043dc868f07023ae2046c049000a056403086030c0a029c06f82d301ca088c2238bc1013625d41c0808f0cda1cb4364808c81cb002460140df80ce3bac11140a78c2a184c3088605048a052c05382d301be03842238f4316dd0386302896c81bf18145dc8b65180604bc22387a4814f2d8c5db8bf7025e111c3dc40a5858225e204ec00917c5)) (q (ReplayFast.packedGroup 6 0x42a365c37f1b8d1b2621c83ea8d8b155418646c380ba10c41b1837a8d7f044c16c442588a2109429446b9844e087464a46b7990e08846a246b589260b52358c3c507050f7e249820706fe0f7a357c16b0c9e15f2356c54d04891aae10786be8d5305ac10482dc8d4f083c1d644db8756136a352c765061919c630082e50ce11a4e30086708d1f1a4c3478caf0262320a349c6931a051a8e13383828d43118c195469f9a1e34b40978ca08d3b19441c1469b85a21daa34cc64f02d5145e28b81688d2f162c18746958b7a17b43a4859b8e2205f42cd82d48d2732b409a8c7e8d1f04b40978c6e8d1717ec299855f02fa1da434346718a66081c0b986bb05ad075e051867082eb075c0ba81928d13033c14f46878b9a0c32341c68318c2077c6af468383de07640f68c568d0314d431f467d89260e1a33dc57f0c9e1d3a331c74b065503960728545071d019628c806480db198c036467784d605fa33ac545023519ce05b81288ce3011c5f74179844205e4767466f80860072336c4a10cd717842dd43598766133c1ac4669816203ba333c1531cda038a332c27f05e60a6232fc3ad0cb30bdc10280de8c93081c2ac8d808c8f374c708464588b601dc0a746439ba20e02220c4411bfd19061538cdc8c7f124416a463d8786106c1c1462d89c607c43874609878618b2303c60b0c12181c2488e5e8c67119409e8631890618be135876e8c5b106c09e83830dd21daa315c0cb053118a631a85f08c4f02ac09046258ab20c32309c3e90b6a1302306c5410c4517e616e85f3857e1c9a2d7c16b0c9e16022d2c5b7098d162e133817e8b1309b438882dd0b3e0c3a2bcc1ab0539148e13f85228ad3178c15c4567868615961e583ec8ac30d0c1f8455b80ba043a294c3cb07d5149e13f829a8a4b10cc1f445238bc603ac15c4521835637da170c21505c1147e24c80e08447088c0bf451d8e0e120228dc3431c0d145e37483828a2b127424d801c8a27035c14e413982c604e2276c2150235139e76085ec89bf085406f44dd81ae0a7a0a5c4e3041a052a26dc30b06b201bc02744d9893e038226bc455029d1356013835900de3bb2268c03100f513360588120897f0a9c06e44bd9bfe05c2203c0ef080e043a09dc0ab0276048225dc2f3094f06c41418298810f129c04344b989ce13b42dd44b7863e0c742dd448985e60a5a044c1510111121e2d485f088e309fc14b446f8a8a045a236c499098111ae2c585890c45113e245817082cf01b40b386648487109c1e58e28815302a40774089804204bc0444145828a1a9211fc2430c3e08fa226c53502f9050e0a1807888971be41ca44498a8e0912223c319062e16ea0adc15b0561111631a85f682cf06fc0b342bd82fe09ac24041459d32051215ac2b50b5a0af220ac6a71dc60bf2208c05f1ce1102e2fd8e94880b033c20a43fd81423b721fdc5fb1d110f963028e048013054c00443e38c023a8a1f0c5fb1c35013e022804e80ab011402a43df8bfa147a1d6c5fd0a390ea62fe851a872b17fc225438b8b7e12ea1c3c5bf09790d66025835880db017c036406580ca0e1a1abc04b06ad0d6e025835a81c7011c07140dd808e03721c4c5c107c90e162e083e2870717041f043818bf618b216bc60105ad0d762ff844e865717fc22642db8c020b6a16cc60105b10c3e2e083de861b17ec31743018bf618ca17fcdcb0f850b7e2df84be85bb16fc25b42d58b7e12e2168c74d0e7d0b3e3a6871c859b1d3437942bf8e9a1c4a0bec75b02f90ace3a286b485631d4c789400f8ea6003a157c6cb0d850ab636586ac84df1b2c344426b8e1a1c2a134c70d0e01099e38686ec846f1c3437142238e1a1a1a107c7390e51083639c871e84171ce437042098e721c520a3c767028d07d63b3872283e31d9c38c41e78e0a1ae20f1c7050d29077639686f683b71cb435b41bf8e5a1a3a0dec7550d9d06ee3aa869283731d8c306417f8ec218320bec7590c1905ce3ab860c82d71d7c30641698eba18320afc7430b49052e3a085a4828f1cec2d2400f8c7a003a044c097008a02220a2c0491c85050605180471cc104fe2ff8ed2827b17ec318411d85d6383a08dc6030a45046630282de822f180c29341158c061492072c6030a510386301852081bf181416e401f86fa007a000c001169d02ee0008b4c814f00045a3409d80022d12047c001167502360008b5281133b5c0274087894a0072042c7390d5501ce0a38621028901c617885530481015e21785db0bdd014e733816680a3055c1548e0a803f093c001c7850005003615481d91011002e1fb847f13d9002604f80dc800b00641a840038006094c002825b1d5900160028003049a094c0054005800a000c12986150c22002400f82d3001a01440fb824100ae379c02940578c0a2ffc0388bce80a70b4c02b80530c0a2f44038c21d1121015e6018053888e0382006c01f05a60024002805101ee16cc2d3860505723bec6f38f33001a3b9c47d400d8c0a111c0068c031d4a201a028c01f05a60014302896d000237ba00fc0050002000c1298b450c2a16cc07e8298801b0a9c79940058006094c0048005001730445f6825b02f614640bd8bfb00022d242d785a70c1e1844301836f0b1a306c2798c0f0af62c4a002c60f0012000c12986110c0618140028bf305a625ec4ba825b1872) (ReplayFast.packedGroup 6 0x9944144bd185ee08143f247078e0e2f425f1c1a509892f7e132857e97bb0f442dd4bdb8dd22f4c1c14bd98df20caa5ebc6f914892f5606a81af05392f4e05e829897a311942404bcf88ca2c4a5e6c37f0de52f2e1a384c497930994417442f885e17d25e3c17d0ed20e023a7c74f041a138a463c5df118d2f1624b84c497870d8c5a24a338a921cda463c36309f122e645c853f0a62231a45cca330a6622e25e0c07d029929161e28dd491b7165c34b466b892e19aa350c3c50d4122ee46d85310a6622ea46dca450a7e236a5dfc1a709912cb619c84c68e7716f42e384950e762cb25dec5cb0b8e24ca146c28d01bd2eee24d84c092b717142e585c712b52ee60e384f8976f185c2604bb586c213da147c66902090a36146828f00392ece2e585c9121d2ec62ff85fd15c92ebe2ff85fd13fd2eb62ac872e917f22fc29885330a5a23025d5c3431749197e24a855f0cbe1a1a478c8f10a6614b447a4ba9975214c429988c2975323cc29f8a5e974f119420f8b3d0e5d2e9622c80cd174710e41f84ba18a6214cc4514b9f8bba2e7621d85f4973711a43974b998aba14142be4b9786862e3a594c54f16512e562ac83a90b2a0c325c9c4431be12dde2ed85f494bb17fc5bb48f1963e14e447948bf917e297429f88f08c8717342ae84650c8522fe29b8539117d23865c985390a6a23825c9cb090a7a23c23efc7df0a7a1e5259dc46316752abe2348463155d2dce1438b73015637ea5c8cddd0bd9139e2de84e6955311a45544197893a065c2614b8f8a921c0252dc5c50b8e296a5c6c5df0b752e2e29785330f212dc62978b70971338243814b878a7a05f25c2c7050d9f1b3c38b4b83878a2e061e18aa496ff12b46ef4b7d8a7a22c25bdc53b06521a5a5bcc55f0b9a0e025bbc3c50d2d2dd61948588929310844a44b73850e048c6fd4b718a6622b25a6cb4d0e2d2dbe232838096db178415d4b6b8c7a1b9437782a708012da62ed8e1c8d2f170434b4b658cb20c325b1c5df06c610325b0c5e10be10c8e190832296b705ac1078b5a96bf17742f84b5d883a10845544b558a5e2d525adc4950abe0ea25acc55509e52d5e15f8774949b293429e853b117d2936470853f14992d562998531117908c66ec8230873701ac0bf823707352d4e280870c96a314c45a7c52f13992d361338388969717244fc4b4989a209225a3c6ed0981162e2c58388968b177c2794a9f878a0f0c54f4b438bfa124c2978b41830e0b52389c5fd092614bc3894b3f8b9e11a42054b3d8c5e1202384c4830e1217b259dc465153d2ce636082da966f155c4f04b3587a20072599c1d509c50e2e329838a9663099c38b4b2f87a60072596c5050e192cae2da85a908192ca619f8700816302c40914b27864e1c0258bc49109fe14d43544b138b9a15741c049b193622a4a555c05d06f5299e512855d143926c62ae8a8a933715642af8a8c9333118c2328a66932b0074147898387a616ea4aac4691555251e57d846315c9250e1608834928310841c449098f060432481c5571521240613387510e0523f61a681ad098d23be2ae86868ccf011c33348d5883217d244ac5fb02fa1d24381488f8be60b5243bc7490bd9218608483770209216e1b684f6904314b42978a848d73106c6d8405183be0142208c0950821030601780c08c5b13fc31646b78d721ada3bac52f0ee9100e2e48402826f0b9c09b4175804a05d2292c4510a4919f6297867c8de714b4379462b85e618aa340c4ff0d01002602380088fcb0a043f2451f8a86147a40fc4430bed2076218840e8fcb0bac06f47a58a06064429e863e81830f7406047a3830207423c4c53505b91e1e24c854309850396072811a8f0b16e415d411985020bac08c47838152043a3bfc96905ce1ed23bcc2e70f6d1dd6194867c8ee317044dd88f314be2c2c300876786520e723b1c7630ece14dc29a8a4c8ecf1d8c584853b14b91d8e29685310a5e293a201c41d0786100a3b0c45107d51d7e2e985c90b9e2c723aec5350d020b542498a548eb7178424b84f28eb32a3c1948a5880db00840364053814604bc04980528eaf060c0d84755894600721c9c5c507260e023a9c4210d2901b6048806d009d12fe04b804e80a7054c02984be8e470bc4391474d8a8a12941c680e08e97243c489841b121918b624886810aba18b23a2c53b05b919de1e2830e890b19dc24241678126059a3a1c3d50b751d0626085b507dd194632885ec8e7f054c0b6473b828e1d1a39cc4930a5e0b5239bc49709851cc62da85a9082513ee24882dc89ef13ec2d484f68e5f17141c041d782ae075a396c54909811cae1e1830e89ab0c1c26a464585ea1912394c2f31bc51c8e2a881ab0b4b169414b471f892e13e238ec015003637241f64719862a0e3a38ac15d013e12fa191c3230b75102605a840901dd1c4e0b5820f07511bfe10786fe8e1b171c2f6470b86ce0dea382c49305b91c0e2e285ec87b7167c1ed8386873b0ba41ce4701892e13021cec53f00d6082e0b5820b073917e629a8559092617e41d446f7850a032414e46f38aae12541d446ed866a0d1c00e400580220012373c32707d91b8e02e82028dc31bbc20046dd8baa12546ef46d98b8209f417c867087bf14c41ef46d5892216fc6ef46d199e20aa46b2443d887a17ba0afc15f0d9f099c18746cd80ba))) (q (q (ReplayFast.packedGroup 6 0xa225c3c509260ca43a2837f0895395e17c827d05ad35d624f8d749cab153c2644b958ad61362538c5ab14e11646511897305f2245a027c091009d163e2fe852d0b1e083c1d48b950b221d922c7c76d02d6163c1864d399caa07bc0f581e11a71395672a81d503ca357a72acd4b03b234f2581c45707e121f62e0817c90e70064077486990d23954437887d09fe21d2434cb0310e621b4282886890e7140428588729607142428785111605395672a8b0d0a0e2c1272ac5030a1a2c62246c4510919330e0aa8cc29ca702d40774c7b84fa0b62188c06300c231ea06ec153062203721b3c31b06cd39362a18e52975b034c14f4487834a2eb414b861f0c36121c2614bad8b5a16dc2f8861709852e6646c801d01860a62480c2eb05391d3e0d284970de70a5c30f84c28d8f0f0c20e8901070515a613f85688d83142c29a869b8b7e1a542ca8593168119ee069843907d90c662a481a5032e37a4261829b06320104061801c8c9b1a6c7084415893e13d2185c62107d50bf647788cf0d010b2e12981fa836b0b9c0be4161892a15642e285fd0b7a0b04326867b0c4a2eb40b086c10afe1ccc39a8725059e1bcc1d684e109c60fd40da82cb040e0bf418586c6859705840be82cb08290c2e390830a8d8317142ac849503b2138c16787351731105620a8ece8cf712542ac85c50cf617b40ec874e85ab124c104820f1c9a0b52353c0431bd90eae1d283be86571b0419543578b7e1a9a0c5c18b03a10c2e1d5830b06ad394e24c811a9ca30df4070413f822604fa364c4590d91337e15382a519bd393e0c38744828f09ec0a3469d8d3a17b2726cbff031e08141204e4b80f60922724c26d0e55137e17684de89db151c2764e4786861c02721c1b11c830bc470f462d8b9a18b26bac5411ae930fe1798c3e986714bc6194bff8a5e2ffa5eac2f317a923f62a988fc8e0b14bc382419b8aa2066a70bc2eb1c2d38ee2fd899e937b17ec4de46dd8bfa1b720ebc06103ad38e601a8184970f16fc5c34e37890218bc708459b8b7e166a246c433091938ce178819f052d38be26081970dd938ae17886229c5303bc14282989c4b063c16f4e1d886a1d8270dc19f1bed383e7078b1f0a6e297a707c52d0a622982641c46307c12bf608d825309f903b607682ba95cf0a246414ac5958a2bf42308ae69c17039c15d4e078402096c2c6428f89360cec2604073851e01ca702c5b70b520ae2700c42d0e6113be27785ba955f178427c419b893a066c2614a69955e29a45684c3987a20c925eec5e317b91d7e3af8c389bff09cc1244cad835e32b26fec27f0cd90276103822e811f029c04e808e937b18042fe89bc933f17fc300899e9aeb15ac08d4d418a7e14cc4e849838bbe260a64bc6b71ae5324630d858c991332246ba8c97044e3522644cc89043a08b46484c89991208846a048058496094408d409d84aa2014110809c9bdf060c10c4ded862a007243fc87f000537ae2dc8298995b0bcc656456981d6303412c8568995f32bc47c451f8ada147a611c2e507c52e066118b8114f1379e172897a995b379446c8cac9bc7178414485ba9bbb0c4c46c4dd3989e20226e5cd8d1a9e08746be4cdd857602d42dd4caf9646081c4e14cad818e0a62641c5e3130531fe26185b7052d31be26185b70936127414e8c61818e007246cc283050a0072323c5c50e060bdc3234289851231821d3c03d074d234e46f88d908c2234a630c28b0039313e17c881a988b25e417c891c94d311945524999933229a237bc6f7053a0a0c00e4c439376157c4da412982520532180c3010d0e2b7c2318af6987f032c14f4a718b720ada534ca6908d229c261ec96905f22432341c68303e607bc0f08c4e815b02b405785ba985317146144c3b92160be44b34c398b8e2afa61bc9e3083a27ca61ac3c517b12d2e3818b4b0bd930ce24983a888570d8c215837a9863178427a4c2f98260a5a5f7c3c517dd19ee2ac867b0e0530b60c88df497b32f640b94c2b8b9e19841c04c298b9e174449f46638b9e11a41e48663070110f62ee8637087930963408a2098470f141e48a6e843f13fc2ab821e8dff1bfc6ea4a6b883e29aa364c0cd0d9130862ef85bb0eab12843aa41c38946070c27c4c1f866e0fba330c6610801306e2d1832a8d6b156435a4c1781b60ad2370c6e10e8d301e20c832707e114a62978c06884f109c2944c13832a068c00e4c118bc20724250836109f1303e12e825909ed21ee287887a981b178c7124b4d86522d343ba4c0b8a7a14bc4794bd7877227525a1c6530c7d1ad6285821e844b2f5c387421f8a7a16fc10f817d02e62d0c39981f50afe08745ff421f843e1ccc38887250d6a08945ff48658a02143c4324b558b7e17f45aa4c078bda377435a422b8e2209b435a822b0705112e225870e96c3173c1e484690cc63842318c6311c21223e31a8b60845702f40c7829c843f124c2bf821f0456223c5ff442f8bb610ba470c8e10a5a14cc29788e29807110c2fa4aa388c611945514bff89260eb25fec5fd030e1c125fdc5dd0be92fe62ff85fd15c52b4e2ff85fd15a51a9e0b584930d4d2fde24a85d50aae2fd60db84e297e70cf45d24b57870a2cc43824b5596ae05a2526cb5514992fc62df8b4297df0f0c4f54b8586522e125f6c52d0a6622ca5f4c2c111052f9e0d28df697cb) (ReplayFast.packedGroup 6 0x3ba670b8e1f0605199658e8b2509fe2c4211ece1f0cca08f44744b1996323ba20d6c551035a066c37645138b720f341e78c130a253c8e2d685b709e93c867908a510a7e2392790c53d0a76230a78fcc0b11ca14cc5854f1d8a7a14ec45143a98792044c1d44b0388722c0a5fec419021124062e684631c21145e2df8535036911fe2df8bfc826f0f1408986011202145c23f81369e37245429d890a9e3314c41d74f17867e11b278ac33f1d5d388e2318e22835b06b42604985930a14ec4d54f13923e0b0441d44d98ae213620d6c515035a1322195c113078a0cac63d4f118f1614443e14e238226388a75ecebd04b21e12786c7a10f8e0be43ce420b826a082a785cdd10d0d3c264f0855f13c53c1e07487309e0b285c2978a249d4f3a9c50d4f038b6e16b4129825709e93bce29a8e6c816f02dc0934ee785f20f82068ca6915d9031606280d100392dd629d8b749d83173477340078bbe001a5b7c5cf16dd0276299809c9d5710e47794dff8bbe3b0260fc0351d551a1622b8c1e811f1a14047404f8042013a3afc5e70ebd11b62a1846c972b15045ca431180be0c42637c2f318dd057e2e0815e99bb0a2c66e4b858a9a37fa5aac52f17091ad62fd86b4921314ec5aa48958b7a225210fc5fd043d1d7e2e2875e830b00fc0c247858b561e1225ec4bd12112cc62488501083a2cc2780c3290842162277fc0d3084d212e425850f15053bf646d8bbe9df7119471b4ef78b1a09341b4c36909ed3bd62e385010a7a139a598cb310e55207e31a881e9de703441a283ec831b07340c64ef18b82145a777ce5301520faa370c6e10bd92f660898bd89ddb0ba429c816896632cc416e4eeb95d6044c3f84b199dd62c642af8b1e9dd715642ae8b149dd32c74592855716452df62978b7c9dcf12542af84e29bb31ef429a87c284670ba40358dd9046531d629f8e7e98e70cfc3964bf7822e095c070406780ce31cc63a46ff8a0e2fda1d4c37f0dfe0ea2772c11318f53b8e065810e9d5f150c7574ee187ae377a76fc60104fa1cf276ece1f08e2033c0344edb883618ca362c48f0b2a1b1408d464b8096192a2c3c41b1a95160e2c385830c453b66376872c9c47388c60dc7690d7a1bec60d82d899c71e3c17287a099af0ba4455458b85d20b9c44f43af8b82162a032c3af00c9019e0338c7319ae08b467141b58c0206d276bc55917fd2d5e01f803b02992cd61948b56815f02bc59a4ed588a2034c1f586ab8b720f341e78c1305350eb61d686ab05ad088e28a81ab1d7104de1738223026d1bde17881ab0ded3b4e05581229d9f00e403d40078862001a4b2cc4512c938be5348b009baf006c10c82570e992efe21084e68c973a641d9864a9557005c00881b08c7310c4555454b8a9618e46eb4ad581aa2b52306c6030c19065e71781970a2a1bb45df46f38de617d2765c2f111b20a72764c4c5099216dc30f829c9d8f0ca43a24bcb892e2f2a762c27f019e0a6a760c4a106ca13ca75fc4c30c3e11c2606c27f1819324e1b1871e8af30bc42bc4c8b8b8a281256ac1a907610c2613f8e32843b0c2464c8c8b043a324a520ca410a762b52566c461158d2a86550846515992b3e5678aa315d53af62d585b905713aee1788285018e15e21cdc2e90a7e0e6a118c2e90a7e01ac1184b03867a2c0a75cc551098d144e17985129d6f150c10b86ed08d93ad6287884e9d67081c13e82f905ca0b5a716c41d1a9538961938e249a970f0c194830e9a8716b43154c358a8e085408b49018bfe170461a438194d20e020d0c55103421cda36fc09b1c590c261848d77044e352a184c22d0442350a032c30900c90ec6140890086b70ec436f835a8cbb107c21089d883c7078c32e4eb184ae13da757c499098d13be27584f10b7513a627484ee9d5b058c06d810480df133c037835a8cdf111c3374eab83ee01a2180c30d0b8a0c021abc20706ad1a4e172827d0d253a062a682771d013aa6503842113bd3a9e48a82f912e13a96441889105f222da751cc45145d3a866228e9f987a108466cc91305f225ba46fc9e91422108451748cd91f2237c21088cc98e731cc113821d18ed31ce639822119b13a7645288ab084222d274dc07b047d3a6618383589d2f1d645824e9587f2038a69ec0e70215337e55e850f10a510562b58414989b337c69e81f31899337e0f481eb18ad1b4666f86d09d271504402856d0b193a4619f8e889cab0cfc72a4e8f878610741c14e8d88a210cc2b047138b7e1c4a745c5ad0b6e13ca5fdc44317f51bce2d485ad0de53a262a784c09d0f067c61f4e858bfa14c40be45db88f2176c31d4b9197221c12741c07b048d3a06178819f048139966fb8e17007e399273fc2e902f939f6218855a9cf70ca438241b3836607e2329c65305b901be03780549cf314d424886a897fb14bc5fe40b181620f9273bc4ff151d39d612d82009ce72a142808a8c9ce309d40e282009cdf15bc2794e6d8ba217ec17c82e70d49233e31288cf0e7139a62a38e67893e046a732c215042e06c25fac5d517e915f62ab857c85ab098416a4e6383221ce2056c0ad00390276172809c8b13162443b4e618072020272fc283052d2b9e2a881ab0e6d0bbe573801c851b006c00982ef051919862e786611c2139761e185cf027a119420d8660806300c403e4e5b807601f272cc87f062a)) (q (ReplayFast.packedGroup 6 0x8aa090c2eb0a9503762df8b1681670b941738798813f16dc2d68f2909f1026e2a7834908ae1d0204ac343086e17bc30b86190c25018e22c83f080a716a42d584370a35012e38285f31865011e156809c805b07dc0c0809f006a02cc1ba87a300c6036c12c8e050186007414a8ebd04a609341b78325005a3a241d183a5048a01a2016c36f03ce06040fb809f04b2018c05980fd06ea1e8c0618cbf0196048401a801d060a0934150825b04a60bb40b384d1077e0c4423e80dd183e11b401680470096014c09a8d3480a7026c39f81ef0d1a0acc161404b9b22343469580531935011e06d8153163213ac02580470bd6349a025c5eb1b25011e02383b306b2133c36b8721009637e436f8093028231f2016c1f700c602cc07e82ed02ce027c126825904b61e8c15080c3197e032c09081e704a60c4406e8095005903760d588690826025606e8d291a6234146428d33012a0ecc1fc81d681bb03746c780a31a25037625f8c811932028e051809b01b912fe02980931a32345c1d983f90ccd104e6dd8d371a36014c65541e7816607dc1ba809f0f46018c06d82591c0a0a540658253049a00d4396806907721534209409f806a07dc04f806903ce1534059829501960ee4129824d0827134412241e7839e079a1d0c5c90b8a27e2183c50d1071098e0898b6083cf00d40fb809f00d202cc0c083750196030c06982ed02ce03f403180db031e094c126825904b61f945978755003a189c734836109e629fc2d3832507420edc26887631b7a361c2df81e704c60c1c285850d0af628bc4118e6d102d0c1e356864b08260fe46d941e783ce030418344138c9636aa04fc0b3030207dc1ba80cb0186034c176816701fa018c06d8035092e2ca4268824d04a612fc12c87e5165e0074313836114fe0c941be809f1b0e096c5c781670e0209642a181ab04a61f9413180a5082628bc5138c450ab2163a209c1e704ca2fa2131c25b04b2059c20982630a22079a131c6ad0e2a0a9c4b2409f85da02cc1ba8b8f030212fc0618035003a0d8403180db165e096412689f504c6027c38a426383ee12fc01a818100c6036c1ba8b8f016603f459480c3003a0d8412c81ab04b6032c26882530fca189c1888153060a132c41b88b303de00b4131804b12360a9c6d544bf86ea060405987010c22096c25f44139a5232640978d0a85db040405940df85da037a1b8c1f109c90cb62f184130e6216c42dc82ee816707dc05987a3006a0604721825900c6036c1ba8370837b19e40de832c98e316fc2e08a8697c3179c28580c090ff10cc22883f08f0337241f747159b1a0fe46c542ef97ba0bba356c90f13ee0b04415464b854e243c48c890d123a10742e48528860f361c0528dbd17e224641608a2681670dd40fb80351986096c183406386ea07dc0c0803500c603cc3258cc3016609fc1488b9904b637fc077464b81e607dc0c080350f46039c72185151981018e1ba81f70d5a018c12687a304a6096412d8cbf17f6192c0808e210c4e1c5467f8d01026a33b238ac71519e6339466282d312e625dc2ae897a8e2b21a42368b1909d617ac674464b83ee018c3d1818104b20dd401a83711c8513ae2bd8a1f0e2a28aa1b8ce051981018e1ba81f7006a096c03180fd19860c1e74580ad86c22362031c035030207dc1ba82591cf22cbc6e082530fca093412d837109961ab40568a7f060e030c065862702ce1d5400e815309e60c1419285a707420edc767887f00c6192c66a4063862213ac031804b19cd13ae6638c79025e361a183c3710211018e04d84eb0af633dc67d8ce5060e018c02544eb8f0228ac4fa89e5083a13aa325ccd31992334466780630c9521fe43f8ccb012a31c243fc09b012631da025c04b07662f82275ccfd19f2192c67a43a1877e18ec59483a1074638ac03440ad830209641b884f109d60d8443f80ad02110dc60fb8375006a0dc40808cc31e53096c74546ad849a096c3564e798bc239e2356c3750d5a2e3c1b78e8b006a07dc034854d05e20ee412982450c561342356c375077207dc01a824d0f46094c12c8e211c0a1344396806905e21ab274ac0c507d939e613f82b89cd70f244ed4dfd93da10744ee413785ce04da6e0cdc90cf52cbe00383d1165d029617388fb014a206a6dec91514320b044184d878f161e7416087c49a070c846fe4cc3865e0a6430f8700997f096412987e48e2b142441b467f883a1084427432f80d20bc414c423d8582246a0f3c839101220dc4148835105620ec20e8c4f0ab236d20b3cdf117f61e8a0aac1ef107104d60f785eb1071040e404881b05f220ea060ca171456143c41b409f854e246a016c259013e03f469b8dbb06de370401680f31a0100b60aa82a71986307c2548035060e04040658dc300f23a5465586790cfe39ac04981bd03ce1a34162873f084200b4197409f9b76094c6c38cbf013e34dc60f81f706ea36f401780c1195600c411e8b290f4503060aa813502ce08841268d9c813f03dc07e8d01020632fc6e1809f0e2a19e444980c119870dd46de4cc19c3e187c26044bf84fe17843ad8497096e02b20aec1e9097d05662ff8e7882af17ec30089c282a705640ab815302ba340a0acccc102a205646664cc199863302793c2530235056e178819f053d0186030815a95532aa457a4f25855233ca056c0330159) (ReplayFast.packedGroup 6 0x95c7818c91052d3a6e72b87f7040e20d23fec53d0ff939b62018e6d1ba539c612787e49cdb143c7534e5d91fe2e2e160881a8fbf2e2c3ef4c93853e0a0c04f8361018923fe20188070a1e23fa1ccc51907311ffe2ef8c928ffb1ffc3fe4e4f8806221c28787f490f717ec2fe887b15a5392620189310a1e202a723c403129e143c40a4e4585e212fa165ce81033e09dc1654e438b92172c49d4e239dd62702705c1a5187d381656c8461156d37fe18582989bfb22b450a8eb312e137e64568a15140e27bc4b8813d1d9a3aca6eac8ad142a081c4b84dab85d222b26c9c5e71b79265645982e512ed0f4e30085fd13710d96519819d171e010c24b85df06ca26541818e590b760f4c337459d8b3a0c3a4cac60514662e3c02184970bbe2652607cc0f0fc9362e17487f69a7b374c186435d84fa0d724cac447132929761748a5c9a6f22b450a869312e134d60cf8e811e060a5a057c605050237dc70b81950346030c3aa80ae9a631d5427a4365813e0d9446c4b498a9233520fecb4903f934ae19c8e889a5300ec01f814e8ecb1e2c40d8113105918463b28b6e8807100c30881a518f2149c689cebf01861452682c9d30a7e22ca67dc41d13e933e630f819699c7150c7234cd39b9233e2308ccd30c221d6e6828d128c23100c24b85e104fe3afc0ce81af19c6184430f866b17320c7438fc75b04b61c7a671c403092e3afc0d7819d0bc233ec260843f19da338c0618d3c9a4f189436d830c9a2f03cc3c24cfb99a633ec6828d169a37387c31087809a2f334c67d8d139a1a20da24ec4c51d92126c24e80c49a1b14144194d058a22142450f484385ca1fda33fca6d0a2219fc4214d019902379267dc40319a62ca41df4cd3877a334a37bc0c50ded33e60628e1c99ef09746484cf5938a14fc4524cf384a6096c08d4ce791520ba43dc4cd3880615247108cf3035e0674669872d0dda039c0618ce699e7130c7628cd299db1bb428a84c099ab0d0c21c8cd499cf05c44304ce582e2043a669ccd301ce1452671c36b005a1c7a32ec65d1bf922ee45d84211171337e0b8810499ab0a3c26085b5093a3a52669c5b70b523912665c0c31bc90ae612c82b8824318140904b5b8a620dfc5ad4cc5805a0dea565c8ad05ca25c2330c8af05ca25ca318c3c308ca19843048acb0c612e9e3048e5d1db62b2e05e8eac8e3b034c5d383330e39100e662840315632f84669486590ca2b2c2328ab090cb21942328cca99a7284c284883099a3338c17382e91121333e00d801503612f86280850f106526a630089a895972f844314ab190a214245584aa995522b2a665c5e70a02337a5f0c50915dd1ffe29787fe90b71f8c473806b14a5100e5f083bd0806073c42d440384fe17840e782b686a70d4c201485b9c421784640825d02e2216c27a84f70eaa0dbc067810e94f739243b44a6b9996210c287884594d629ea421c843083e2112397c9990e5d332e5ae841d08423ad201cc0390ea9324630f8c9080730bc40d4829d00722e121a5c83b0a1e286a19bc45706960fac1f4833701890d2e22b83cd1b9203141a583f09993187430c858c998f0ee44eb4cc597c2330e02e8e7098ff140450f4be198fe14042858be1143d330610489bd02d52f8615d8be0990b179c0604c1f8c02307a5f0cbe118fd057e1e1815e98fb03ac02e81c5056a093c1004ba780ba31f463c8ba7190a0072655c53f0465321606186cc98ff285c63f8511057620c2640c28b1c1515de23285bd0a3a15dc0be4c11942a189450d49a98bfa26a215dcc110bc2072413f82bb174f017463c8ba698ff14145094ba798fa039c00e45778aee2e9a63ec1c1032a07fa63cc1a31d8931de178827f1c8230862028296971b1444296886a84bf071c12f40af815e2e3256ac3d11841047e1408ad505c2047c2764c1b85ce0be464184630226306a630c4351da93116061829a98670b9c7114c3185d22e1a2f9c3c50be5307e1728b868dbf035c36f876097ff118c2054bd3825a0f8a59cc11316712dfe31d872896c308143624b3982e61aec1f146cf88a61b3a57ec45502de052471e810886bb081c1ae46a98b7e1aa226ec2f309b90d761bf83c902262ce41ae4965805a04123c4c70f03ea2ffa3a0c1131ba91cfe06985268e770bc45d68299035206642dc868517311c86077810a8e2b010c25346df85e6035c6f546dd91b20a6236bc1231da62aac1d846cf8aa638aa276c08709d91a760c78bf08963063c39c44ab84f60a6a0ebc5c9078609f4258815f83ae12ac259815e896317241e184e70bda1d241368edf09621caa33cc50b0652193c2ca85970d9e1e22322c0cb0c8919de19481e70b2a165c36787448c9f2dd443b464b84f62f4a309c4930b1d050e24f8afc807b00f40a145f39dbe12c433b42d58c9e14d416a857e8b630bc414b45a784fa1b722c7c27d0b960b42025c37f009513ae275818f017a0ec22bdc0c3185d05e605e84ea828b05140bc451b81aa3182279c1cd186113ae2c9859d0d3913961e18ef0897f06ac2a88c7e88b31be409f441380e23a6a1fcc2e717b10e962a3811a86b30bb414e434985ce21f2188c50309f50bb62dc8760858716e41f74249834a1e1a115c2f500ee154c12441f78bfa1cea0f3c53b1e01075e5bf869682cf14ec2488e4e82a70a9c1528ce082833c946b341358a5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f441b41a7892e069c5f1874f066a2362014c4030bce075c2858dbd03ae142c3de81d70ece142c0148363068202bc31c89a9064e17ac2de81690dd2277c50389cd1282082c242402983ae1d9c00380290a1628544ef850b080617f42de81690dd206e4157891513de281c31e8485017a04b40ad8e171baa34dc4b882a305b51d9e285800712962e320ebc00703ae3212056c0ad013d075e00387c3000e2794003894b03ae0d8c1a080af0c720c9c00383d30ece108450647678b7a0ebc50b80bd13a6056c3b388b283af001c4a58a6d000e100c48d8bf90806212c2de8169142e27d40af83c303ae09ec5ed82eb12ed252e295876311c20bc40cf8e3302b616e42db8283050a3c0c067801d048e0d8419883ab064921762ff85fd10b917a62f489e8834f069c5e54577883e15da49ec2e716711f563e78e8f0fa9249e4a5841f12790d062ef834091332bc420f8ab286830d8c31c81c306620d0400e80e9165d2196498841d1271212e2e485cb1279201e2ac8b0686970d8c24b87ff04b62d120fec0050cdd00a6536850b0a25001e003898b0052201c1a583b903f9211612d81fa900f00a400382f1100e06640d48dc917320ccc33d480799260a5a3fec0c505311d061a2803f07e11b7e1c88324800f001c36f834b005101d63588e8f154d001e0148075000d1b7e165802889672cec554407580ea06a40cc862b0a360bd61b0809e80eb00a417a8297013e2e141b0807511b10d2e7228ab083fb09dc2a682f11d02094c0cf81fc800f00a4165800684e708d43f240078052001c122c1ad05e21b7a03dc9f9083a27a2003c3bd000e00a41a582730d920bc42a683b900f60844122434b869612cc20185e71b7a143c41744b38ffa29ac2018bb30806179c2de8d871b7a1ab40528465027a102c3b484b30a5e09b4395884a800f00a41788007035a1b7e0d5823301860a72003c029000e2ac2364c1a9019e0ec201cc2811842385a003c363013e29fc00380e90ade00e45a246319716201a208c5970b96171c5de8411124d168e19489e08a272d74422441196f625320cbc5c71c8500a60148411032d10ce0ce8ced003232b2208c2330c5508de550846312a908ce2db8283050a3b62014c2330e82065c014823708661b7a11bc5eb032e00a411984031c320c0c44c8e1508721b2423a8db10a262192014c23300521d02039ce2d13e100a62f58197080608dc61f81a3046601741dc807d00e6058c52683bd1c3237bc0c7862b04f6074c44c830301960bcc2fd812b12b616f413a820104b633245e081110b46100c1cc8029086237e42808a0913c218c44f84029994235f465c8d8d005208a420845a382e605ac24286bb04120b642d1407380ba032c3d08072846f08cc0cb8e190806226417982369133100c753830d8a0216420cbc3bd061a22240cb47a99b561ef2186c19716920c323c9c7a90f260b9c44c47a985d20b943d4430d880608cc2f3830c9347362c3c541978632065a3fac2571c2d0d963df82e9115d0c6670b828105d6095a186cbe11b79065e1b28233061a288c280819714350c361b2830d032f15240cb828506311d0650d850114450c36201887b19a226f4119895b0b7a05f43b487410a023a9c186855f14291d06201887b19a208cc4ad85bd0b2228245ff89fc86cb08cc2018f1319a2100c1b287410a12245a3a0c5bd1066374c40a868b0fe90dd61ba808e8d270f143a042338466262c34949a185ca25ba4c5c0d705e62e944bfc299129f0d1419988d891ff0f3c39048b98dae068c0ca851a8fbf017477147a1819639f236bc2f309120a7c06a88d88d271a4c119862b187e16b42db828518260d84737451b85e6146a349c2331c320bcc3498b8f14660cd4656469388061ff411b45a392fe262c4d087751345146e46c851b05310e6647d82e5110508de11b83659e260b045c58829106a1b643fb4237937a100c2de8e471c9e23fc72488870ce20b940b485a304f617ac5ed4233846e28cc0d284030bce361c78982331b160ba45f44233846e2e3c1a3833511b21524519819d19da08cc17583e50156385a119c5bd046e2e5c5948b8f064e17ac51981a50806179c1b286ad0bf61a4c3b48d871766063c1cc8555061a34f40f782328d2709b40be872b117108ce2fd85bd1ba63a941608d410466242a1ccc23714662e3c19a8347033a152477b861b1731095e76983e4846f1b5c1cc82370fbe1b5c20185bd0f821e3c3ce87c70bfa05cc35d8eb304ae1e822f4ce5d114908de1de82368733095c66842378dae095c668823684af0a041758df71c2e0f94055856f038e2ed460942378dae22244de85bd10f605fc11b81730d7605f43b484030606253c12b85e90bd61b5c7368b7d0d260c346fe83b900fe323c44888ab1162228c63d8e57090a04bc1cc4c8f987601ac3b38c8f0732278a5bec5bd080626f443d816b04123a9c3718b7d031e27a45148775198d39b6486891511060ee43b3890a929f09d436b488980ba034c21c8ce4910f253c443852f1111253e299853d129d1a4e4bd891f116e1a4c5144e5d92d23acc4f14c3b92ce3acc4e84b7d880616f461e8ea71d4a0ee43b38c3a90f72df45b88a148d1f049434747fd9cda0d2a36bc7fd05020bac36b83e48ffb33441a58e5d10f6100c2f385bd1b7a143c3fe81730d763a6c40442579bde) (ReplayFast.packedGroup 6 0x108477e42718bf61932123c53b166901be1d9806e82c314240b041c3995a1b5a0d0c1a105d20b943d541a191360b9c3ca40af815e068420c81c3068a3344710862b019616dc142805d0dba1c820e1c2e3033e3a1c70d8e33175a1dfc20e86e30ef20d8c1288e8a834302bc00381a1038633443d98e0b1c4230fc5658399031e172c29441c3834202bc00382811bee18ac3a7818f0f221ea429485c50f41068605782e30342067c7438e1b0386056c7198bad0efe03546e680cf0b7216dc33c85e90aa6101c138833106c23c0c19283ab048d1a8e29487170b2e1a8a425c8a505ca25a2421c1350f5920f63ce82e911051eee66b87ba8fbf229c17487b6826b124c09a47d791f60b9c3ce47d18f760b9c4b747798ef225aa3e1ca0b13c618f44f941478fa23a3c3eb41358786051c09a47b391620b944ba47ad914a0ba43da47a78f660ba445147a18f8e0ba445b479191620ba43e046bb8bd2193c3bf45e992ce0b9c3d9456f92ea0b9c3e04357880e09c602e843f06c20cc41bd41c385e234d2057c0af033e070a115c2710455070e0e3827103f5069e2d98e32815f069c15d8345015e0ef40e1425f8b7a05cc35d85e8838721ec4de80070f220d5c05783030bbe0d8c0e182190ade09d412f47979d4e14f4752479193162222292c0c10a49184e61d88a2897f30f44f440af857602ba1e9ccfb13c905e661f8e25174902be1a288e1097e02bc0bc8c611096001c2de83d302e6139c35d8cfb0f2105e642580070c2629b427385fd07a62a4c0bc8e168c27212c00385bd023a0f4c0b484e7124e22645008a2512ee27d41e486128c73283421089e4815f12fc05783d311c216f40b58209000e0d8c31c8a17144a0c9c3824791911624d227ec25d09f91d9e2588c3e8eb7373c1f240c5818a304c14f46df86c22ee236ec3630bbe2ee230bc87d126112fe1a284be8b0321f44ec4345850215ec1b083448ac339ac4ec44bf800e01742de88e1137a05f4399858104c2071c100449d9d4e3042203c8d90c2d0d5e5d9865d09cd031e4c580c6868b303c0e38eb0818f318444440c1868a0ccc669402987e2188414f4007818200a417184bf000e00a41ab849d01820b8c2b08995050237dc70b83e517aa32b406385150eb634ac19a84068ac3001c0148357093a030417185050a2215841408df71c2e0f945ea8cad018e145419a8d2b1066101e20383610dbd1586421881a893b0bfc2888d8b1e210d5e060802905c60694215829681830d5c0608029000e100c17a8e870415030601480070bce373417f8e1b01810d5e28584030bce36f4285802906ae3a1c16d43578a1600a406a8e1b0f510d0e1a187a705d2225a1a1c2e505ce1e4206ac0d512e10bd670c899485b7386456542bd857a1eb41728796857b0b9c174889c83af386c6e640d585ce1ef2014c1d70a22035401484030cfe202211ec2db19a9035620181d70a162454014c1d70a16035456980d500520bd411e81d70a16001c2de80d316061d8c1a18a0713de27ec23082bc868700a406980d505ea10e411e81d70a22142c1a1855b131605c21a1c863083e214217ac3cb1d5619ec0698eff0666188436e423d805203540eb85110a1616f42288c6101a63bfc435885110b22c0c1e4883d1bc211a4438402981aa075c2858ad305ea08f401481d701aa1d9c065850b0806179c2de81730d76385c6de8e871bfa286a17ac23d01aa075c1ab843f06860bd21abc50b0806364a1a9c43f068705bc3ef423d83ae0354282850b1425035606a823d06862f144a0819d1b81035611e8941015a03543158028847b19fc11e42db8872034c30e8560847b075c2888d0c81ab032433f80d481930d0c7468525093a03241e68de481ab001c11e875b05e611540b780cb09ae03545948ae700f908f600382f50eb5075e00381d70f860b6c11e8e8711c108f616d87c303ae001c065862b1d0e22e470b83d306a60d847458555142e25dc45983571449075e3d080070f8623240eb8889047923263e1800706a5185e5cc8017185d090630b861b048121765fc8a2513a628045168b5b143d1e8642e87a1084b034c21247a1800e23240b7885d08061e8410548c9800e0bd43e1835291172a4c54d88c91d66263a42ec40310ba10fc065845502de0bcc0a486690d9a001c105485d8f86001c16d8c6105ea0d4a3e1c403000e082c33fc1a508560a6c14b80c319f1140658785011635122e4ae8e191116081c482442b8b6e0a0c14286ed17c5101e05c8de5063a29fa06ac3471a520354764435398fe285a1a0c3c908d22f6217ac0070b7a0d045738b29034e22fc1a583530a2221740b485eb05e90d4e20180070682069c105434188060d042f383530a1636f21a9c007047a0d06201802906821f0c21f850b15a6100c00383410cfe16f40b486e9059a277c285805d0bd60d4c4f7434180ba10fc21585df06c60d040028bb90eaa380459580410916101a3e1c007005210fc5fc867f0f8515ee175857b1c2d1f0e2de81690dd20b3402e85eb000e27d44f283539d1e1cac05e832702160dec06d83528cff0edc3b1402980520d2c0038029034e19fc3e1851116522b9c45f85bd05ea21740b442f5834e20a43748941034e100c2f386ad07861cac1938701178a187c0ce8bdb05ea2e624a0c1af17951f0e01481a705b7001c11ec4030417)) (q (ReplayFast.packedGroup 6 0x4743d641a7826a066c70c80291c2a069c45d8007069a27744e581a70bfa172c2de816905820afc61f84dd1cf60694754434d8bfa16f421080cb02d20b0415f88c90961069e4258421079d066e0d3802905e204d42fe85cb000e16f40cd82c11c8a3aa42bc852f092611fc5f8873302d2063c14b827b05a20f5c41480af05961eac4f0419b8832001c2f380d30336056c2b2832708fe36f20d3c1a7026a0d34160854b08421f4470d882e8a971dfc70d8828869b179c069815b1b0e047405241a7826a3a1c0d38421058220ba0d3ce87005238541608828826b17f42e58007026a2e841a681a709ce172c00387a70f5a17b43a486fb19a20a0417183e50222291467341a7834e00a421480d30acd0d3609a8ba1034e00a42fe85cb000e386470a8e0b051f0b0426e4135834e066c14785cb000e16f42f681350e910a3e0d681a78bfa172c00381a710f60a3c27382db0f510a3e2e58007051e09dc3d38cd10f7614a4279818f0f5a034c1d8428f8b960a3a0d3c5cb000e09dc1a68029000e179c0d3835981aa386c6de41a78b9617b43a48529031e069c6fb86ba834f10a40d3434d8bfa172c003834d06b2273429884e686b300a470a8e870b96001c1608896869b032c2e58901051f001c2f687490e221d9a13bc5bd0bda15e43a4414f82de032c17981490cd2053a0fbc16f0c8906ce544841d156d069e17885bd01a61d3c1ac4133834e09da031c54f05e60a5c2db82850506131c19c834d003900a62fe85cb000e179c2de8063005204cc32680c9058206cc41b86ad1b0e20a4296841d0bda139c3a481351b1506ce33f813380c617f42e580070bce0a3c0d989ef1b7a277c1e1841d015e284c0998a170a5a07dc273827b1c661ea2099c1b3051e277c4f7802900c604ca13bc2f10a9a056c0cf82770a96033c7254133883a172c00385bd0bda1d2413681331d1d12ae13685bd07863a3c39e80bd095506ce160828f00c6172c00385e70b7a19340d985810cee1d242f6841d0d5a229c4fa80af043e27c233bc52f0bfa138c171887c8b030b044f288a5105202bc10f89e08367124c29785fd000e179c2de82f10366138c3a485ed083a1ab470d8e330ef209ec770847e89c714bc2fe87110ac21ce41e1818f0b0237dc3bc41b385e2124c29780070b7a279441480af033e27842ab805d0cee1c6c39984e3036615fa33bc3c10ac119361de80288ac3124c2fe87110e7a1ce413d8ec282671af43de89fb0266048475380d51dca25c2099c6fb139a15e40998a4487832fbc2b0428f8052172c00385e70b7a10d422880d307d60fc41e085b9064e0a64178887b0c9a09f41478c611b79193608e8c6117150e2621a88ff0ec10a3e2fe84930ca504d613682f103561c8c6fb8297053e0c9c1428283017a033c00e838906721dfc74289c48053018c2e582c1005208f432e80070bda1d24722867f051d00a62fe80070b7a00a432e85ed0e921d1c365813510f61b9c3264135800e19742f687490bce04d435689ef13ea1edc70d851712d504d617880070bda1d2413687470bfa179c2de86770a5a05f409a815b1c3602f4747877e8d97001c014865d0bda1d242fe85e70b7a1b2c35682cb0c991b2e00385ed0e8e1d242fe85bd0d9621ec373c17d05c6210c3d446cb8bfa179c2de82f1059604d66de8135105100a60698439160600a43a485ed11123712014c7110df61b2c3828739064e063c01445798bfa05f47428b4e86b3124c2fe87110e7a1c141e086e684c33b4c6fd406380c605bc22a80cb05e60524334843f0211053e065845502de0bcc0a7843f019a041c1db8030818321fc060819906b1018e2e58063058209842fe80070b7a27744f6882f0786032c1798299053e02bc0ad8e0b04f6063c504887b140e12545a142618582018c32e85fd0b96001c2f687490e220984065857911922efc29980cd1c161fda464c67f105115e62fe85cb0bce12c45df852f11922dc2258c9df05e612c414f42618b96018c32e80070bda1d2413682c10bfa179c2bc8929125a24cc13086ac926718f405e80cc925b182c0038e191c161372494c5cb00c6197400385ed0e921c440658767120115e641480cb1c2e056c42543cf934222aa066c1ab1d7615e42db82830dda3ae2031c0cd00c6106470983cf1b8a0174390492790ee2e9419387110df61c144934063819a172c00385ed0e921bec21c8063064e2e44493cbf317561b2e4e68a0713de1b2c4fd49018bce0b6c464c15b1b79066e0d5819a81af2eac06b489d831e06ac39c89149137236414b489984ca229a26ec82f10521fdc40d82e5177d0d263c5881b069220a2147c5fd0b7a1e2c14787f689770cec46c40d789ba035c5d280430975225e414864f104d222e44189171dea2452442c92f126624dc480892c90c727141bf89da8c27184c4eb485991460b944b347ab8afa27923cac53112511d3e13d82968def17f40be86dd8a6614c4442442b834a3952130c1a50aa210ac13046858a9237a2130cbd518dd06ce13081b28cef17f400385bd13ca2834782867705c62efa33bc7470e9217f44f28135142d06b675d81ac8c9b229c3db828f8a6639fa0cdc551051e066c264834f0ded15ee140857a89e7108433b41618a5a0582251c4a309e50576012815c8937126c69545098b7a31c21e6c3cd0d090eae3008bd8868b) (ReplayFast.packedGroup 6 0xa4111804b0dba2254014891e809700a40258133044617f417881ab0e460a7c19380bd04de24bc78c892284df1c8c1938029000e17f4485890d0a620d12111c04b0052083e107883d0a421f5a107c1ad024105e648984211219056e2e485e70d5a02bc0cb4133847a012e0148007009604ca09cc41109cd037601480070bce36f406e80af0e1a2532025c029000e012c09c85e7023a056c0bc41e781a62fc423f818f064e2eb414d8621058505e62fe85bd013605ac107890b122a220c47d83df1221056e06982f102b62eb434e8dbc827304cc08e87d68267244c485891509e62432025c029000e012a090ce19073103764a489308097242c0258914813714bc29889248097244c279890d1c2a243c5d9841f124d00a6014804b058219fc41a406381a6026a025c029142a012c43d80631162037406089e302661e443e08121137a25d443e8769058220d405783bb143a289451482f911dd048600385bd02420a041758a25145217ec77682c1057e0a5c41a818f015e18fc50e413380c6114c70c816f01960bcc0a48111005225d44de804b0f6622c42de81b9055e308c51440dd80522854025887b1162172c0038a0b01ba278c21085ed0e92307c4ba8e190f22088a06ec029142a012c43d80630183034c58140638052274402585cb000e16f403180c113c60ca4327841d13e600c43c882c1106a02bc50e80dd198213ea06ecdf7031e2ebc6fa40c1805231844a140639162172c00385bd1416079c4f180d3023a1ecc4de8975037205ac273826f04120b0420f8179106a27cc3e08e7d13fe01ac08981388097018c17881350052037402585bd0f82285451480c112ea0b0441a80af026628945338ef281bb00a4031804b0b96001c2de8a151416037406089bd12ea097c4f18421177e17b43a489ff04da17ca12fc0d30e75030601480c0844710845df84eb0b3503762b780c19c36250a031ce45009600a44e88a1500c6030421289e306520b0441a80af1c3604cc50e89bd0ade037451241078b3e0e12060c0630052274450a853b13e603044f183291662287416080af10690306178843501a60302031c02913a228542e580071416079c4f180d302b6250a025c0291d0e250a014c0290096090c03180070bfa088c12f810717da0edc2e582c10856137212fc31900960edc031804b0446382c1dc8bed0052386412185fd0b96001c147422380960edc111806310f600a402582430bfa172c00385e704be334414e83b909ce0b0474e863909ba087c0578a090842278214ec9df177e281a12fc28105d61fd4111c02901960bcc111842d1c322bf2111c2f30096032c031887b0052090c2fe85cb000e3864160862b09ba16dc14288b908b60cc41af8c3906e604a2031c04b05e2018c09ac1ab026a033c06182230672226a09ac1ab0aa60a7409a85b7165904d60d5829d1d9616dc47e406380960edc00380290096018c12185fd0b96179c12f8135142e3aa41ac852d09cd04d600380290096097c121855300c60b5416085fd0a5e124c09a85bd0842283441780af1c3628243e8896f01ba05a41eb858e826b14bc17885cb0b7a17b42948749031e15843a483c51bee04d216ac2f10bfa001c2de89df13ca2084160854b105205ac0578b3705a9097e00380290096018c12185cb0582001c2f3825f069a17b41a487491b7a09b40ad80bd0d6227ea1a6c421059620ba1a4c52f0bfa17b42948749031e37dc165834884bf0b2c41441358f7206d44b64063826a06ac03141358bce07dc70a8e870b960b046de8c3f105e20a40c784210a51041e1dc804b87c6012c45f85fd0b7a041c09a81b9055e0b0412f861317ce209a12fc00700520f8c02585cb117e17f409a82c10b7a05cc6e8816b041e0834083834b10ba097c31282a51d8219fc4194135820e00a409a83e3009600c41718cd10c0a0a045f383650bbe125c3ad85ba820f179c1f18029026a012c01888bf084a17f400385bd020e05ac10482c1069a0f3c057849d0a9a273445186b513ad041e3d38ce706fe041a1b2c2ff0f420d940b089a2820f1eb43d382ff0f421ea419485f8806310b40b7845501960bcc26b81490062041c71e8e5b076115362fe8e7b13f6286c5ad8a12893b277c43189e91e121c4a1f1c3bd026909de24a855f17e9012e722804a834f0b04413419b8eca0f8a025c04b033604d42fe85cb000e179c2de8b51034e09dc0be816905821ccc3b482bf079e02bc70d81331c660d3413d849d092611fc6ef83d70afa27821e7cdbd105239ec41341a79d0e0ef41e740cd9b0e37dc052404b9c8a03342f3854d05820d6402585e91c36209a025c0cd000e075c0cd82c10a960ca473d870f1ba207d4025882d034e3c4a025c5cb000e02bc70d825f0ab218940258ef883af075c105454d819a066c09a80070bce04cc1608d871b7a152c413882d014a0f14258ce17017a091a066c0cb019a04d41de8e87000e0f3e06585cb0bce3c4c160820b1b7a30fc70b8c4f031e233a1a6c9e5142e39ec4e9425f940a28b45e68a22834f1564025419b826a10940144135800e04d40cd81a7069a2e841e7825f139627742fe85bd02d20b0415f882f1cf619fc754425f826a0f3c0cd8ba1034e001c1a685fd08420b044648ea917e2063c6fb825e879f00a409a841901a63bfc2b2862112fd0d3666887bb0842))) (q (q (ReplayFast.packedGroup 6 0x79c0408359016e1374022865d00c30a5c2d685b9053e033c23b840706be0a3a022ce3b19a20d640b486e90606353c6878ca118ca00ac02280550122195428d885b0b8a0fec35283b500c1146e71d8517075e1ac419489c88a2f38ec48685cb09ce142c4f244dd89ba3a7c46f44dd8cfe3a9c71d850902fa1d242dc8b5309ba1644282c47716c50cce14b829f019e02f40628419020203fc218833304eb09d410144ab8db22c2a199c5b704f6334433f85090a0a3a8c0ab833303ce23c425583cc86673a8c0ab850919a20c0c040835903720abc19980d108ea328c1ef8d2f025e1fca282c67f0a1216dc668830300522ecc0f3808106b238ec05b847509ba05a427383430dd20f8c2858d11194634bc09787d489bb19fc7538bb30a1238ec0be816909ce1da4374830d0a16101c2128a0113ea15543588b9b13d10fae4d6867111c90f3626e88ca86670b644bc41e783ae078e2a28bf6818b334418180d3175a0a640ca81a50b7216b414281e707d63a8c06283cd184e3c8405b850108520ccc0f1450181a211d460a8d111976328c09887d90fe62cfc3ed43eb88760fac30c85ee83cf034c5d68195005210e414c85b70b720fac0f1861d03ce2fda17fc2ff0f521e9c33c87ac89f730a43524411882219921b2c36515210f862df85fb09ae05f41f6876908160f842e785cd127513e617487c489e314dc29a8a5089d70d8c1288b4489c73724292430d9d4e0c3475144e19b5e35f428c8db489bb2a54338899085db0bb414c44d78b7e2d02070c5410ada0382258c12307c912ae5c18ef0893b16dc1d888d888ff17fc300899688b705f43b4845a88df092c129820088b718941ef8afb08ca2b0a229cbf11bea1d7431f8329151510b62db85ad0dbd10961b08e8a82b30ca40ac4417948e108451a44118a0214142858b0687c701dc1f1850b156e3b4456c43ed868a01da1f1c0770a1612ca1a1c07705790cae2f684e70e921c441a142bd857a0fec4e087f115d62a6c195896287bf30a420543cf91a2237444688f90bae3bea1d8c38d08dd0d0e1a186810f250e262ab880686ff0d842238cc509f10dce10084f106f50c965308325161a0d9e1948a9886cb221453e8c8314e9039624f80e486b30d6429c85370a6a22f21acc35911c614fc52743598a7614f4460434d9c7613fc28587e9163a256456f893d136906860d08b10868b0d141a484ff167638121a4c23715c2118455f4345867213fc5544339846e2be2192c7ef15322974574431f8a7214f4586400386c20d9c18f85e5000616ea068ca691c5e03442308ac885ab1e6c47b88e70a2e2282161c8f5163e26fc4b08a990db22c9214ecd6b03b2365205dc6d7033206a428d401f91c625445878a8516121b644d54003800602ec00f808e816702cc2c587ae83431f8456b89ad127a254a0a6cb2312be06844a3814c83ef07dc4af428f882e03d4206409b81363772137c603093e260c56a801c848f1c645fb41438ad6050a107c1911955079e04d831503cd07de4de8b2316161fb44dd8ae50b7e24f20f3c8d90ff9078e6f583ec83af0e3420341ad83c605d20cbc0870235053e70f814e82f305e40ec81df18b905e662981ed1ab505860b082a9054a33ba0b0c6411ac5056e0cb84e6829f38a4085414d8fda2a544dd832b15c905261738340826b153c19c85a481370104021829e80ef01dc04d41338b6e0c92090c98d040e2312064c2071195026e5568aff08d22b3a03bcaa3159a2b3a031c4950abe2de41fa84e0807300e44ef404b93d610744ed4039883a27ba018c66d0eaa378a014c0291232012c1db80290136018c0188039000e16f433f820b1c8a20f437b87331e2615642bf888304ca2022018c077009600e40d683b70061026e1de804a80ef01dc2fe8029000e026c0ad80c9107a04cc0a640c99c8a00e204dc039009611540a740778072032402540638a5a1e5201cc029122a012c1db8007007216f429785fd02d60824031802900ed00e6025809b00c600a41718135024220f43eb83bb0c0a386c14086c91c2e00e40eb891f1012030c56a8161122d04d60258029000e0b8c486890b026a1f5c25883c5122104d6216816f08aa032c08481491c2e38f204dc0630bfa00a400385e70b7a056c04d89391b7a24c443283c3015e17b44a68749092a1cf4255827b033e18ac443883d0c2d026e04d815b00c617f401480070a5e04d40a6c4e7121a1074487413582b6012c01480070b7a0b8c090890d121e138c20e8876813700a448a80290136056c031804b0bfa001c2de813502d6082403b413585c604d43eb890d1c2e243c48580bd0786091a09ac16f08aa032c61f8149031e19a45fe8528824307dc0904077921639ec48640638096001c0698e1d0b7210941c4829905c6179c02e81e71b79012e025802900ee018c0bc804b00ee0374014820f000e220c2998895123d0376178813480ef00a42fe80070b7a0a3c03b888704de05f40b48749057e037439c802904de220c0bc8191111602bc40440778052244c014804b051e001c03b890d05e2108448a85fd0a5e2fc4273818f0b2e0a7c05e8ef080ef24344898421122a01dc3eb8df71c2e063c44e80bd0d4501de17880770196116c315814d1c2e19ca147c0c1009509be090883c826714cc441404b805204cc0bc804a84471084489404b800e) (ReplayFast.packedGroup 6 0xefc3a6819f0936238419c89bd00523a8c2c88ea7097e12442df842f02ee174c1a883c305460d34272864b1bbd0a8e00181e3077e1d340148ea30672067c1a88ba5097e1d340148ea3093610bc0bb83c30b22174c75385bf0922375c1ad84ff05ea23844de83ed08ea361424582a31bbd0d6e2218dc282670e8c09940c9952a03244c8422b871228520bac175133626c20cfc19f04550d5e1b6834886a310641a4434d932a1ecc2ab86608693350c2fa43398006078c19941338c5616e4099404589e201145864333884a18aa186c9ad1622254c47284ab150d0c060b583af0d2e08241ed40219816008216dcdd707610a3e065812883c701740ddc2511ce9064e16d884b0f662d3442c41218b7e04820bbc9f9121e0be44b541759536240c54b414f8bf62f1a09cc3490671000e00181358af6006414084b080070174001819f00dd022618d8bf680bf1dfc20e8778808b14d429d8a60804b009402a86570376064c0ba81771ad2094c6c0402b9832139a001c003077a0112010c0291d460222007c029195e017c75189bd06060a5c6a6827b095e00ac1138177079a1ddc44681930ba21a446ef83c7001d000e09c80030042069409a84068043011400180e501220084220814e83af1244545414f91c226f40148cd10a122c64751817d0ed20a3c3438a2e81cb04e40eb8407094a078a010c003008a04e41ab40038cfe01142208003060604e404080211d4e02dc022809106b2334428481731ba2286c50b88ef1425000e022844100423a9c02280910a12000c0148088800701140488509060604e404080211d4e02dc1ac8cd1087e0c040a78299017a030c02e849f0c0605a4374808101ca0ccc2ef8003064e2a7c1c240e5931a1f3c5448a73167224c2010c02106b204e404080450122334418184410602063c0a680b70b7e05a415f80e5069a292c20882ed06520e1c24887e713662b7459c895685db39cc54c40e58b7e05a415f8df509ae18fc2ca85a10eb2139c07289e0829b164418684911c76135a072c3d70652039436a89ce81cb296c3ac85d5125500860a685bf06b204e466880211be200a45d88169057e0174180818f080e0d841bd83270cfa07da048c43505d90086022814d02720bb402e8301029e0a6406180bd032a063c6f885bf093e0d64301808119a238ec0b482bf0dd20ccc0108003064e37d41c3859f070a16fc6688e3b121a17ac54e8a7913222ce43e940038bbe16ac6f8860306f60dcc00184b904960392010c5bf1c7605a4374830300423a8c1a886c10d622802010c05d0996074c6508c6501220084203836106f6369c6f684db1b5d0d4628b8ea2866716ec1bf83510d860f520a7c05d0b720a4c2ad844f16c6053a180c05d00dd0bb606982ec829b10fc022c0c5008904e60d18688824317045f581211505031602e8443085e12f2037c203049a07fa022c0c519a20c0c022818f032a06940d1850900ba01bc0148bb104323a8c0448c0b02d205cc15f8dd1029a03fc33e8431064e0dec1af840680df01bc02281a3032a075c0f184a5173101be0628045034a068c0ca806f043204e45cc850900523a8c0448bb119a229340b98dd102d20afc02e818f060603fc1af837b064e19f447987ed073a297a15ecc2908b50a3e0148a20827301140d280c50a1201bc0148ea31762334452681731ba2065410c8303086203fa093cb01159229942c38a9c81ff034423a8d7f195e30a47084089935a254c585827d07d501be0228c2700ba06940d1819519a20c0c0e9806f1d463c840448b9900ba006425283b5077d02262188b990032049c06884750a0234446338ca301fe0224697406f808a068c0ca8b9907f2017402281a3032a006425283b5018a01140d2805d07920fe41818c27051e02dc66882bd00de144c199406f80ba074c1f9835f07a21414754850902e637446508c650272369c42d802100de0c0215ec0c5008a069402e83c907f20c0c613828f016e063c66882bd06b60d841bd8327062e37d428283de86b714240b98dd102d20afc2f5863f141210841b242bd816e14241e481690dea074c6508c6506661b045a9804f07e60d7c15e865506b6369a1fcc303008a309c14780c500ba068c0d2819519a210642188b9906672ecc05b8603094a0f24273845d07be18342a0846b06650f7e23a850906860f8c28583df10b6328a1e4c4a50c0614ac1ac845d08d61834199c2010b0a3c9a147c0c500ba01140d28509034606540c78cd11e1a0a3c5cc87971d4a00642528333076b03846f6831b06f50cce75383330bf618044f489c11312269c28584f286673a9c2848169057e0ccc2c8830d0c7d0cce0b482bf06c20dec193839d1bea0e1c285859f082e1a5c51a428f8f2e3a9c7528f0d19a2106421886c117661a54186840706c238ec61886f104ea35d42b5825309ed09d64fa8a0100ee0f241fc8401054e241205bc5fb0c022d9c3d8898900d62282022c04500c3017413a4045853e38c40628cd1060601140308ea30586055c33f850911e205f43b482970506086414f80cf016e10b45cc40b7963215cc6a98d81194a32bc11388ef11d901860228ea3018a19fc2848333052e16dc14f80cf19a20c0c0f3808106b2018423a80d11b620f7c65188cd14ca01ac3f94045818a19fc284805d06660a5c2db829f019e02f466881d30052)) (q (ReplayFast.packedGroup 6 0x16643af85c71916148c4db87eb05ee1afa050c38313c101fe3018c7904fe303409281c105de021c2da80c3006d01be03785390a7a285a037c8b30a6a22b2032c97b05ce1f1a030ccd9142101562b5849f178501060148a18807b17ec2ff8aec805713e445a4027944e087c45a40258652041c7634023944227541948b16804336241ee8cb4803f0c7c47a853511c9001600f88b48007017400181a500dd000e00283bd000a0ee401180030c42017408282f305e2031428482eb05c600940138029004205ec077822b0172157c3b887ec804f0014001861f0c360174703824b04a2046c08a84a5071d009600182f305d60c0c178800500fe008c05b862100ba041406285090c2a006c0148021004a065414880270bbe07f436140279bde0b8c0be876901fd009603080048047000c17982f1018a017400282eb05c63a8c014801b029a063c037401b8ad635d41258c90800b000c175830305e20bcc0e9802700ba02d400d8441087e0094087810b099a0014014857316323a8c6358cbd1a2a008c05080550cae224c05f8131007a3292002c003003601740128621020a19fc013861f024206540d1805b076e0012012c0030036110402e80b5004e0bac18182f105e6187c0e982950082030c03c8065005215cc58c8ea318d6354c6528025044e08b46c0824b1b21006e001805d05e600ac14a8ce500060b8c17582f305e219fc06280b500ba00ac0c7814d052a0c0c218801a8057000c17182eb05e60bc405a862100ba0414062867f0a12056c013861f02420104061802a82b700a44788b1901dd00ae043802a820b034c21384391dde042a05ac05d004e071c100825106d1016e353808717ed009e00182f3018a009a015c1bb08de046a013c05d00b602d42b9800305d60c0c0148ea31632368c6358027183a0bc430f8de911c226f4015847d05c6074c21f80551b6a196c0ee842307e613ec05c40b580ba000c02d80b5052a0a440158615087e042c08285e5032612943854105887e187c0d180e9182603e6043808906f502d6090805d0006187c06180cf00c9016e001805b031e187c6f4862105d60bc405a828f03c6142401488e1137a00ac17982e3076e07dc0d0816b041227543ba89e680b70a3c14d85ad0b6e07fc02d86df11b102d602e8003005608a430a81ff052210fc085820306f6080420484ee8057000c30f8de905d60c0c178862105c600ac05a80290ae6238458c8ea3183a03bc06981e281df00a475189bd02f605f411587690d0e02e205ac0f9000603bc05a40f98006187c6f4802b01de0bac18182f105e60b8c218805d020a063c0a6801b99be106426680f91c7611d410980d1003601dc1a2815a842732ec6978d1107fa319a0c9ce530b750536753879702990486090829a820b000c30f821281df0174001829500dd019604380648057000c30f8de905e20bac31082e3051e00ac01489bd11c23a8c0f182c30a1202e436182bc817300a4517402b80060a3c01580b585e605c42ad402b893e000c30f828f1bd20bac18182f105e6188430a82e3083203bc0c7819503460a4426c878104de142402e82030402094c08d855509d20c8403c8c131c7602d405c810504ea058c0c9850109f612141a18bb30056142c57a41938606064c151831f079d0a8e23a83031bb20f8c65d8d110262328a13ace3b0a123c3475387971d461b045d98169059a09d2101c49f0c3e2012077c003051e0bcc14d828500ba127c0b8820309d603ba147c00304530a5402e81ff838e07fa10cc48f09ad084e14d85b700cb20140328f2703f107ee1a784ba8243000c30f85b7100a048479381fa83c71aac1f7419f935a081c472401b80ee006c29c88d2832711d46db80d11766034403b83e30bda14d429c874909660b52077c0ef020905ee54a884b153a2a3c34588ca826701f4094400f999a0aa468f4003801e0d4c001412184a22112032c25104b607e200fc2e512f1003e0018e19001d006e03b813905fa12ca00ac35f081d003e00188b9003e0b2c00f8015103e003a00ac3350d09003e001830303c6007c109801b0432064c19989bd0052262c090830d0042003c193831506260cc44758015026605ec0cf849100ca05ac10482dd070e133c6d28d7b193e146411388f2802b26f41818dbb1b0232946d68caf019208ac26986a5045222d2007c00303c6007c10980291316064c00d821906660c1400a81d307720c0c0908021061a26f403e828f026605ec0cf849100ca05ac10489d506521d146bc8387193a063c007428f937a368c6c08759195e03242e6832910b21a920c9c00303c6007c109802913163a8c25f848707721114314842f0f2e10642d6817709120a640c780bd032626f420c84e48427005400c874d0a82065c109807d04963324147422b936a067e4768b15163a1b644ac417b952a2a3c2af8a9c8267310c4e140658f66157c6f388f8803f0efc19881e3077e1d34001819f09360ce45d282a302660194115801e80cb078c1df874d137a000c0cf849b11c20c0c5d28dd70546048419c8133069a05cc37c817d0ed200a458c842f06ae126c1cb847502f636a46db8da11afe3a6426784b5095a1b4c1f08e3515c22afc57c80651b8d05ee03b81390aae23bc562413389360c0c0bd8dbb02660fb423a8db882670d7c217813316fd0a8e0018ba503c6) (ReplayFast.packedGroup 6 0x16ec1ea832301c104a6094803b0265068e0d18838816b150c24c80b483fb06bc0a341f98b921b820fbc52703e33b1468941e780862e8a0f1c61b053107760ee850714c201ac47a41dd94b201ac47641d78f1a210403588028347068c51541c9800639920e3c0c3019e00720e2c7890e71070643c850d163d06ce2848157102e208c420884d10be21bc43a8491078a175413e81b28377000c06b4125824a34120d9c3290ca506961e5867a8347099445a41a18a6e14d44e6419f8b7a20a4419881b0f16209c71d883105ce059a0a6c3071455052e41189bf0a1a26b208ac19109ad042e0858959120e1e7c49589450a06044c1128e7a821705344ea81150216288208ac329092626d44c9899d036e140c1888b5508961c3c1fa8370821709f42e0849505a21bf450186930f8902fe0148e0f029a042c01b89e7170217040cf81271442125405f893f120e1e7c4b0892b022a251205fc037017e09f40a585071455052e0db84950296155c51540bf817e26d20cfc02910f221d440b85a7104502fe4df80bf0dfd065600188388327000c0e887a31cbd031e0638a4882cf0ca40b34187835616c20bdc5b9129e19ea0bac0031b7905360a6893f0ba625620a6c5d50bae2af20a3c19d0241012e02588010a7e20fa09ac2970c3e34e4129825b032d049e0148a2680bb02cc02e41258a7214dc451405d80ba200a090c5151db104160148838818f106c51d405d90be21e43c68855102e208c1ae884080b7141c3f4404b8a7214dc3fc402395020ca4524400380460aec00140378f8a0b9c4bc4023806e008c140862b00460bac09a4027842a0982011c05b024a0174001804b00460c240134023804615140018309018e030c067808705b6304c08240c78242012c00183090a4e069400f818f19a2031a092c3b9004503ae4bc80eb0f8902d605a84c682432c0c011411b954a18f4568410794de29e409f8a8081ff055c0b486e913ce2e0c1c240f989ae124451040c78a12055c50c8a2b030e309202ec42b0047008c02dce21000500de5fd800280470c640118c7d0005008e0018bfb0096016c01b800306122ea471d8cd10cfe28642848023077a03440be817f0ed2099c09380f902e9008e02580030612016c33f802280b7034c0018e1f0c362d7c01b80030612149c0d28a4d031e38ec668804b00b6031c28483bd01a201740a3817d02fe3a5c3b48267024e03e65bc8a26818f000c01b852700960c240d28a4d034606540c78cd11a360c9c02ece3b143216fc08d405b8096000c1848527034a009c01bc00317f600dc05e80c700060c241248e3b19a2012c790805b031e330c284816b041228640a68e970d02056202dc003006e11c430f8c7901861b8c04388048047334471d8022806f000c13f8e1f0a4e068c02d805d0b6a021c092803680bb186c749405b818e000c18482491c3e149c0d1817b032a063c30f8e3b19a2012c02e8a190242106407f810700b603e20bdc61b16bd05d655e8a8f14b2161c57b415b956a2a1c31e8af282b30d9c530414d82fe05ac1338209070e167c2488385151d051e0858a510fc22394118819f161504de55e8a8f08362bda090cf210a1205ac1048121026e1a0474b41219e42048209bc50902d6082416f83011cee0bb2090c32511e9008e28480231455046e0c383870cfa124458a41158aae0ea2085c6010bfa26ea013ca2b1432009c51040eb9406279c09b8a0e8047286401189e68097012c1848002809719fc02540b987ce16ea05ac4470e85012e0018cc3009502be2f6874904da1c44294863f157229546a58a8a814316f40bf84e704ce165c2e380a081071eb45ba87a680ff021c16d801c80c70c2c70f404b8006012c05a84190e39012e00180af000609fc71080b9000631e40258573016a106413f80630bc6148c60680eb00fe093c0e0832d003a020c25b40638006100c05a804b1c4200e432e8cd111c2042c0c783b7137a018c5f884d71bea0f740eb4063937a16f4031810f830e114a083c19518f2101c00e8295020d042e0018403016a012c71080390cba238429380bd076e3344031810b0926124450e40638ebe26f42de817d02d205cc38d87690dd21be4077810f022a018c4fa41158b7a05a43748ae3028e2b041a089b8821f2c845758a9b1c462914531410b99a226f42de807b02d21abc15f81750ab215747638a54820f039c36640ef94ae2aec7168a8c80ff09fc06180ef0535012e001827f080602d4301804b05d637dc0ca81a3031e38842bd84a505de079c0728359020e17ec03f41078b7a06cc4f4841d157e28f45538159158d03963d6841d0fbd012e301800304fe31e408381950096030c072808705dd03960258107052a063c0018e21016a100c07283591c76334403fc5bd02d20afc01c8df50c7e168c4e7404b820e063c0018c791c4202d420c84031c3e187c03f80ff010e304c16d8bf706fa0d6471d8cd10b7a05a40b982bf0df200e402583c10c7e0e54511846913e1041e0018c790a4e11c4061861f010e04160e2880500ba07e207fc0e701de042c2d4802d056a097412a811a81df039c64080c5805a042a05fc1f102e502e617587f4816f22544cf40b58006388400180b51c2e0bac13f8256816b000c05a80af8bc20724057849f0ae213d205ac06f1c76334400184030b7a06e444a84e7055e)))) (q (q (q (ReplayFast.packedGroup 6 0x18ea0d9ce4101a6100c17884710ad219740d940759c82034c20182f108e215a432e80750367063c05e81b2834f00b4046407585e231dc2f38e410186034c238803f017a09fc00184030c06021c5ee865d03fe18ec0fb875f19e617b43a4826d08ea197403a819f034e36646b781d9105107fe72080c305e211c401f808718ee09fc3018bdd01a6063c05e84031c5606940fdce4101a6388422e41cd8872115c19e83370e1606047138d1707e106ce0d985c50a5219440e641f78c06340c5ca41cd833e278a0d9c0750dd6082439c8a28834f067c4cc41a5874219742f685290e921d1c1368dd100ea067c39785550e9a1f0a0cfc6b11d1e27aa03ac07513d101963bf87790d8e01920cdc361039e057e2f084fd056d043e2df84d702d2043c24886e901dd02963a68675042e0072003c007014a142c00183b90415029603580070bce16fc25480290006361c039819b014a0b045c58c4f105a057c6198535105e0eec105419b805212a403980030bce361c2e285fb000e1f5c0cd819f04863714273853d04be220a0cfc05d04461c0c3a486fb122223ec0be891280e70bac039419b876e001a08ac53d022905f608986a0824f076431640b98aaa081433a40078952000c0c681270a16001c0018ab10172082a093c1270bce000c011818f0052361c0cd817d014a06a42a3828109be0b8410a8e17015609740cb419b80063c4c2e285fb0a76139c6fa8dc5064e0ca40d2805c824f049c001818d834e242a093c003024e142c1de820a824f00a429d85e70006008c0c7818d03320bc40d48d871e262e6404885fb094a01741948df5024e02920c6c53b0006008c0c78f130bf605f434d8df508320c9c194805d08a2034c1f8417d8bce361c41e82c11b15049e14082e1024e006409140739c2e07241408260804b18fc785870e804702cc01189cd004a02cc0118df701a900960598023000601cc0128d9301b3286c20188950e7e00e2039c0730a7e14c40128023016603640be8a1b050e100c01180b313de28544568a0709be107c232864682fb03640398403004a008c05987bd13de281c4b885c9083e17b43a481758df604fc4fd416786fa081408b40d98a6e008c05983bd142d01ce05980230bce05d2012c0b30046179c00185691b79008e01282e308e2008a012c023004a1cfc29380bd080601cc066c9c713ae1b1c4e240738ad2008a012c0230e7e0094011853b080615a44f4807b01b10096011873f004600942b485fb0a7616f40b486e9057e100c29380bd08e20bc400183c1019a01cc4528e6313c5033641a8e7b1051009601184710c2a187c293827f1d8a030c012849f006202fc00e832109b100960118569080611c417880030bf614ec2de8169057e009445288290f4a2782039c329070900962fd853b0b7a05a4374816700e5008e2f3802300060332011c0b30bce16f40be81d30a1e0b046fb8f1b121623ec011860102fe05ac178826704120a7c5d680bd004a01720bec003104e000c2f38f131b0e14ec6fb85bd1012206c0af882c82f7124415f82cf166618fa06cc32901b10256132820e80a7014c04a415f8c022ce20acc2930e29050e17383aa826b14d44c2413384ca32aa093c38f1869042e2aa8e5081ff0f2c2148e9481b316f406c87490bda164c46d40d984da0362075c5bd0b8a1a9205ac75f0b7a1a9405a83fa81c3180441240d98b3a05f2059ce4501660bcc23880d91d5e00a206cc0b3066a070a05fc1cd031a095453840b383ee37dc05940b5846e157403b40b38bce008c78a80288047008c059800319a201ac2fd80bf1b7a0b0428780b5121a242c78e8883065230b205fc06b000636f46688f1d0c6220242fd85bd03720abc0cd40b5975a188477f40b38f0e00a2035c0031e2501062a081428047010405a802300d63a8c2848f210166000c3568b3f1405008e02080bf016a30a401185b704f6000c35689e70786036411989e70b823a8c1818157016609e40d1887d1bbe06e46a28769055e038445a81e903aa316c6ac88e904a6325a070c0b31046041416b854316c1036629584c2817f008c2db85b903f6131c30e80d307dd02d6517804180d601045d985bd004609ec0018cd1016a36f43568f1300ba17ec20e815f112902d60018f1d1b7901ae0bd80228083008c142828300521bb47574023988a000c020829b017a398408580bf0166055c1818ea301b21424790806b02fa05a43b486e91b7a1ab409e80b501c2279c1e18385077a008a070cf210a1209e40d18d451b12056425a85ae816b3c8428480b3017a0c9c07f406b8fe6299447c80b500d6321a06ccea3060639840018a3304f2068c64a89d51b0e01ac45a40bf82160a6c0208003017a00a405f8f130bf6036400d829681b333442de835902d21ba43568e8f00b902fe2a18736817315ac6ba8b9504a6380c27b40b5962223e40c8888080bb20a4160890c8083042c05a8041053602f42f280bf00ba033c07040b580820a6c05e85e5017202d402ec475060600a45d48ea301a23054075404181b20a6c71d85e50006042c05f80cf01c200a40208a4d00ba279a070c603010e038205fc29b000621a413c8359017e033c09a819f0365042e069829a81b30a6c2f28003017202d41de80be816b180c05a40b981b2145414b861f0c2a02e4263405d97020174085812681c3) (ReplayFast.packedGroup 6 0xa541db804702e605ac0fa8209010a032403281c102961dd404e88c280cb12a478f85bf02d602146fa8bf100ea23ca023cbb10b7e10d41f8816b064e08246fa867d038101062548ccf0c06178413f849f0b7601040698df2808312a46678aab0c06178413f849f0b760a6430f84d9071e2c0c1ea403197f638840118003003600dc13f84710a4e1cfc762861f0c2a030c03280310eaa007418e83170642057c1298117077a37dc09e84a91e3e055c01585bf034609e406b816b032202146a383b700e900de00d83bd02f5009643481a304f2053200dc56900360bc4238818f1c8202f408d8bfb04fe000c01180250bc2388463b80d303ee128441c8bb1144e11d4068804103e607bc01b860504c212dc1258aaf005a317a01bc52f170216fc01b817302d21be437481070706242405140418a5e128405e810b0c0a098425b820516b20712012c0f900360bc4238818f1c8202f45fd827f004638840698041004e289c5f88a21004a28ba020ca0f13ee1f144f389790c7a1b9422c8a02803715a471080410236000c25481370bc2006c0c78aab199e011c0878605030a385a087cbfb004600ac00185bf0952055c0878131116a3c7c0dc8979055a055404e40478952000c08d8041026e006c5fd80231c4209fc08e80d3021e049c23a80d1027a00d40f981e1039e315200dcbfb0046388401580030b7e12a42388df70036055c09888b51e3e20e40dc897903de07ac0234137808203e6011800317f620e42818a20808315a4020818f17f6008c710802b02362fc407c813197f6008c09840f997f6388401180030082050c0c7802b01f2385c05e88b50a7a00f409b4143831e388413f84a9023a034c14c862101f204d60f3812681f3055c01580f8808315a45fd8e2100461cfc29380c3017a37dc0ab84710c2a3b14015811b04fe000c41c88b50a7a064409b8bf10bc201940188a27038e0c7402040f9916a14f407c4131821e289a08dc56902362fec0018142824f178419781a5056d046e7108bfb04fe008c0988e4105e202f4238818f035205ec06180d30eaa28ac29a810b04220982085cb8101a200f42df803712f22fc42cd817302d2135c3b486f90dd2165408581070236049c0be813482f72fec001802302f505362b9814c82f728bc515883901de2882098cbfb04fe000c01184a9034609e40bd8ccf1556065c2f08131052a034c02fc05f16da03cc05381859be60612098cbfb004612a400f817b032e17840c7802b1c2e055c09881cf04ba086427a41a583620974251413184fe385c5fd80230952000c0d1827902f6065c2f08e79056e133403482530076326465b8d771b1e342c16981310f5d065e254800302f6063c13c802317f6068c00f802b180a03e20bdc00300462fec0bd827904b2065a0bdc00317f6008c6fb852704f2068c4bc817b04a6065e69c883882f7363c6bb82d30c4e342a0a6cb191b39041e3e98107132104de2df84d702d2167c24886e9151e04dc1c141438046053209ec1570b7e1e34411888110aa21e442f852f0291042e3ee87f30fb21fb43ed83810a8e042c6e34135934a050c56841279386050c576410f8bc235d4129841481db17ec07640ef8a6a14342e6855d02f61cd42bf81e5024d03b634b859f0d5103962e685cf10a503862fd80e081b7118c42b40258abe182c17180250cb2071206bc8d702ae1e6447c889f02922342064c0c9153a2a6476b8a94818f0a2c07640c18b7e14d404140af94f62dba051c3b9018d020e2fd855d0c2101d611780c90652297c04e8986804715a4011405f80063b72011c02300ea0edc02f407390521074415406580621d5405f405f8742388413f805f080619742f687490e8e09b46e886ef00e614f445288ab114e22dc31e84650786019405e870908020a6c0b180db12c901ce20185ed0e92017c254808300e616fc0c781911bee22440da878e8107000c4d184e70d362254300818f1bee209203ac0c100450196201813d08ca0bdc60b81f88047017c201806500ea38841de80030046063c78e85bf0106039403d85fb1bea0f4c044841d0652271a044c7b5114a27145f28caa80e714a434d8cd100e61e42041c023031e12a417f869a80eb017c2018e210742197478e80230bda063c34d80830e91019602f8403000609fc06b83a10e7e0474069818f19a20a643108e3b1e3a139c6038df480bf01d41db805f0806390417884710ad231dc0618e21034a01d40c7803f017a09fc21f8089077a1d7c2548763015e01ec0328c36811317843aa836106fe069c55740658e721c5c133870f03ea37442fd84a90ec6043c032865f01de233c5e88ed680bf390406182f108e200fc043860318ee01d413f843f032e0ef42a38e4101860bc4238803f010e31dc0448075087e388423e8199080612a41508bf70d4e0dec02f80730c4e03f4079880519fa346469980a31b29017e2018e4105e211c42b481a500f617ec061803f010e151c6798c77011201d421f8e21031e12a41bd80f309a2201403982b50892017c17b8205036614d429d8a41026a28e413187cc836716fc0dc84d7055e168424882d712e5069603a82f108e20664720803f09c5065e2f0837e80eb01d42a381b280eb0bc42388e4101a6063c05e840318ee15a40d282f108e201d411a8e41018600fc2f381b30c0607fc0cb81fb0b06)) (q (ReplayFast.packedGroup 6 0x1f94081808d03021e8c126802d04b6132c6c68c651b6a026401d82f1035239a45cc802910f2006444084e10ac61a9c18d8d9f09aa369a01dc06104a609643f28103011a09346c687a31afa1fdc1108ca1007601f45948068811b30fc030825304b21f94081824d1b961fdc178823f00e23b3c14f4073800e36f2030c24d00c201cc04681eb03ca3652046c02d1a9207bc6aa407398ba07bc636406183da07cc1268d94806b12542af8533040e09f40304017802e00d426284c90b6e187c14b4035802e0d1c19a80350c3e226a01ac377068e0dac00b84c31e0e145200bc035066a005c6f2403588da005c01a851500e60dbc6f283911871005e046836b0032005c074881d0386071c2278860811b10c4074808d0e5a0dbc398408d885e00b43ff80c70032005c07f8431006a11b40148b190ae6288400c80170e462e640e3827903460bac0a68d9706063a8c0108a990a0e2132044c5fb0b7e0252042c4df04ba047a041c0111ae9020600d8dbc80ff119459e8b6e80f7054c0a040738a2a3a22037c1ab0165018617c83ac80b707840f98c508063025c787402f88360182015c01b000d00461dc8e19006200ac01f8011005e186430d812880972ac40c6864f00b900c6018846d073e147a01ec5fb01d500e66b081df18c500c670c8dee805f092c6f7856d0a821632015c0030ead009605c8dda804712642a78bf680130f0c2e6846508362dbc0578c2b0ed21dac3b7826d059a09ac31e83ff090600bc00483550379007e415889913e9007631b86ce803715a400e801b003e00945c780231cb2093c1d38374804700742f0801f092e09fc00d8a33171e067433781cf19b9007e00e801b111e007c05e80d30045007e00e801b04fe0a640e785e1056e093c67b401b803e000c00d802504f200742f08e210056183c30a85f108e200c401680a70346100c04640318bc209fc5b682b701e638c4047402b803e006c00e85e104fe19ac01581c7096e1c7a015c49704fe067405f401f84fe0a6430f801b053600742f08701066a073c680401b8036034c05e801f0045006e13f80031c820a6c5558e21003600742f0801f005600c401e82b704ba34c421f8279006a20c401c8178807b073c00e40318036390470b847f01aa2864201851300de00c2015c0031c8209fc14d801d0532188409a401f97260076710801f003a012c0d7807f003e012c00e8025031e00ac02d808100061d7c20185bd017a00f403d85fb00e603341e98089083a229c09987b6807b00f42f6874904da067a02dc01f009606bc00e805b00ff030c0a3405b803e0094025802b184e063c5fd800304f2068c03f85430ae62c645d8814d1812326c04e81d703ba016a03fc01f009600740d7819d00cb030c676403d8f5a33d444a89e8805700740258295003e06bc0ce80bd004a09fc040802b08061d7c06183b70cba17b43a4826d04ae0192015c01f003a012c14a81af033a063c5fd8025000600f406183b7028e09e401581a3116a28ac29c807f08ea03445b98c01012101fe03f8573163211d40688d9a8103034c00e406599a201fc4de80a1033e278c29988a4809700740f8801e803b2fec00f802504fe000c70b829b19a2063c0ce81af003a028c1db83bd00ca16f420183a100960494040807b07a617ec044841d114e1edc09989c6810302dc273404b8742000c070804b00e6139a032c18f116a055c0d189d513ce018e2e08cab0f89011e36d80438ab2299a00ec01f04fe0a6430f8171003a16a402188610981010e00f827f003a16a414d819d0532187c0738b46803b007c13f82990c3e0a6c0d7819d003a0cd45dd40318742139a012c2f1035611c2011c01b1432100c011401f803e00c41de801b1432100c0428a06803f00c4001801b10d2007c72080bd01a6011c011ca1b13de1b1c4ef401f800600c4434801b04f2008c012801f017a033c03180690d060404040401f800600940c7801b115a09e44348e1708fe007c021843f00ca020614e803980722862032c85110de211c20e847f10d221c4437886d01ca0322021c01b1c2e11fc00f8003004a333c034802d008610fc385401f8a121ea40018869003e0e8432e806f09cd009600d8003115a09e443485271d8a02f401280631a72094c10e83b70101018e428887110de1b1c42340258a4e02f400d87a9010601bc06c4023800609e400d87a9006209fc08e873f01a611fc66782990c3e186c31081cd08720d643a0806307e20cbc2d585b50f0a0adc17b847b048e00942de83a102e63744011848d01ee1a0c4388d2710d5008e23f85bd02e637440bf8269004602d403240318bba18a421e801b173e286c5098a0713de285c4ef841b0061020e5798b051622056c55a8b0d0c861b9200fcaf3160a2c4455a8b0d003e020a064c53906550076144801d01ce0ae464040c78bc6031a051c451086a334c6e4833b07d1027647a87ef19562982048c2051bb5021650d89ef083e11947048b4a80eb107c5c44065956e1f8c4d7813f15b1017e71f8008808f006c50c40378a72141c2ae8036808314e401bc69917bd00c623284810c5e2c4a011caf515e223bc577401b8ad200dc00d8c77094209fc0cd401b806e006c5fd8003004600c41de84a900822aac6678e210056178413f81a304f2011c048805f1c3d011e2548f1f1762063c2df862105d6) (ReplayFast.packedGroup 6 0x17402d85c5009e012c03980210a6a1622025c01b000600a425480550772012a03ac02b0036000c02e80070c5630fc02d802909520f0c027830f04ce1d443818ab1004202b40d48082809f179c00d8007000600a4301832900fa15141dc8b7e8057006c4c580068043143c28588368023004410d801b0376001a008c02b043612a42f3804f0006016c2e2801b004201740358069005230fc70c862b0786063c041827b002219845588606809f006c03b8021809e142c2f380070a7a086c254805b0bf6171403a84e700060bcc70c862b187e032c13c805d06063a840ac818f0ea62f240104075800e086c03a40778052001c10d8055002201d617280031c322e2c1cc401180b617ec0148541000e14f410d84a9170e1da40018e19187e2ac4008818f0bf600a42f3869b09ae3a84362404f800601ca015c12b0055011630c861b16ad010e2488503022900de03b8507027100c62e08132803b17ec01b400980120e5c2ba847d077d002600e800900862e4c0184043942616fc29a804f13f900c617380750012119402187691dce01142df8535009e00c2022c01b12a5010e17380750bf61bec043813f15ad007600482e7179e03040ba87688013022c02980451e2e2ca42ba82e708ca173c004801d0226010c331401d95b629d42968559003900261f9847d08ea15d40228b2901163c5c2b9805309520b9c23285fb0aba2f3c62087690ede37440b986bd04da1bec135852d027e002453b408b808a2ca419f8575011611b42b9408b96520b9c03a8a21179e1da437d813f0d7a157423285cf07e611f400d894505f2395c1028e4d08ea2b94620852d0815011604689cf17260b9c03a8045011a2884047808b146d023e17384650bf6106c28e826d10fa1cac2958b26808b0b9c03a857514a201142df804f148501d623285fb0aee01d2045c08d05ce04ac16485fb0116044c09f86630dfa156437a808f1442338c52f408b88ca022c521840300e9023617385fb179e1da43b586fb0dea04fc0478a430aba0b9c0608bcf0ed21af4136876f04d600244e2805313990026173846508360f0c004838317a6120a045c4651c7624844be87c905f23b9c17387690ed6021c37a808b011e0234521408f8b9e107c2bb85ec811b11f41f9847500a6110c51883030d71022e3e58a3f14a6249460d8980810f16fc226407f80363712028c01b00a101f600d818c80bb006c02e40738036082a036c01b1e2501ae00d86ac80d3006c6c3405b803601aa027c5ff029100d617280348093016c63481df1acd011e1188167073500ce19a87008063006c4a2401d8b82053a00ac0cb187e0bcc0b784551a52129a006c01b12390006065800d00d200040818015003a319200ac00d002601a400081031ac6012400a8d8d013200cc696880910761dcc0b082ab099a343c0a880310caa196c15881bf02da119c71b401580020034009804701e20052023c04d001a004c03480010206358c696804700da013c2f38d87021a133434f406d994209e4313821b0d3e01b2028c5e700e5013e0008069020600340098d631a5a011c650804f0cb6076c0288161058d0146266807d16d202a2023c23b1c62353c10d81ad02b900ce04c80f1027633bc0288d0e803b003400980f3002b0584404400180d200340098015000205e40468033011e03c40b0891f01961f5c06180d3019e12fc023824b123609e40b8807f1d4e001c286853501da0ca448e801d121501fe17880dd0aa206ac7414047888a247401480870a822012019c013001a005404680690196058c0bc8f0d0066314c0f48d3b0476043464684cd025e341a019c2a503be23ec1258c5905a63124266810c802b003400980151ac607846d9401581fa00cc00a8d328067011c065800d002603cc0b0806911f607841258d5705a6189c6834015801a004c07981610066032c3ce807f002a024c0b289130116329a00ac069001a004c079816111f6247c17d80d3121a032c061877d0ef602f467e80910766005203fc36f1b7d0056006801302c2243448f80bd00fe0b142f3800707261b1c6de845f0d5a02cc00a8de480ff1acc1598e3f0d1a038c03f816c808f004c02340918cce0ac436386b30589023e69081df189502366b181df18c901f60068d871d461a7a034ce17001a046405582810c56048a006c013060601840068047853a07bc0f08d5a807717ec2ae85590f7e278450e85c1010e13b405288af0266273a006c83b06060a0400682eb0c5602c2006c303050218ac70b82eb00260974046800d004e00a44048069008e2e4c41c400d801a0234181828100fa09743158e1700c20b240098e31011e00ec6de80070346205c6ad82a919d100ee5c9803b106d023e6b68d831b2e01a40a28ca8801b0234181807d04ba0184726802910722e4c023800c811b0c0c70b8df7007e030c0a382810c561114046407d8606385c06182810c5637dc01f818300fa1114090808d9b7a001c41c407d8606385c061808d00fa0412046c3031c2e030c0308b9304ba0034023807d9d6e0722006c0131ada33fc0068d9680d335b41548cfe80c3092c738403b8aba20ca009c25900d200ec126806104a6004c6e587f7048217da009c061020601f4034824d00c2094c0c4828d01be1fdc0098079191101f601d8df103a101a601d8df10f4500ee030825304b2))) (q (q (ReplayFast.packedGroup 6 0x385c0818303002a179c0348007004a02cc0d7801102e201e43474015803600a400385e7004a02cc2a181af0865004600385e700de0092003c015003600440148007087e0084065802a802b006c00380110952000c00a402b85e62bf2013c003106d00960018080803b0014001882a8033000c03e4017800a040a006c003000a20b2005c5590e720afc393876b16ca3b5a004c005000620a2002c00b003600240c981cb000a16dc25081c70531001600682c10012009c51785d103a6006c005825304b21f940ab80171456096c0c98019003a393433a8e691432068400281a30b7e14342d7401d831e1f947518a2f1456009451381ab143214344674019801a0b040048027145e005c515800b04b6006c0c9825304b21f9400e829f187e033c3e280190826009200cce4d0cea39a400c8a18804f002c00d80091726064a004c1d30036002c12982590fca005c00682c10c3e185417880090b7216b40c5825b004d0026178861b0c3e074c00d800b04a609643f28017001a0b0400481d104b6399c7068024804f399c5c98025945628bc7518979116a1924513400985e2186c0e9801b0016094c12c87e5003a003416081810536034c00482a71d4612fc752805702ee009403380f500261104017402585e20bcc71840098016060417882f304b2007401280091c621ada004c00b04b20bc4179861b04a61f9400b800d058222d445b88b311221e3c02b88a7001211044554025803a002c1298d7303ca34fa00ec24d001500664ea80891169002e00b800d03a6002c0f081d9054a006400e82791b1d007600581e1001a0aa40ec801b003a1a0c67580f31c2e0c0a00ec0170032074c13c4019801a002c15281d503c2006469c824f1aa10066006800b054a07640f08019046a09546c74019801a002c15481d903c2006c178801d00323ba434180f319d50076178800d00160a940ec81e1002e0b0403d80491b1e03cc14c80fb04a216b42db8dbb074a3c8c2fa8b188017002c0268683049e002c0268c4d0d06074c00b8279046a0034160801b009200747388ea2803b002c026800d03e601ec0e98683002e09e40138c4c8017007462b8017001a0b040e9801b004a01ec6708303049e0a0470b8df71abe097431580fd020200046b88d23005610bc2208479001635ba015c18f0186033c06981d3145628bc0d1803b176a1012012c025003a315c00682c1003603cc3348e17085e0c0c7518d66804b007462b800d0582006c684802501ee03cc6918e1719660c0c0968d671d463c3407d8348804b0074006801b00f60c0c175828107c9007600e8025001a0b040f781eb002e074c515850d0a0e28bc0408a210bf608f402c8e45165202b44f388b513aa18ac031402583de11042178017001a074c00d8443172617d42fb85ad0c360a6407980fd0002009400c8479006e1b42012c01719b634742ed800b1ab900760068c4d0d06007402482a7188e009400b81d304f2009e11c801b033206a421788731731009600e804903a61a0c6268017001a0b0400d827904e63a8a00ec24f0d05005e1de8017001a0b0440f8a190b7e28bc2e885fb03a6006c507801d13ce009417980cb187e18ac70c8ee9031e09ec1428ea3004e28840c981b70922140c658802b13ee10c46b183dd07b20e2a015c3c308ca09c2013c5ad0b6616e404f836306c201ac71c8ba6804b207c00682c1141e00744f38a2f0ba2005c50c81d30f8a00944bc8e17197e02f406780c3004e28843aa88c700d60f0c232841b16d61822013ce1705020bac3e28a2f0bf6140c02088b5004e289c2978038804b207c00682c1141e28bc60d8030803b00341608a2f023a262c4bc803118361f1200cc0610605005e122800d103e0b0445a8a2f0a92005c39b87871bee2884513803512f1005e006881f0582074c00d819d003a0d2c3d18019038e385c1818ea3002e012200ec1d3103e01ac00682c10039006600c81fc803b22d451785fb077a283c5a4823313ce18ac2e0802b0f8a31d45eb400d83a60114006801d004a006c059818f0a9201bc2de805b0052220c11985fb093211b43158c73064e1e74023807c804b0074022800d003624541de8010803b074c022800d003a006c028891505e6032c70c8011087e2bf200ec02503a6011400685bd003601bc02d8029123601a444185431c32070c0198399003a245a012c1d3008a00342de801b0256016c014891b00a217ec05984990a2201bc0c78883107a14e4099802500f9008e1c68022808b006c221804303a6110421785f70bea186c2d682990e960002021c43b173a034c2d585ad1bfd00c600d8911006228141608a031726110c4fe86f313f603bc2228a0080630b045018c03031e28141608a030b5a16a431587b9008627ec0c388a90bf6110c02984451d22276c50080311391010e1608a030bb227f450280ef103e2802020c2e9008500961328025008100e613b871b041a1c943b6865e8057106c383402185020212008c02b0036016c2e285e70052180c003801100060bcc70c8c3f0c56017418185b90b5a0a14010841900fe17ac2108ea112de013c02287691c22117c5b1840d03260d7c04d80bb1c7200e43fd40458036001c315827b187e063c00180290c061c4435e82df0c1614ac29d82d705b201f410281110e52011424e40218bce000c03a806b0056) (ReplayFast.packedGroup 4 0x17c304400d804a000c002800b001a0064003800d001f110c0b0400d800e003400180050086002c0128021001e00940b84021901a203c20d880a801b001c31585ad11aa009400180050016003400cc019101d0036012800b000a0aa400684750042359200cc80d0c66206200bccf100420032005c01b0006005c0038443000e37dc70b803f05ee1f940c181190156002c3768515176e17da005c00705ee37dc3f281c9088a063c129811916ee17d433485c3003201ec00282eb0502000c01388151062002c40c4019800e0bdc08c8b770cd237c43f28003088a094c012801902c20014013883109fe001c00189f11412106c0218848804b11040034023800620ea010c0030042036c42740218006118423488668033006440989570a1a253200cc0190a0e140c4a84019906e13fc408400180060002009c01b002500460028010802b18d41bc85f6800f0014003819480230b1c003c0150022006c01480070bce0094059818f000a16f4001806d134601a42fd8021077a20dc0118e17020600ac29c803d0aaa157472682050462006459488328057004400287f68047179c0038025003600a4059819d035e150c0324021803600a400385e7004a02cc0ce81af002a180c2a180211996030c06982950046048431d845d0c45008600180050036)) (q (ReplayFast.packedGroup 3 0x2c001843700310006003800d004a0c0c70b80010086000c0028009003a106c417400d801a003c003844301e617d42fb85ad03c5003e0038443001a1e0c0038443001a0094078872102e20a14315400d800e000c006800f000e000c00682530022002c012841908f2093400981711a5e3494666810d002a0efc1fb802d00e2007a009c0cb018a30fa008c007004a010c002800b0006058c01080070006003e2218012801b0094002800b001a11cc00b400d801a001c00180050086002c01281630022003c010c419021202f400cc019105d003e00780068033008c004860900390046002880d101e2064008880b0d66) (ReplayFast.packedGroup 0 0xd8007085e0004003800d0606385c05e8025000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28723 : (runProg 6 (evenMask 217) (s28723,get4 s28723 0) p28723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h69 h76 h87 h90 h96 h100 h104 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s28723 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2212,Z6521,Z2212,Z2212⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z298 u69 69),(R Z5192 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5772,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6930 u116 116),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3443⟩,⟨⟨(R u76 Z587 76),Z5426,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1579 u23 23),(R Z5852 u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2668,(R Z7292 u116 116),Z2668,Z2668⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5536,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R (R Z2904 u40 40) u64 64),Z7659,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5111,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R (R Z5645 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2254,Z6608,Z2254,Z2254⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z392 1),(R Z5234 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R Z5791 u109 109),Z1341,Z1341⟩,⟨(R u121 Z2547 121),Z7005,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3517⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5456 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),(R Z5870 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2766,Z7419,Z2766,Z2766⟩,Z3793⟩,⟨⟨Z903,Z5566,Z903,Z903⟩,⟨(R u104 Z1952 104),Z6244,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2946 57),Z7773,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,(R Z5729 u109 109),Z1124,Z1124⟩,⟨(R u76 Z2287 76),Z6705,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3319⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5265,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u28 Z1403 28),Z5811,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7173,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3595⟩,⟨⟨Z689,(R Z5483 u109 109),Z689,Z689⟩,⟨(R u100 Z1751 100),Z5972,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u126 Z2800 126),Z7508,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3839⟩,⟨⟨Z945,(R Z5585 u127 127),Z945,Z945⟩,⟨Z2083,Z6340,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7832 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5171 u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5750,Z1182,Z1182⟩,⟨Z2402,(R Z6837 u116 116),Z2402,Z2402⟩,Z3373⟩,⟨⟨(R Z517 u12 12),Z5299,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1498,(R (R Z5831 u109 109) u127 127),Z1498,Z1498⟩,⟨Z2634,(R Z7225 u116 116),Z2634,Z2634⟩,Z3675⟩,⟨⟨(R u7 Z725 7),Z5506,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1794 100),Z6052,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2837,Z7597,Z2837,Z2837⟩,Z3878⟩,⟨⟨(R u28 Z979 28),(R (R Z5612 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2159 u46 46),Z6436,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3059 121),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5089 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u23 23),(R (R Z5633 u32 32) u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2230,Z6529,Z2230,Z2230⟩,(R u62 Z3190 62)⟩,⟨⟨(R u7 Z306 7),Z5218,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z5778 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2487,Z6955,Z2487,Z2487⟩,Z3458⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5430 u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u1 Z1666 1),Z5857,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2675,(R Z7330 u116 116),Z2675,Z2675⟩,Z3760⟩,⟨⟨(R u65 Z851 65),(R Z5541 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z6176,Z1895,Z1895⟩,⟨(R u104 Z2920 104),Z7697,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4709⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5117 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1084,Z1084⟩,⟨(R u76 Z2272 76),Z6632,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3230⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),Z5796,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2560,Z7033,Z2560,Z2560⟩,Z3524⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5461,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1729,Z5890,Z1729,Z1729⟩,⟨Z2771,(R Z7442 u116 116),Z2771,Z2771⟩,Z3806⟩,⟨⟨(R u90 Z907 90),Z5573,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1975,Z6264,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7779,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4974⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5736,Z1128,Z1128⟩,⟨Z2313,Z6775,Z2313,Z2313⟩,Z3326⟩,⟨⟨(R u90 Z476 90),Z5274,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,(R Z5816 u127 127),Z1447,Z1447⟩,⟨(R (R Z2612 u116 116) u122 122),Z7190,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3610⟩,⟨⟨Z701,Z5488,Z701,Z701⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u126 Z2809 126),Z7518,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩,⟨⟨Z952,(R (R (R Z5600 u32 32) u96 96) u109 109),Z952,Z952⟩,⟨(R u57 Z2095 57),Z6360,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57),(R Z5004 u109 109)⟩⟩,⟨⟨⟨Z259,Z5178,Z259,Z259⟩,⟨(R (R Z1203 u23 23) u32 32),Z5754,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2413,(R Z6854 u116 116),Z2413,Z2413⟩,Z3384⟩,⟨⟨(R u76 Z523 76),Z5303,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1520 62),(R Z5835 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2652,Z7244,Z2652,Z2652⟩,Z3710⟩,⟨⟨(R Z780 u12 12),(R (R Z5511 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6068,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2851 u23 23),Z7604,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z3882⟩,⟨⟨(R u28 Z984 28),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2183 u122 122),Z6452,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u28 Z3080 28),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1051 87),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2238,Z6580,Z2238,Z2238⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5222 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1319 90),(R Z5782 u127 127),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3488⟩,⟨⟨Z599,(R (R (R Z5435 u32 32) u96 96) u109 109),Z599,Z599⟩,⟨(R u1 Z1678 1),(R Z5862 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2684,Z7367,Z2684,Z2684⟩,Z3776⟩,⟨⟨Z877,Z5549,Z877,Z877⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6192,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2935 57),Z7704,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5121 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z5709 u109 109),Z1101,Z1101⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6652,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z5243 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5802,Z1359,Z1359⟩,⟨Z2566,Z7098,Z2566,Z2566⟩,Z3546⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨(R u100 Z1739 100),Z5918,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u62 Z2780 62),(R Z7472 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3826⟩,⟨⟨Z913,Z5577,Z913,Z913⟩,⟨(R u7 Z1995 7),(R Z6288 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z7791,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5159,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5741,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u126 Z2386 126),Z6809,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3337⟩,⟨⟨(R u76 Z481 76),Z5283,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1459,(R Z5821 u109 109),Z1459,Z1459⟩,⟨Z2620,Z7195,Z2620,Z2620⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z5496,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z6020,Z1763,Z1763⟩,⟨(R u126 Z2816 126),(R Z7537 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩,⟨⟨(R Z967 u67 67),(R (R Z5604 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u121 Z2123 121),Z6392,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3031 57),Z5017⟩⟩,⟨⟨⟨Z270,(R Z5182 u127 127),Z270,Z270⟩,⟨(R u87 Z1209 87),(R Z5761 u109 109),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2427,Z6902,Z2427,Z2427⟩,Z3390⟩,⟨⟨(R u76 Z573 76),Z5307,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z5840,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨Z2659,Z7262,Z2659,Z2659⟩,Z3718⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5515 u32 32) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u100 Z1853 100),Z6100,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u87 Z2864 87),(R Z7632 u116 116),(R u87 Z2864 87),(R u87 Z2864 87)⟩,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨Z989,(R (R Z5620 u32 32) u96 96),Z989,Z989⟩,⟨(R Z2188 u122 122),Z6468,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z5055 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5101 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u69 69),(R (R Z5641 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2242,(R Z6595 u116 116),Z2242,Z2242⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z340 7),Z5230,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5786,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u121 Z2538 121),(R Z6990 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3500⟩,⟨⟨Z621,(R (R Z5439 u32 32) u96 96),Z621,Z621⟩,⟨(R u65 Z1695 65),Z5866,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7393 u116 116),Z2735,Z2735⟩,Z3784⟩,⟨⟨(R u90 Z895 90),(R Z5561 u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1948 u40 40) u46 46),Z6224,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u57 Z2941 57),(R Z7730 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5125 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z5722,Z1113,Z1113⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6672,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z431 65),Z5258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u92 92),Z5807,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2582,Z7141,Z2582,Z2582⟩,Z3586⟩,⟨⟨(R Z676 u46 46),Z5475,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1744,Z5950,Z1744,Z1744⟩,⟨(R u62 Z2787 62),Z7490,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3830⟩,⟨⟨(R Z938 u23 23),Z5581,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6308,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z2963 121),Z7795,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5166 u109 109),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5745,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u126 Z2393 126),Z6825,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3353⟩,⟨⟨(R u90 Z486 90),(R (R Z5291 u109 109) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1470,(R (R Z5827 u109 109) u127 127),Z1470,Z1470⟩,⟨Z2626,Z7204,Z2626,Z2626⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z5501,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),Z6036,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2827,Z7579,Z2827,Z2827⟩,Z3874⟩,⟨⟨(R u28 Z975 28),(R (R Z5608 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2140,Z6416,Z2140,Z2140⟩,(R u121 Z3046 121),Z5027⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5188,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z5766 u109 109),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6916,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3424⟩,⟨⟨(R u76 Z579 76),(R Z5312 u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1566,(R Z5846 u127 127),Z1566,Z1566⟩,⟨(R Z2663 u116 116),Z7274,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3733⟩,⟨⟨(R u1 Z823 1),(R (R Z5519 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6120,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2882,Z7652,Z2882,Z2882⟩,Z4313⟩,⟨⟨(R Z1017 u92 92),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2198,Z6492,Z2198,Z2198⟩,Z3124,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5071,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5630 u32 32) u96 96) u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2213,Z6524,Z2213,Z2213⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z5209 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5775,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6937,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3445⟩,⟨⟨(R u76 Z590 76),Z5427,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5854,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2670,Z7298,Z2670,Z2670⟩,Z3754⟩,⟨⟨(R u65 Z843 65),Z5537,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6160,Z1888,Z1888⟩,⟨Z2908,Z7684,Z2908,Z2908⟩,Z4603⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5113,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1080,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1080,Z1080⟩,⟨(R (R Z2267 u12 12) u36 36),Z6616,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5236 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1342 28),(R Z5793 u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u121 Z2548 121),Z7006,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3519⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5457,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5871 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2767,(R Z7421 u116 116),Z2767,Z2767⟩,Z3801⟩,⟨⟨(R u90 Z904 90),Z5568,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 Z1953 104),Z6248,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2947 57),Z7775,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4968⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5148,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,(R Z5730 u109 109),Z1125,Z1125⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6708,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3320⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5266,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),Z5812,(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7179,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3596⟩,⟨⟨Z692,(R Z5484 u109 109),Z692,Z692⟩,⟨(R u100 Z1752 100),Z5980,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2803 126),(R Z7510 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3840⟩,⟨⟨Z947,(R Z5586 u127 127),Z947,Z947⟩,⟨(R u57 Z2086 57),Z6348,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7851 u116 116),Z3018,Z3018⟩,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5172,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1194,(R Z5751 u127 127),Z1194,Z1194⟩,⟨Z2404,Z6848,Z2404,Z2404⟩,Z3375⟩,⟨⟨(R Z518 u12 12),Z5300,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1500,(R Z5832 u109 109),Z1500,Z1500⟩,⟨Z2635,Z7227,Z2635,Z2635⟩,Z3677⟩,⟨⟨Z758,(R Z5507 u127 127),Z758,Z758⟩,⟨(R u100 Z1799 100),Z6056,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2839,Z7601,Z2839,Z2839⟩,Z3879⟩,⟨⟨Z980,(R (R Z5613 u32 32) u96 96),Z980,Z980⟩,⟨(R Z2161 u46 46),Z6440,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3060 121),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5092,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1046 u23 23),(R (R Z5634 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2233,Z6532,Z2233,Z2233⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z308 7),Z5219,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1277 121),Z5779,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2489 104),(R Z6957 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3469⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5432 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u1 Z1672 1),Z5858,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,(R Z7351 u116 116),Z2677,Z2677⟩,Z3762⟩,⟨⟨(R u65 Z853 65),Z5544,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6180,Z1897,Z1897⟩,⟨(R u104 Z2924 104),Z7698,(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5118 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,(R (R Z5650 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u100 Z2273 100),Z6640,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3231⟩,⟨⟨(R u65 Z418 65),(R (R Z5240 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1350 28),Z5797,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2561,(R Z7036 u116 116),Z2561,Z2561⟩,Z3531⟩,⟨⟨Z652,Z5462,Z652,Z652⟩,⟨(R Z1734 u36 36),Z5894,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2772,Z7443,Z2772,Z2772⟩,Z3821⟩,⟨⟨(R u90 Z908 90),Z5574,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1990 7),Z6268,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7780 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5738,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2316 u46 46),Z6789,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3328⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5275,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1449,(R Z5817 u109 109),Z1449,Z1449⟩,⟨Z2613,Z7191,Z2613,Z2613⟩,Z3620⟩,⟨⟨Z702,Z5491,Z702,Z702⟩,⟨Z1756,Z6004,Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z7520 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3860⟩,⟨⟨(R u87 Z956 87),(R (R Z5601 u32 32) u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u121 Z2112 121),Z6368,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3022 57),Z5006⟩⟩,⟨⟨⟨Z267,Z5179,Z267,Z267⟩,⟨(R (R Z1204 u23 23) u32 32),Z5755,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2415,Z6855,Z2415,Z2415⟩,Z3385⟩,⟨⟨(R u76 Z529 76),Z5304,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 (R u90 Z1533 90) 126),(R (R Z5836 u109 109) u127 127),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨Z2655,(R Z7246 u116 116),Z2655,Z2655⟩,Z3712⟩,⟨⟨(R Z782 u32 32),(R (R Z5512 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1848 100),Z6076,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2852,(R Z7628 u116 116),Z2852,Z2852⟩,Z3883⟩,⟨⟨(R u28 Z985 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2185 u122 122),Z6457,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u28 Z3091 28),(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5097,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1053 87),(R (R Z5638 u32 32) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2239,Z6588,Z2239,Z2239⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z336 7),Z5226,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),Z5783,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3489⟩,⟨⟨Z609,(R (R Z5436 u32 32) u96 96),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u36 36),(R Z7368 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3778⟩,⟨⟨(R Z885 u26 26),Z5557,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6200,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u57 Z2938 57),Z7714,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5122 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,Z5713,Z1102,Z1102⟩,⟨(R u100 Z2279 100),Z6660,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5244 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5804,Z1384,Z1384⟩,⟨Z2572,(R Z7105 u116 116),Z2572,Z2572⟩,Z3581⟩,⟨⟨Z658,Z5468,Z658,Z658⟩,⟨(R u100 Z1740 100),Z5926,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 Z2781 62),(R Z7484 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3827⟩,⟨⟨Z917,Z5578,Z917,Z917⟩,⟨(R u7 Z1996 7),Z6292,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7792 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5160,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5742 u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u126 Z2388 126),Z6814,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3341⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5284 u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1461,(R Z5824 u109 109),Z1461,Z1461⟩,⟨Z2621,(R Z7200 u116 116),Z2621,Z2621⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5497,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z6024 u116 116),Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z7538,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩,⟨⟨Z970,(R (R Z5605 u32 32) u96 96),Z970,Z970⟩,⟨(R u121 Z2125 121),Z6400,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3032 57),Z5019⟩⟩,⟨⟨⟨Z271,Z5184,Z271,Z271⟩,⟨(R u87 Z1212 87),(R Z5762 u109 109),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6903,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3413⟩,⟨⟨(R u76 Z574 76),Z5308,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z5841,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨(R Z2660 u116 116),(R Z7263 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3719⟩,⟨⟨Z811,(R (R Z5516 u32 32) u96 96),Z811,Z811⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6104,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7634,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u28 Z990 28),(R (R Z5621 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,(R (R Z3120 u92 92) u122 122),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5102 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1076,Z1076⟩,⟨Z2243,(R Z6596 u116 116),Z2243,Z2243⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z342 7),Z5231,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5787 u127 127),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u121 Z2541 121),Z6991,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3501⟩,⟨⟨Z623,(R (R Z5440 u32 32) u96 96),Z623,Z623⟩,⟨(R u65 Z1698 65),(R Z5867 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,(R Z7397 u116 116),Z2740,Z2740⟩,Z3786⟩,⟨⟨Z897,(R Z5562 u109 109),Z897,Z897⟩,⟨(R Z1949 u46 46),Z6232,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2942 57),Z7731,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5723,Z1114,Z1114⟩,⟨(R u76 Z2284 76),Z6692,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z436,Z5261,Z436,Z436⟩,⟨(R Z1391 u92 92),Z5808,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2584,Z7142,Z2584,Z2584⟩,Z3589⟩,⟨⟨Z679,Z5476,Z679,Z679⟩,⟨Z1746,Z5956,Z1746,Z1746⟩,⟨(R u62 Z2789 62),Z7497,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩,⟨⟨(R Z940 u23 23),Z5582,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u104 Z2070 104),Z6316,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7796 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5167 u109 109),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5746 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u126 Z2394 126),Z6830,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3355⟩,⟨⟨Z493,Z5294,Z493,Z493⟩,⟨Z1472,(R Z5828 u109 109),Z1472,Z1472⟩,⟨Z2629,Z7216,Z2629,Z2629⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5502 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),Z6040,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2828,Z7584,Z2828,Z2828⟩,Z3875⟩,⟨⟨Z976,(R (R (R Z5609 u32 32) u96 96) u109 109),Z976,Z976⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,(R u121 Z3047 121),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5189 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1235,Z5768,Z1235,Z1235⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6920,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3425⟩,⟨⟨(R u76 Z581 76),(R (R Z5418 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1569,Z5848,Z1569,Z1569⟩,⟨(R Z2664 u116 116),(R Z7276 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3735⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6124,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2885,Z7653,Z2885,Z2885⟩,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2206,Z6500,Z2206,Z2206⟩,(R u62 (R u57 Z3125 57) 62),Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5072 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1023,Z1023⟩,⟨Z2220,(R Z6527 u116 116),Z2220,Z2220⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z303 7),Z5211,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5776,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6944 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3446⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5428,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨Z2671,(R Z7305 u116 116),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u65 Z845 65),Z5539,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6168,Z1893,Z1893⟩,⟨(R u104 Z2912 104),Z7686,(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5114 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R (R Z5647 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,Z3228⟩,⟨⟨(R u1 Z404 1),(R (R Z5237 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1346 28),(R Z5794 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2550 121),Z7008,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3521⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5458,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1706,(R Z5872 u127 127),Z1706,Z1706⟩,⟨Z2769,Z7435,Z2769,Z2769⟩,Z3803⟩,⟨⟨(R u90 Z905 90),Z5570,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z1954 104),Z6252,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2948 57),Z7776,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z5734,Z1126,Z1126⟩,⟨Z2308,(R Z6712 u116 116),Z2308,Z2308⟩,Z3322⟩,⟨⟨(R u76 Z470 76),Z5271,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R Z5813 u127 127),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7186 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3608⟩,⟨⟨Z699,(R Z5486 u109 109),Z699,Z699⟩,⟨(R u100 Z1753 100),Z5984,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2806 126),Z7513,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3854⟩,⟨⟨(R u87 Z948 87),(R (R Z5598 u32 32) u96 96),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3019 57),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5173,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1195,(R Z5752 u127 127),Z1195,Z1195⟩,⟨Z2407,Z6852,Z2407,Z2407⟩,Z3376⟩,⟨⟨Z519,Z5301,Z519,Z519⟩,⟨(R u62 Z1509 62),(R Z5833 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2637,(R Z7236 u116 116),Z2637,Z2637⟩,Z3707⟩,⟨⟨Z773,(R Z5508 u127 127),Z773,Z773⟩,⟨Z1805,Z6060,Z1805,Z1805⟩,⟨(R Z2848 u23 23),Z7602,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3880⟩,⟨⟨(R u28 Z981 28),(R (R Z5614 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2162 u46 46),(R Z6444 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3069 u127 127),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5093,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1047 u23 23),(R (R Z5635 u32 32) u96 96),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2236,Z6572,Z2236,Z2236⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z315 7),Z5220,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5780,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2503,Z6967,Z2503,Z2503⟩,Z3471⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5433 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u1 Z1675 1),Z5860,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2679,Z7352,Z2679,Z2679⟩,Z3763⟩,⟨⟨Z859,Z5545,Z859,Z859⟩,⟨Z1903,Z6184,Z1903,Z1903⟩,⟨(R Z2926 u116 116),Z7701,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4919⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1088,Z1088⟩,⟨(R u76 Z2275 76),Z6644,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5241 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5799,Z1352,Z1352⟩,⟨Z2563,Z7059,Z2563,Z2563⟩,Z3534⟩,⟨⟨Z653,(R Z5465 u109 109),Z653,Z653⟩,⟨(R Z1735 u36 36),Z5898,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 Z2774 62),Z7457,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3823⟩,⟨⟨Z909,Z5575,Z909,Z909⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7781,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4976⟩⟩,⟨⟨⟨Z141,Z5155,Z141,Z141⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5739,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2318 u46 46),Z6793,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3333⟩,⟨⟨(R u76 Z479 76),(R Z5276 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1450,(R Z5818 u109 109),Z1450,Z1450⟩,⟨Z2617,Z7193,Z2617,Z2617⟩,Z3632⟩,⟨⟨Z703,Z5494,Z703,Z703⟩,⟨Z1757,Z6008,Z1757,Z1757⟩,⟨(R u126 Z2813 126),Z7531,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩,⟨⟨Z958,(R (R Z5602 u32 32) u96 96),Z958,Z958⟩,⟨(R u121 Z2117 121),Z6376,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3029 57),Z5009⟩⟩,⟨⟨⟨Z268,Z5180,Z268,Z268⟩,⟨(R Z1205 u23 23),Z5758,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2417,(R Z6879 u116 116),Z2417,Z2417⟩,Z3386⟩,⟨⟨Z535,Z5305,Z535,Z535⟩,⟨(R u126 Z1535 126),(R (R Z5837 u109 109) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2656,Z7247,Z2656,Z2656⟩,Z3713⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5513 u32 32) u96 96) u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6080,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u87 Z2855 87),Z7629,(R u87 Z2855 87),(R u87 Z2855 87)⟩,Z3884⟩,⟨⟨(R u28 Z987 28),(R (R Z5618 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2186 u122 122),Z6460,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3092 u64 64),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1058,(R (R Z5639 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2240,Z6589,Z2240,Z2240⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z337 7),(R Z5227 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1331 90),Z5784,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u57 Z2518 57),Z6983,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3495⟩,⟨⟨Z615,(R (R Z5437 u32 32) u96 96),Z615,Z615⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z7369,Z2722,Z2722⟩,Z3780⟩,⟨⟨(R u90 Z892 90),(R Z5558 u127 127),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z6208,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2939 57),(R Z7728 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4933⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5123 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5714,Z1103,Z1103⟩,⟨(R u76 Z2281 76),Z6664,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5245 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),Z5805,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2576,Z7119,Z2576,Z2576⟩,Z3583⟩,⟨⟨Z663,Z5470,Z663,Z663⟩,⟨(R u100 Z1741 100),Z5930,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2783 62),Z7485,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3828⟩,⟨⟨Z921,Z5579,Z921,Z921⟩,⟨(R u7 Z1997 7),Z6300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7793,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5163,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5743,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u126 Z2390 126),Z6815,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3351⟩,⟨⟨(R u90 Z483 90),(R Z5287 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1464,(R Z5825 u109 109),Z1464,Z1464⟩,⟨Z2622,Z7201,Z2622,Z2622⟩,Z3645⟩,⟨⟨(R u7 Z713 7),Z5499,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,Z6028,Z1779,Z1779⟩,⟨Z2825,(R Z7562 u116 116),Z2825,Z2825⟩,Z3868⟩,⟨⟨(R u28 Z972 28),(R (R Z5606 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2131 u109 109),Z6404,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3033 57),Z5023⟩⟩,⟨⟨⟨Z290,Z5185,Z290,Z290⟩,⟨(R u87 Z1215 87),(R Z5763 u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6905,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3415⟩,⟨⟨(R u76 Z576 76),Z5310,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1546 126),(R Z5842 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2661 u116 116),Z7268,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3722⟩,⟨⟨(R u1 Z814 1),(R (R Z5517 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6108,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2878,Z7639,Z2878,Z2878⟩,Z4197⟩,⟨⟨Z997,(R (R Z5622 u32 32) u96 96),Z997,Z997⟩,⟨Z2194,Z6480,Z2194,Z2194⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),Z5058⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5107 u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,(R (R Z5643 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2245,Z6597,Z2245,Z2245⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,Z5232,Z387,Z387⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5788 u127 127),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u121 Z2542 121),Z7001,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3503⟩,⟨⟨Z625,(R (R Z5441 u32 32) u96 96),Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5868 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2741,Z7412,Z2741,Z2741⟩,Z3787⟩,⟨⟨(R u90 Z899 90),(R Z5564 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6236,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u57 Z2943 57),(R Z7732 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5142,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R Z5724 u127 127),Z1119,Z1119⟩,⟨(R u100 Z2285 100),Z6700,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3317⟩,⟨⟨Z440,Z5262,Z440,Z440⟩,⟨(R Z1392 u92 92),Z5809,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2585,Z7144,Z2585,Z2585⟩,Z3591⟩,⟨⟨Z680,Z5478,Z680,Z680⟩,⟨(R u100 Z1749 100),Z5964,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 Z2790 62),(R Z7499 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩,⟨⟨(R Z942 u23 23),(R Z5583 u127 127),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6324,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7817 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5168 u109 109),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5747,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2396 u109 109),Z6835,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3357⟩,⟨⟨(R Z514 u12 12),Z5296,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1495,(R Z5829 u109 109),Z1495,Z1495⟩,⟨Z2631,Z7223,Z2631,Z2631⟩,Z3663⟩,⟨⟨(R u7 Z722 7),Z5503,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z6044,Z1791,Z1791⟩,⟨Z2830,Z7585,Z2830,Z2830⟩,Z3876⟩,⟨⟨Z977,(R (R Z5610 u32 32) u96 96),Z977,Z977⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,(R u121 Z3048 121),Z5040⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5190,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5769,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z6921,Z2454,Z2454⟩,Z3427⟩,⟨⟨(R u76 Z583 76),(R Z5423 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5849 u127 127),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2665,(R Z7288 u116 116),Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u1 Z828 1),(R Z5534 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z6128,Z1871,Z1871⟩,⟨(R (R Z2899 u40 40) u64 64),Z7656,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R Z1019 u116 116),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,(R u62 (R u57 Z3129 57) 62),Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5088,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z5632 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2222,(R Z6528 u116 116),Z2222,Z2222⟩,(R u62 Z3183 62)⟩,⟨⟨(R u7 Z304 7),Z5216,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z5777,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2485 104),Z6950,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3456⟩,⟨⟨(R u76 Z594 76),Z5429,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1663 1),(R Z5856 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2673,Z7328,Z2673,Z2673⟩,Z3759⟩,⟨⟨(R u65 Z847 65),Z5540,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨Z2913,(R Z7687 u116 116),Z2913,Z2913⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5116 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5648 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u100 Z2270 100),Z6628,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3229⟩,⟨⟨(R u1 Z405 1),(R (R Z5238 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1347 28),(R (R Z5795 u109 109) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2551 121),(R Z7032 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3522⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5459,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1712,Z5878,Z1712,Z1712⟩,⟨Z2770,Z7440,Z2770,Z2770⟩,Z3805⟩,⟨⟨Z906,(R Z5571 u127 127),Z906,Z906⟩,⟨(R u104 Z1963 104),Z6260,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2954 121),Z7778,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4973⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,Z5735,Z1127,Z1127⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,Z3323⟩,⟨⟨(R u90 Z472 90),Z5273,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),(R Z5815 u127 127),(R u28 (R (R Z1418 u12 12) u26 26) 28),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,⟨(R Z2611 u122 122),Z7187,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3609⟩,⟨⟨Z700,(R (R Z5487 u109 109) u127 127),Z700,Z700⟩,⟨(R u100 Z1754 100),Z5988,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2807 126),Z7514,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3858⟩,⟨⟨(R u87 Z950 87),(R (R Z5599 u32 32) u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u57 Z2093 57),Z6356,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3020 57),(R (R (R Z4990 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5177 u127 127),Z247,Z247⟩,⟨Z1198,(R Z5753 u109 109),Z1198,Z1198⟩,⟨Z2409,Z6853,Z2409,Z2409⟩,Z3382⟩,⟨⟨(R u76 Z522 76),(R Z5302 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1510 62),(R (R Z5834 u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2651,Z7241,Z2651,Z2651⟩,Z3708⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5510 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6067,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2850 u23 23),(R Z7603 u116 116),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3881⟩,⟨⟨Z982,(R (R Z5615 u32 32) u96 96),Z982,Z982⟩,⟨Z2171,Z6448,Z2171,Z2171⟩,Z3071,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5095,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u23 23),(R (R Z5636 u32 32) u96 96),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2237,Z6576,Z2237,Z2237⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5221 u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1280 121),Z5781,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2507,Z6973,Z2507,Z2507⟩,Z3472⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5434 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u1 Z1677 1),(R Z5861 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2681,Z7366,Z2681,Z2681⟩,Z3775⟩,⟨⟨Z864,Z5548,Z864,Z864⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6188,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z2933 57),(R Z7703 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5120 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1098,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1098,Z1098⟩,⟨(R u100 Z2276 100),(R Z6648 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5242 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5800,Z1358,Z1358⟩,⟨Z2564,Z7073,Z2564,Z2564⟩,Z3545⟩,⟨⟨Z654,Z5466,Z654,Z654⟩,⟨(R Z1736 u36 36),Z5906,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u62 Z2777 62),Z7458,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩,⟨⟨(R u90 Z910 90),(R Z5576 u127 127),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1993 7),Z6284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),Z7783,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4977⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5158,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5740,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2320 u46 46),Z6807,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3335⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5281,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1455,(R Z5820 u109 109),Z1455,Z1455⟩,⟨Z2619,Z7194,Z2619,Z2619⟩,Z3633⟩,⟨⟨Z704,Z5495,Z704,Z704⟩,⟨Z1758,Z6016,Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z7535,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩,⟨⟨(R u87 Z961 87),(R (R Z5603 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2119 121),Z6380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3030 57),Z5015⟩⟩,⟨⟨⟨Z269,Z5181,Z269,Z269⟩,⟨(R (R Z1207 u23 23) u32 32),Z5759,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2425,Z6892,Z2425,Z2425⟩,Z3388⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5306 u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u126 Z1536 126),Z5838,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2657,Z7261,Z2657,Z2657⟩,Z3716⟩,⟨⟨(R u76 Z797 76),(R (R Z5514 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6092,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u87 Z2858 87),(R Z7630 u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3885⟩,⟨⟨(R u28 Z988 28),(R (R Z5619 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2187 u122 122),Z6464,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3118 u116 116) u122 122),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R (R Z5640 u32 32) u96 96),Z1067,Z1067⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z339 7),Z5229,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5785 u127 127),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3498⟩,⟨⟨Z620,(R (R Z5438 u32 32) u96 96),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5865 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,(R Z7381 u116 116),Z2731,Z2731⟩,Z3782⟩,⟨⟨Z894,(R Z5560 u109 109),Z894,Z894⟩,⟨Z1924,Z6212,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7729,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4934⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5124 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5715,Z1108,Z1108⟩,⟨(R u100 Z2282 100),(R Z6668 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),(R Z5806 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2581,(R Z7126 u116 116),Z2581,Z2581⟩,Z3585⟩,⟨⟨(R Z675 u46 46),(R Z5472 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1743,Z5942,Z1743,Z1743⟩,⟨(R u62 Z2786 62),(R Z7488 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3829⟩,⟨⟨Z926,(R Z5580 u127 127),Z926,Z926⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6304,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u121 Z2962 121),(R Z7794 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5164 u127 127),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5744,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u126 Z2391 126),(R Z6816 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3352⟩,⟨⟨(R u90 Z485 90),(R Z5290 u109 109),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1469,(R Z5826 u109 109),Z1469,Z1469⟩,⟨Z2623,Z7203,Z2623,Z2623⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5500,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),Z6032,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2826,Z7574,Z2826,Z2826⟩,Z3873⟩,⟨⟨Z973,(R (R (R Z5607 u32 32) u96 96) u127 127),Z973,Z973⟩,⟨Z2138,Z6408,Z2138,Z2138⟩,(R u57 Z3034 57),Z5025⟩⟩,⟨⟨⟨Z293,Z5187,Z293,Z293⟩,⟨Z1221,(R Z5764 u109 109),Z1221,Z1221⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6906,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R Z5311 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨(R Z2662 u116 116),(R Z7270 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3729⟩,⟨⟨(R u1 Z817 1),(R (R Z5518 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1859 100),Z6112,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2879,(R Z7641 u116 116),Z2879,Z2879⟩,Z4245⟩,⟨⟨Z999,(R (R Z5623 u32 32) u96 96),Z999,Z999⟩,⟨Z2196,Z6484,Z2196,Z2196⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5110,Z35,Z35⟩,⟨Z1078,(R (R Z5644 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2248,Z6600,Z2248,Z2248⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z389 1),Z5233,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z5790 u109 109),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u121 Z2544 121),Z7002,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3505⟩,⟨⟨Z631,(R (R (R Z5442 u32 32) u96 96) u127 127),Z631,Z631⟩,⟨(R u65 Z1701 65),Z5869,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2744,Z7414,Z2744,Z2744⟩,Z3789⟩,⟨⟨(R u90 Z901 90),(R (R Z5565 u109 109) u127 127),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u104 Z1951 104),Z6240,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5145,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z5726 u109 109),Z1123,Z1123⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6704 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3318⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5264,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1393,(R Z5810 u127 127),Z1393,Z1393⟩,⟨Z2586,(R Z7172 u116 116),Z2586,Z2586⟩,Z3594⟩,⟨⟨Z683,Z5479,Z683,Z683⟩,⟨(R u100 Z1750 100),Z5968,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 Z2792 62),Z7503,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3837⟩,⟨⟨(R Z943 u23 23),Z5584,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6328,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7828 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5170 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 Z1177 87),Z5748,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2401,Z6836,Z2401,Z2401⟩,Z3372⟩,⟨⟨(R Z515 u12 12),(R Z5297 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1496,(R Z5830 u109 109),Z1496,Z1496⟩,⟨Z2632,Z7224,Z2632,Z2632⟩,Z3666⟩,⟨⟨(R u7 Z723 7),Z5504,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),Z6048,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2836,(R Z7586 u116 116),Z2836,Z2836⟩,Z3877⟩,⟨⟨(R u28 Z978 28),(R (R Z5611 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2157 u46 46),Z6428,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3058 121),Z5043⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5191 u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5771,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2461,Z6923,Z2461,Z2461⟩,Z3428⟩,⟨⟨(R u76 Z585 76),Z5425,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1577 u23 23) u32 32),(R Z5851 u127 127),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2667,Z7289,Z2667,Z2667⟩,Z3738⟩,⟨⟨(R u1 Z830 1),Z5535,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z6136,Z1879,Z1879⟩,⟨(R Z2900 u64 64),Z7657,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z5628 u32 32) u96 96) u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2210,Z6512,Z2210,Z2210⟩,(R u62 (R u57 Z3130 57) 62),Z5069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28723 ok28723)
