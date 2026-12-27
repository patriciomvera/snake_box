import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s20215 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116992775226589238) (lf 286725) (lf 286725)) (lf 8486322024707362447494) (lf 66526963769431) (lf 3375445)) (node (node (lf 918828892453707908) (lf 8634040096878999814198) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961229026295952) (lf 1843297) (lf 12080873607)) (node (node (lf 118207768879251) (lf 720657313366704136) (lf 118207768879251) (lf 118207768879251)) (lf 13893165251) (lf 13282160193960349040680) (lf 9150539907251877609496)) (node (node (lf 14966579355) (lf 8191327230915257237530) (lf 14966579355) (lf 14966579355)) (lf 5302214727) (lf 974931) (lf 7822239234749645635624))) (node (node (node (lf 4630814725) (lf 1117004869854494796) (lf 4630814725) (lf 4630814725)) (lf 92919873962120) (lf 15101272277) (lf 3408225)) (node (node (lf 1140957193) (lf 8855464088253328293964) (lf 1140957193) (lf 1140957193)) (lf 1396180759362191382) (lf 123709622460577) (lf 1117009264881107028)) (node (node (lf 5972893705) (lf 7453367386077380771848) (lf 5972893705) (lf 5972893705)) (lf 14564237449) (lf 15906726117) (lf 12081004700)) (node (node (lf 1008894837687255184) (lf 96768164167718) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 132505178595533) (lf 17181909208) (lf 8855464068462118993960))) (node (node (node (lf 1122439) (lf 1008926175378800730) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 122060556427418) (lf 3506539)) (node (node (lf 5570224147) (lf 8486484176279750525014) (lf 5570224147) (lf 5570224147)) (lf 105015844126878) (lf 1603338648727339044) (lf 9150341748868272947224)) (node (node (lf 120407194837147) (lf 720658413683654676) (lf 120407194837147) (lf 120407194837147)) (lf 129207314784459) (lf 132507192090855) (lf 102266796474422)) (node (node (lf 125905424130211) (lf 108864403275846) (lf 125905424130211) (lf 125905424130211)) (lf 48933972369477) (lf 3318163) (lf 131953476337776))) (node (node (node (lf 221195) (lf 1117019163505655910) (lf 221195) (lf 221195)) (lf 12819226795) (lf 6510338139) (lf 3473785)) (node (node (lf 99516071190661) (lf 9150639022727563657306) (lf 99516071190661) (lf 99516071190661)) (lf 125908377182403) (lf 131407143297191) (lf 1080962876816883736)) (node (node (lf 121506572181645) (lf 972865490509299734) (lf 121506572181645) (lf 121506572181645)) (lf 114912724082885) (lf 202317723713616) (lf 1008900885806055464)) (node (node (lf 8412526037914533249156) (lf 111063425941578) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 48934106488855) (lf 3195163) (lf 1008922876307046484)))) (node (node (node (node (lf 1597573) (lf 125356809289828) (lf 1597573) (lf 1597573)) (lf 57727112241189) (lf 53332287332377) (lf 3490133)) (node (node (lf 81605370723245044590002182) (lf 9150611981338590085174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1482915) (lf 1585320401457315920) (lf 100067638829110)) (node (node (lf 118209782145171) (lf 855766401699463176) (lf 118209782145171) (lf 118209782145171)) (lf 15503843527) (lf 1630363545429098570) (lf 9150548914451132366872)) (node (node (lf 8191210140627843104918) (lf 12751994984) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14966989007) (lf 8121147495) (lf 8412535045109425029160))) (node (node (node (lf 13221568645) (lf 1026937275353432148) (lf 13221568645) (lf 13221568645)) (lf 96218878664867) (lf 136903762026649) (lf 3375461)) (node (node (lf 10805715085) (lf 9150666036628746534988) (lf 10805715085) (lf 10805715085)) (lf 450585) (lf 8302034753247350751392) (lf 1117010364392734806)) (node (node (lf 119307817394327) (lf 8191327221019652587528) (lf 119307817394327) (lf 119307817394327)) (lf 114362498449544) (lf 16175177933) (lf 100067639001142)) (node (node (lf 11476967587) (lf 999903582021730342) (lf 11476967587) (lf 11476967587)) (lf 16174948557) (lf 2105581) (lf 9150638995239772962856))) (node (node (node (lf 79790579942186610048679940) (lf 1080983769416859738) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390243469) (lf 15101305051) (lf 3441009)) (node (node (lf 10403111059) (lf 8486511197877514797142) (lf 10403111059) (lf 10403111059)) (lf 5033746499) (lf 15839568068) (lf 963864888458526744)) (node (node (lf 120407194820755) (lf 104464343269396) (lf 120407194820755) (lf 120407194820755)) (lf 981897982156300482) (lf 132507192058031) (lf 116560716070996)) (node (node (lf 95119098552453) (lf 891820491110137924) (lf 95119098552453) (lf 95119098552453)) (lf 1531270608053633044) (lf 3178761) (lf 1026920782142144566))) (node (node (node (lf 9887797105876965343236) (lf 963872587053187126) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 16040583343) (lf 123710025195735) (lf 3416479)) (node (node (lf 117108525670533) (lf 9150639026026098540640) (lf 117108525670533) (lf 117108525670533)) (lf 15369674949) (lf 130857387475110) (lf 7896026202248525037592)) (node (node (lf 990878240020267148) (lf 882809990636142614) (lf 990878240020267148) (lf 990878240020267148)) (lf 121509793849541) (lf 141303419363537) (lf 918833291304992808)) (node (node (lf 88859811084653856798556166) (lf 1071971073275052112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122610110881943) (lf 3162407) (lf 1117018063457157220)))) (node (node (node (node (lf 1335443) (lf 136351925567608) (lf 1335443) (lf 1335443)) (lf 7046766601) (lf 14564384981) (lf 3359067)) (node (node (lf 1695889) (lf 1117010367815286870) (lf 1695889) (lf 1695889)) (lf 1499283) (lf 141302345490649) (lf 963870384875814966)) (node (node (lf 7896026205551489900678) (lf 972865489569775624) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8486466157489704943750) (lf 131407546245323) (lf 9150611964845915668504)) (node (node (lf 88521223381137) (lf 130852622024808) (lf 88521223381137) (lf 88521223381137)) (lf 16040714443) (lf 974935) (lf 9150404808059149271080))) (node (node (node (lf 11074183301) (lf 1117009267901005908) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 16711884953) (lf 3506533)) (node (node (lf 11879456905) (lf 8486466160781729382484) (lf 11879456905) (lf 11879456905)) (lf 991273) (lf 9445746396616225063072) (lf 819740904289386520)) (node (node (lf 7969714099905612644488) (lf 7674521151578461880332) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1663051) (lf 15906480301) (lf 117659825045590)) (node (node (lf 1400995) (lf 8191246172719034187814) (lf 1400995) (lf 1400995)) (lf 132505178579089) (lf 210014640652382) (lf 112162267037772))) (node (node (node (lf 92919001325701) (lf 1080987067951743072) (lf 92919001325701) (lf 92919001325701)) (lf 1062944631225090188) (lf 15101305045) (lf 3391859)) (node (node (lf 86321931657363) (lf 8634112172065223917654) (lf 86321931657363) (lf 86321931657363)) (lf 111063963566275) (lf 129757741613220) (lf 102266662223896)) (node (node (lf 981871590655615122) (lf 891817189756682260) (lf 981871590655615122) (lf 981871590655615122)) (lf 1053962173398212802) (lf 1080995317913796782) (lf 131953878859888)) (node (node (lf 125905424130181) (lf 1071964476205285444) (lf 125905424130181) (lf 125905424130181)) (lf 120960776315076) (lf 3178765) (lf 125356809224292))) (node (node (node (lf 95118293049477) (lf 9150503894947532996662) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 123710025162911) (lf 3441023)) (node (node (lf 7822122132367603810436) (lf 9150639028225121796196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 117111747289221) (lf 57731273498665) (lf 8486322012608304431128)) (node (node (lf 6375596059) (lf 999903580947988502) (lf 6375596059) (lf 6375596059)) (lf 114912724033677) (lf 141303419117745) (lf 1008905283852566568)) (node (node (lf 100617059377319) (lf 122058542219358) (lf 100617059377319) (lf 100617059377319)) (lf 122060287959190) (lf 3350935) (lf 954863188640956470)))) (node (node (node (node (lf 872488965) (lf 1008918478797406284) (lf 872488965) (lf 872488965)) (lf 97318121808009) (lf 123709622509721) (lf 3490139)) (node (node (lf 1433759) (lf 9150539935839179931724) (lf 1433759) (lf 1433759)) (lf 12148048020) (lf 123709890961617) (lf 136351925198968)) (node (node (lf 1677910025) (lf 882809989696618504) (lf 1677910025) (lf 1677910025)) (lf 14027382921) (lf 1071986469458493610) (lf 98967322066984)) (node (node (lf 725166411895472272) (lf 936853187104210980) (lf 725166411895472272) (lf 725166411895472272)) (lf 1712209) (lf 7986667575) (lf 8265105207707556298792))) (node (node (node (lf 73735) (lf 1035945574119817302) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 1558295504352788506) (lf 3359083)) (node (node (lf 14027202705) (lf 9150593983432754987092) (lf 14027202705) (lf 14027202705)) (lf 12550758555) (lf 1876069) (lf 810740302104297496)) (node (node (lf 972865490711117960) (lf 104463000731660) (lf 972865490711117960) (lf 972865490711117960)) (lf 120410416455883) (lf 7584211051) (lf 126455918067814)) (node (node (lf 10773348921001831055364) (lf 972881984525893674) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8855446076609906966672) (lf 17249018097) (lf 123157383315552))) (node (node (node (lf 11342585993) (lf 1080989266974998628) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 14832803997) (lf 3375481)) (node (node (lf 117110136283283) (lf 8855446081551400173658) (lf 117110136283283) (lf 117110136283283)) (lf 13758931139) (lf 57731273252903) (lf 1008905282778824728)) (node (node (lf 88521223397525) (lf 882786897804951572) (lf 88521223397525) (lf 88521223397525)) (lf 42336231399437) (lf 1974385) (lf 1117021360918298730)) (node (node (lf 125906229436549) (lf 108864402686022) (lf 125906229436549) (lf 125906229436549)) (lf 990910679573102740) (lf 3162391) (lf 136351925502072))) (node (node (node (lf 774704907479523460) (lf 9150539923744552026166) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030800529) (lf 1008928926708973726) (lf 819738704125280280)) (node (node (lf 7822230220957885309060) (lf 9150666053121420951658) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1630279) (lf 66528037642341) (lf 9150503878454858579992)) (node (node (lf 12819112095) (lf 7674728322658879438870) (lf 12819112095) (lf 12819112095)) (lf 8707854109071898132620) (lf 9445818464107209818288) (lf 1080962877890625576)) (node (node (lf 127005875364007) (lf 999907975907491910) (lf 127005875364007) (lf 127005875364007)) (lf 1777753) (lf 3293511) (lf 1026920782679015478))))) (node (node (node (node (node (lf 1106053) (lf 116560716267604) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 53332287348761) (lf 3391829)) (node (node (lf 253969) (lf 9150548930943806783542) (lf 253969) (lf 253969)) (lf 1080961228892078224) (lf 1585320401457315920) (lf 100066028216374)) (node (node (lf 100615985504407) (lf 855765302187819016) (lf 100615985504407) (lf 100615985504407)) (lf 14430036163) (lf 13282196226605860028456) (lf 8043744270026546003992)) (node (node (lf 12819095703) (lf 12752126112) (lf 12819095703) (lf 12819095703)) (lf 7449731143) (lf 811091) (lf 7896026211044618059816))) (node (node (node (lf 9463472261) (lf 963886880570130516) (lf 9463472261) (lf 9463472261)) (lf 96768366002312) (lf 123709622493337) (lf 3440993)) (node (node (lf 5435957261) (lf 9150611993433217990732) (lf 5435957261) (lf 5435957261)) (lf 12282290327) (lf 141302345441441) (lf 981902375571374166)) (node (node (lf 88520954929301) (lf 7674728314962298044424) (lf 88520954929301) (lf 88520954929301)) (lf 14564335753) (lf 15906726093) (lf 100067102130230)) (node (node (lf 2617548835) (lf 882809991709884454) (lf 2617548835) (lf 2617548835)) (lf 15101206735) (lf 2097401) (lf 9150611973642008690728))) (node (node (node (lf 1237127) (lf 1026940573888315482) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 999920078253801626) (lf 3285391)) (node (node (lf 10134659219) (lf 8855419057754612645974) (lf 10134659219) (lf 10134659219)) (lf 105015575691422) (lf 1603336999258325028) (lf 98967590469656)) (node (node (lf 102814874558611) (lf 855766402504769556) (lf 102814874558611) (lf 102814874558611)) (lf 120410416439491) (lf 132507192090831) (lf 1053942378832674870)) (node (node (lf 125905692565667) (lf 118760007925848) (lf 125905692565667) (lf 125905692565667)) (lf 48933972369429) (lf 3482023) (lf 136351522848888))) (node (node (node (lf 614411) (lf 1080992565509881962) (lf 614411) (lf 614411)) (lf 16040452267) (lf 6510338135) (lf 3506553)) (node (node (lf 117108257235077) (lf 9150666044325327929434) (lf 117108257235077) (lf 117108257235077)) (lf 14295867589) (lf 15973802182) (lf 1116991673835913240)) (node (node (lf 720662262378037388) (lf 999887088273571862) (lf 720662262378037388) (lf 720662262378037388)) (lf 121510062301387) (lf 202317723664464) (lf 1116987276863143976)) (node (node (lf 8412526040113556504708) (lf 972891881472720976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232641372183) (lf 3178789) (lf 1117009267364134996)))) (node (node (node (node (lf 1204359) (lf 126456320917606) (lf 1204359) (lf 1204359)) (lf 2751782921) (lf 66526426865689) (lf 3359063)) (node (node (lf 1187975) (lf 8634112154473037873206) (lf 1187975) (lf 1187975)) (lf 1482899) (lf 193520556769360) (lf 117659824873558)) (node (node (lf 6715326495144419672198) (lf 7969669054559328321544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 15503909063) (lf 1630363545429098538) (lf 8265123213309972791320)) (node (node (lf 88521357631641) (lf 130854635700334) (lf 88521357631641) (lf 88521357631641)) (lf 16040730831) (lf 8121147479) (lf 8486322021404397453352))) (node (node (node (lf 10000375941) (lf 1035944474608189524) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 16711950553) (lf 3391845)) (node (node (lf 11879456909) (lf 8043744303011894837332) (lf 11879456909) (lf 11879456909)) (lf 991287) (lf 9445746397716005191840) (lf 1035951068658057312)) (node (node (lf 88520954912905) (lf 972852293282758664) (lf 88520954912905) (lf 88520954912905)) (lf 118760544960648) (lf 16175177901) (lf 12483723420)) (node (node (lf 1351843) (lf 104464745562150) (lf 1351843) (lf 1351843)) (lf 14027432081) (lf 2105565) (lf 9150666016837537234984))) (node (node (node (lf 9739988966106397196292) (lf 1117012566435889242) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 792728653582860428) (lf 14832853205) (lf 3457393)) (node (node (lf 1237139) (lf 8855446079352376918102) (lf 1237139) (lf 1237139)) (lf 13356277955) (lf 15839568036) (lf 1008900884732313624)) (node (node (lf 120409073901723) (lf 999887088139354132) (lf 120409073901723) (lf 120409073901723)) (lf 1053955576194228418) (lf 131407411994831) (lf 117660227698774)) (node (node (lf 125905692598437) (lf 936856487383924804) (lf 125905692598437) (lf 125905692598437)) (lf 1531272257522401300) (lf 3211529) (lf 112162669690956))) (node (node (node (lf 112709673787525) (lf 1026922981836488758) (lf 112709673787525) (lf 112709673787525)) (lf 8781505959783715651750) (lf 123710025195727) (lf 3359103)) (node (node (lf 117110136348821) (lf 9150666047623862812768) (lf 117110136348821) (lf 117110136348821)) (lf 14295801989) (lf 130857387475110) (lf 8043600154838469885976)) (node (node (lf 990879889489035404) (lf 891817189890899990) (lf 990879889489035404) (lf 990879889489035404)) (lf 112713566560397) (lf 141303419363505) (lf 954862088324022312)) (node (node (lf 88859811120685952419553286) (lf 999917877283504216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 119311441649815) (lf 3309863) (lf 1080990365949755494)))) (node (node (node (node (lf 1597587) (lf 954875283268862028) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 136903762043093) (lf 3391835)) (node (node (lf 1302663) (lf 1117018064396681316) (lf 1302663) (lf 1302663)) (lf 1532067) (lf 123710025179297) (lf 1008906381149601846)) (node (node (lf 7896026205551422750854) (lf 999887087334047752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14027382981) (lf 131407411765419) (lf 8634112137980363456536)) (node (node (lf 123705863938201) (lf 855775199671664676) (lf 123705863938201) (lf 123705863938201)) (lf 14966972615) (lf 974903) (lf 1116994973444538408))) (node (node (node (lf 13221666949) (lf 981902378591273046) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 9150593986187843240088) (lf 3359079)) (node (node (lf 14026940553) (lf 9150548947436481200212) (lf 14026940553) (lf 14026940553)) (lf 991257) (lf 6913040483) (lf 102265051611160)) (node (node (lf 972865490711134356) (lf 104465416945676) (lf 972865490711134356) (lf 972865490711134356)) (lf 58829979623499) (lf 8855504637150434525356) (lf 119858848301146)) (node (node (lf 1351717) (lf 8191327237512327004198) (lf 1351717) (lf 1351717)) (lf 16175079633) (lf 25636552814) (lf 116560313548884))) (node (node (node (lf 10268778629) (lf 1117015864970772576) (lf 10268778629) (lf 10268778629)) (lf 1062946280693858444) (lf 15101305037) (lf 3424627)) (node (node (lf 117108257235091) (lf 9150621006130030886998) (lf 117108257235091) (lf 117108257235091)) (lf 1613893) (lf 1892455) (lf 918833290231250968)) (node (node (lf 981886983952629915) (lf 972881983049498644) (lf 981886983952629915) (lf 981886983952629915)) (lf 1679437) (lf 1080995317913600174) (lf 1117004868243882060)) (node (node (lf 99517413499013) (lf 936857586895552582) (lf 99517413499013) (lf 99517413499013)) (lf 120960776315028) (lf 3195149) (lf 126456320852070))) (node (node (node (lf 112710479093893) (lf 7896161326730020814902) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 122610245099727) (lf 3473791)) (node (node (lf 7822230220957885309074) (lf 9150666049822886068324) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 125907840311429) (lf 66528037642343) (lf 8855256894083166552088)) (node (node (lf 6375596055) (lf 104463671820310) (lf 6375596055) (lf 6375596055)) (lf 121510062301325) (lf 1153054011731837136) (lf 1026919682362081320)) (node (node (lf 127005338443943) (lf 1071978769856446558) (lf 127005338443943) (lf 127005338443943)) (lf 118761685827734) (lf 3178821) (lf 963870387895713846)))) (node (node (node (node (lf 1409359877) (lf 1035940076561678412) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 16711885015) (lf 3211615)) (node (node (lf 1695903) (lf 9150566957436944203852) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 123709890961569) (lf 963886877550231636)) (node (node (lf 5972893719) (lf 972881982244192264) (lf 5972893719) (lf 5972893719)) (lf 14564253833) (lf 129758144315562) (lf 819747501627588648)) (node (node (lf 1008894837821505688) (lf 999903581887512612) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 62128917192781) (lf 2039929) (lf 9150548923247225389096))) (node (node (node (lf 188423) (lf 1053959972629332054) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 121510733373595) (lf 3391851)) (node (node (lf 7674638256168252833928) (lf 9150621005030519259220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466155389082) (lf 57731139264581) (lf 6715371531134182948888)) (node (node (lf 1269787) (lf 1071961174314958860) (lf 1269787) (lf 1269787)) (lf 129206509478091) (lf 7584211047) (lf 128654941323370)) (node (node (lf 1315106069458231300) (lf 104465013997610) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 5839167571) (lf 17249018081) (lf 125356406571108))) (node (node (node (lf 11342651529) (lf 1117018063994028132) (lf 11342651529) (lf 11342651529)) (lf 12819243183) (lf 14832738461) (lf 3408249)) (node (node (lf 86321931657349) (lf 9150593986731289870426) (lf 86321931657349) (lf 86321931657349)) (lf 14295802051) (lf 61029808136231) (lf 1026919681288339480)) (node (node (lf 86322065875085) (lf 8191246162823429537812) (lf 86322065875085) (lf 86322065875085)) (lf 44535388872717) (lf 62129856913489) (lf 1117024659453182064)) (node (node (lf 6641602578041397330052) (lf 1071965575716913222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1761367) (lf 3277079) (lf 963882481986748492))) (node (node (node (lf 918820095555379332) (lf 8043744286519220420662) (lf 918820095555379332) (lf 918820095555379332)) (lf 797232803100295312) (lf 1008928926708908190) (lf 963853892201398296)) (node (node (lf 1237015) (lf 7231754255613330292744) (lf 1237015) (lf 1237015)) (lf 12027664488512300269574) (lf 62129454227497) (lf 7896161310237346398232)) (node (node (lf 14966595743) (lf 7674755344256643710998) (lf 14966595743) (lf 14966595743)) (lf 8707854107422429315212) (lf 1153054011731607728) (lf 1116991674909655080)) (node (node (lf 6715398561535624495238) (lf 8781650087062056714310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 53332287348821) (lf 3342663) (lf 1035927981933772854))))) (node (node (node (node (node (lf 1204357) (lf 119859251150938) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 66526426882073) (lf 3424597)) (node (node (lf 385041) (lf 9150566945342316298294) (lf 385041) (lf 385041)) (lf 1499317) (lf 193520556818520) (lf 819747500218302504)) (node (node (lf 118208171548823) (lf 7969660047360073564168) (lf 118208171548823) (lf 118208171548823)) (lf 15503777987) (lf 1925227) (lf 8265105198911463276568)) (node (node (lf 14966579351) (lf 114361961283664) (lf 14966579351) (lf 14966579351)) (lf 14027448523) (lf 203417570787410) (lf 8043600163634562908200))) (node (node (node (lf 10000343173) (lf 981901279079645268) (lf 10000343173) (lf 10000343173)) (lf 96768365985928) (lf 16711885013) (lf 3490145)) (node (node (lf 5435957257) (lf 8855473095452583051340) (lf 5435957257) (lf 5435957257)) (lf 104465886920854) (lf 141302345375905) (lf 1008923973335646294)) (node (node (lf 84122774184073) (lf 8191246156226359771144) (lf 84122774184073) (lf 84122774184073)) (lf 118761216065732) (lf 15906726061) (lf 12483657884)) (node (node (lf 2885984291) (lf 936853187238428710) (lf 2885984291) (lf 2885984291)) (lf 16174948559) (lf 2040024) (lf 8855473075661373751336))) (node (node (node (lf 1368199) (lf 1035947773143072858) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 120960977551514) (lf 3375473)) (node (node (lf 10403094675) (lf 9150566962934502342742) (lf 10403094675) (lf 10403094675)) (lf 1597507) (lf 1603338648727093284) (lf 102266125352984)) (node (node (lf 120407060603027) (lf 7969669061156398088212) (lf 120407060603027) (lf 120407060603027)) (lf 129206509461699) (lf 132507192090799) (lf 1116992773615976502)) (node (node (lf 125906229436579) (lf 12752126056) (lf 125906229436579) (lf 125906229436579)) (lf 1531272257522516036) (lf 3514795) (lf 102266796605494))) (node (node (node (lf 1155085) (lf 1117021362528911466) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 6376087639) (lf 3187075)) (node (node (lf 117110136316053) (lf 9150612004428334268512) (lf 117110136316053) (lf 117110136316053)) (lf 15369609413) (lf 15973802150) (lf 837769596450029592)) (node (node (lf 990879889489084564) (lf 855774099220496406) (lf 990879889489084564) (lf 990879889489084564)) (lf 130306155323595) (lf 132507192107217) (lf 819754099502661672)) (node (node (lf 8412526040113757855876) (lf 999913479236993104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103367511432038939215151174) (lf 3195173) (lf 1117012565899018330)))) (node (node (node (node (lf 1335431) (lf 128655344173162) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 66526963769369) (lf 3424599)) (node (node (lf 1302673) (lf 9150620988537844842550) (lf 1302673) (lf 1302673)) (lf 1532087) (lf 123710025212113) (lf 123157383012448)) (node (node (lf 7895918115861830975622) (lf 8191029983444245594120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 127007486173379) (lf 1630363545428901930) (lf 9150566928849641881624)) (node (node (lf 123705863954589) (lf 999917875270238296) (lf 123705863954589) (lf 123705863954589)) (lf 13893198023) (lf 8121147447) (lf 8633895973994342301736))) (node (node (node (lf 11074117765) (lf 1053958873117704276) (lf 11074117765) (lf 11074117765)) (lf 129204361732267) (lf 15101272217) (lf 3424613)) (node (node (lf 14026940557) (lf 8265105231896812109908) (lf 14026940557) (lf 14026940557)) (lf 8120623129) (lf 9445746397716005126304) (lf 1117015861950873696)) (node (node (lf 119307817394325) (lf 7231799293808627335180) (lf 119307817394325) (lf 119307817394325)) (lf 118761216065672) (lf 15906676941) (lf 112162266906700)) (node (node (lf 11476983971) (lf 1071961176059789350) (lf 11476983971) (lf 11476983971)) (lf 132506252353741) (lf 1941725) (lf 100067639132214))) (node (node (node (lf 9740061023700435124228) (lf 1026943872423198816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1062946280693907620) (lf 14832853197) (lf 3482023)) (node (node (lf 1269907) (lf 9150593984532266614870) (lf 1269907) (lf 1269907)) (lf 13624713411) (lf 15369535652) (lf 1116987275789402136)) (node (node (lf 120409073868947) (lf 855775198597922836) (lf 120409073868947) (lf 120409073868947)) (lf 1053962173398221003) (lf 131407411994799) (lf 119859250954330)) (node (node (lf 99517145063557) (lf 999906882167226436) (lf 99517145063557) (lf 99517145063557)) (lf 121510599237781) (lf 3227913) (lf 116560716202068))) (node (node (node (lf 95118293082253) (lf 1080966177365033014) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526761) (lf 123710025195679) (lf 3383707)) (node (node (lf 117110136283269) (lf 8855473108646722584676) (lf 117110136283269) (lf 117110136283269)) (lf 15369543813) (lf 62129454243941) (lf 8264961083723387158552)) (node (node (lf 1302559) (lf 909831588400414742) (lf 1302559) (lf 1302559)) (lf 121509793849485) (lf 132507191877809) (lf 963869287578779688)) (node (node (lf 100616656707747) (lf 118760007336024) (lf 100616656707747) (lf 100616656707747)) (lf 122609976533143) (lf 3326247) (lf 1117024660526923888)))) (node (node (node (node (lf 1597603) (lf 963882482523619404) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 119311441764505) (lf 3440987)) (node (node (lf 1433735) (lf 1117019163908309094) (lf 1433735) (lf 1433735)) (lf 1532051) (lf 141302345490641) (lf 1035927978913873974)) (node (node (lf 1253401) (lf 792724803009429512) (lf 1253401) (lf 1253401)) (lf 13356277897) (lf 130857723322570) (lf 9150620972045170425880)) (node (node (lf 123705863938193) (lf 104465417142308) (lf 123705863938193) (lf 123705863938193)) (lf 16040714439) (lf 7986798679) (lf 7896161319033439420456))) (node (node (node (lf 13221798021) (lf 1008923976355545174) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 1794139) (lf 3457383)) (node (node (lf 11879587985) (lf 8265123246295321624660) (lf 11879587985) (lf 11879587985)) (lf 12819325099) (lf 7181475939) (lf 1116978479696379928)) (node (node (lf 972861642219094152) (lf 972881982512627724) (lf 972861642219094152) (lf 972861642219094152)) (lf 99740291233317385788735498) (lf 1957999) (lf 123157383184480)) (node (node (lf 1315073083908046852) (lf 999890383721447462) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 15101206673) (lf 25636552798) (lf 117659825176662))) (node (node (node (lf 11342520453) (lf 1035953270701211748) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 15101304989) (lf 3506547)) (node (node (lf 99516339626131) (lf 8412724223781565628506) (lf 99516339626131) (lf 99516339626131)) (lf 55531042086981) (lf 61029942616135) (lf 954862087250280472)) (node (node (lf 981886983818403986) (lf 104463537602580) (lf 981886983818403986) (lf 981886983818403986)) (lf 44535388921925) (lf 1080995317645164718) (lf 1117018062383415396)) (node (node (lf 125906229502117) (lf 972886383914582086) (lf 125906229502117) (lf 125906229502117)) (lf 118761551593620) (lf 3244301) (lf 128655344107626))) (node (node (node (lf 112711552835717) (lf 8265096208204882935862) (lf 112711552835717) (lf 112711552835717)) (lf 132503030833321) (lf 122610245099679) (lf 3506559)) (node (node (lf 7822230218758660702340) (lf 9150639029324633423974) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 125908377182341) (lf 62129454243881) (lf 9150404799263056248856)) (node (node (lf 10805829787) (lf 1071961174986047510) (lf 10805829787) (lf 10805829787)) (lf 121509793800333) (lf 1153054011731837104) (lf 1035926881616838696)) (node (node (lf 127005875314855) (lf 130854635290728) (lf 127005875314855) (lf 127005875314855)) (lf 999917878962077846) (lf 3162439) (lf 981884786405228598)))) (node (node (node (node (lf 2483101701) (lf 1053954475071193164) (lf 2483101701) (lf 2483101701)) (lf 96768366002340) (lf 14564384921) (lf 3318163)) (node (node (lf 1695919) (lf 9150593979034708475980) (lf 1695919) (lf 1695919)) (lf 3691307031) (lf 123709890896033) (lf 1008922873824018516)) (node (node (lf 1677893641) (lf 999903580008464392) (lf 1677893641) (lf 1677893641)) (lf 14564335813) (lf 130857655943338) (lf 981877088213221416)) (node (node (lf 1008894837821505680) (lf 104464611344420) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14027448525) (lf 8121032793) (lf 9150566937645734903848))) (node (node (node (lf 319495) (lf 1080981570393604182) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 122610245001371) (lf 3441003)) (node (node (lf 1543675923) (lf 9150666041026793046100) (lf 1543675923) (lf 1543675923)) (lf 105015844192430) (lf 57731139018789) (lf 837761899868520472)) (node (node (lf 10404368998033136959498) (lf 8191327223218675843084) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 120410282221763) (lf 62129856897071) (lf 131953476206704)) (node (node (lf 95119098552483) (lf 1071961176328224810) (lf 95119098552483) (lf 95119098552483)) (lf 6107603027) (lf 17248952545) (lf 126455918198886))) (node (node (node (lf 6198790635083801870468) (lf 1053968768722354278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 8265136760400524181660) (lf 3424633)) (node (node (lf 99516339658901) (lf 9150612001129799385178) (lf 99516339658901) (lf 99516339658901)) (lf 15369543875) (lf 108203214782563847118798918) (lf 1035926880543096856)) (node (node (lf 88521223348365) (lf 8191327227616722354196) (lf 88521223348365) (lf 88521223348365)) (lf 1495239061920104516) (lf 1657386792662138960) (lf 98967590600744)) (node (node (lf 8412526040113757855906) (lf 972888582937837642) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 52232775721031) (lf 3293463) (lf 1008918478260535372))) (node (node (node (lf 918828891648401540) (lf 8265105215404137693238) (lf 918828891648401540) (lf 918828891648401540)) (lf 1080961229026328744) (lf 1008928926440472734) (lf 1008889888475185176)) (node (node (lf 47832447000599) (lf 7453115184498247565320) (lf 47832447000599) (lf 47832447000599)) (lf 12027736546106338197510) (lf 66527500738601) (lf 8265096191712208519192)) (node (node (lf 10671579287) (lf 8191327228716233981974) (lf 10671579287) (lf 10671579287)) (lf 8707854109071898083468) (lf 1153054011597390000) (lf 837769597523771432)) (node (node (lf 8486285992611741450374) (lf 1071978764487688286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526426882133) (lf 3195211) (lf 1053942380443287606))))) (node (node (node (node (node (lf 1335429) (lf 123157786034272) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 66526963769429) (lf 3473749)) (node (node (lf 385055) (lf 9150593966940080570422) (lf 385055) (lf 385055)) (lf 1532085) (lf 193520556818512) (lf 100067101958198)) (node (node (lf 118209782161559) (lf 720658412878348296) (lf 118209782161559) (lf 118209782161559)) (lf 14430101703) (lf 61030076604459) (lf 8486466127796380549144)) (node (node (lf 14966841503) (lf 122058542678110) (lf 14966841503) (lf 14966841503)) (lf 14027448519) (lf 991351) (lf 8264961092519480180776))) (node (node (node (lf 11074084997) (lf 1008922876843917396) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 14564368537) (lf 3514795)) (node (node (lf 9731940489) (lf 9150621000632472748108) (lf 9731940489) (lf 9731940489)) (lf 450601) (lf 9445746397716005191888) (lf 1035945571099918422)) (node (node (lf 88520954929289) (lf 7674755336560062316552) (lf 88520954929289) (lf 88520954929289)) (lf 972891882010476680) (lf 16175177957) (lf 136350985846904)) (node (node (lf 11208532131) (lf 972881984257458214) (lf 11208532131) (lf 11208532131)) (lf 15101206733) (lf 17181909208) (lf 9150620980841263448104))) (node (node (node (lf 1630343) (lf 1053962171652587610) (lf 1630343) (lf 1630343)) (lf 95119232770189) (lf 122060489179290) (lf 3408241)) (node (node (lf 1220755) (lf 8412724221582542372950) (lf 1220755) (lf 1220755)) (lf 4765294659) (lf 130307497435301) (lf 954857689203769368)) (node (node (lf 120409073885339) (lf 8191029990041315360788) (lf 120409073885339) (lf 120409073885339)) (lf 129207314768067) (lf 132507192058063) (lf 112162669559884)) (node (node (lf 99517413531813) (lf 118759067811928) (lf 99517413531813) (lf 99517413531813)) (lf 1531272257522515988) (lf 3383707) (lf 918834391085056054))) (node (node (node (lf 1206973497100812292) (lf 1117024661063794800) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 16040452263) (lf 105784551419033653416149022) (lf 3219847)) (node (node (lf 99516339626117) (lf 9150621011627589025888) (lf 99516339626117) (lf 99516339626117)) (lf 13758931077) (lf 15503769766) (lf 7822239225953552613400)) (node (node (lf 990879889489084556) (lf 104465417027606) (lf 990879889489084556) (lf 990879889489084556)) (lf 114912724082829) (lf 132507192107185) (lf 102266662354984)) (node (node (lf 1368103) (lf 114361960824912) (lf 1368103) (lf 1368103)) (lf 103367511432038939215151126) (lf 3326245) (lf 1117015864433901664)))) (node (node (node (node (lf 1597575) (lf 131953879056496) (lf 1597575) (lf 1597575)) (lf 7046766629) (lf 123709622509781) (lf 3490135)) (node (node (lf 1433745) (lf 1117009268303659092) (lf 1433745) (lf 1433745)) (lf 1499299) (lf 123710025212065) (lf 136351522545784)) (node (node (lf 7896026202252887867526) (lf 104464343171080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 127008023044291) (lf 1630361895557480490) (lf 9150593950447406153752)) (node (node (lf 123705863954585) (lf 118757994070104) (lf 123705863954585) (lf 123705863954585)) (lf 14966972619) (lf 974951) (lf 8855256902879259574312))) (node (node (node (lf 13221601413) (lf 1080980470881976404) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 136904298930329) (lf 3457381)) (node (node (lf 10805715081) (lf 8412679184486756958292) (lf 10805715081) (lf 10805715081)) (lf 335897) (lf 9445746397715736690848) (lf 98966516727832)) (node (node (lf 720660063086346376) (lf 7453160222693544607756) (lf 720660063086346376) (lf 720660063086346376)) (lf 118761216049288) (lf 15906676909) (lf 116560313417812)) (node (node (lf 1368227) (lf 7969885243834116915238) (lf 1368227) (lf 1368227)) (lf 123709085556881) (lf 17181802716) (lf 12483723436))) (node (node (node (lf 9740061028098481635332) (lf 1053965470187470944) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1062946280693907596) (lf 14832853149) (lf 3359091)) (node (node (lf 1220629) (lf 9150611998930776129622) (lf 1220629) (lf 1220629)) (lf 13624729795) (lf 129757741613220) (lf 819754098428919832)) (node (node (lf 837756402579759250) (lf 882809990501924884) (lf 837756402579759250) (lf 837756402579759250)) (lf 1053962173263995074) (lf 1080995317913796814) (lf 125356809093220)) (node (node (lf 125906229469349) (lf 107764891058244) (lf 125906229469349) (lf 125906229469349)) (lf 119311307415701) (lf 3260681) (lf 123157785968736))) (node (node (node (lf 112711552868493) (lf 1116994974384062518) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 123710025162959) (lf 3408255)) (node (node (lf 6641530511650192507012) (lf 9150621013826612281444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 125908377247941) (lf 66527500755045) (lf 8412535036313332006936)) (node (node (lf 2080595991) (lf 972881983183716374) (lf 2080595991) (lf 2080595991)) (lf 130305886871693) (lf 132507057660081) (lf 981883686088294440)) (node (node (lf 127004935774371) (lf 1071975471321563224) (lf 127004935774371) (lf 127004935774371)) (lf 122060287959238) (lf 3424567) (lf 918834391621926966)))) (node (node (node (node (lf 873787397950718084) (lf 981896881033134156) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 15101272279) (lf 3473755)) (node (node (lf 1695879) (lf 1117024661466447984) (lf 1695879) (lf 1695879)) (lf 12148056213) (lf 123710025113761) (lf 1116992772206690358)) (node (node (lf 1677910037) (lf 96766150901768) (lf 1677910037) (lf 1677910037)) (lf 14564335815) (lf 130857723322538) (lf 9150666008041444212760)) (node (node (lf 123705863905425) (lf 891817190830424100) (lf 123705863905425) (lf 123705863905425)) (lf 16040845519) (lf 7986798647) (lf 8265096200508301541416))) (node (node (node (lf 7231862348606289805445) (lf 1026938374865059926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129205167022243) (lf 1558297154224275530) (lf 3342697)) (node (node (lf 14027071633) (lf 8412724220483030745172) (lf 14027071633) (lf 14027071633)) (lf 12819325083) (lf 7181492323) (lf 774711505085333528)) (node (node (lf 972865490711134344) (lf 999903580276899852) (lf 972865490711134344) (lf 972865490711134344)) (lf 113813212455107) (lf 62129856929895) (lf 125356406440036)) (node (node (lf 1315106069458231330) (lf 8781650069469870669862) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 16174948497) (lf 25636487262) (lf 119858848432218))) (node (node (node (lf 92919001391241) (lf 1053967669210726500) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 14832804045) (lf 3252619)) (node (node (lf 117108525670547) (lf 8486511200076538052698) (lf 117108525670547) (lf 117108525670547)) (lf 11953940561512599404548) (lf 61029942616103) (lf 963869286505037848)) (node (node (lf 981886983952621714) (lf 1071961174851829780) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535388921869) (lf 1076488969238724782) (lf 1117019161895043174)) (node (node (lf 125905692565637) (lf 999907981678854214) (lf 125905692565637) (lf 125905692565637)) (lf 120960574849172) (lf 3162383) (lf 131953878990960))) (node (node (node (lf 112711552966797) (lf 8634031089679745056822) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 1008928926708973774) (lf 98966248153112)) (node (node (lf 7822230220957683957892) (lf 9150666050922397696102) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8412670172895966150788) (lf 66527500754985) (lf 1116994972370796568)) (node (node (lf 10805829783) (lf 7453367393773962166294) (lf 10805829783) (lf 10805829783)) (lf 8707854109071898132676) (lf 1085498367919390896) (lf 1053941280126353448)) (node (node (lf 127005875298467) (lf 8191327255104513048646) (lf 127005875298467) (lf 127005875298467)) (lf 122060220711062) (lf 3211591) (lf 1008906384169500726)))) (node (node (node (node (lf 4630618117) (lf 1080976072835465292) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 136903762043033) (lf 3375457)) (node (node (lf 927837191354318982) (lf 8486529206778466173004) (lf 927837191354318982) (lf 927837191354318982)) (lf 7986405399) (lf 141302345441489) (lf 1035944471588290644)) (node (node (lf 5972893717) (lf 1071961174046523400) (lf 5972893717) (lf 5972893717)) (lf 14027366537) (lf 16175177963) (lf 1116985077034582056)) (node (node (lf 1008894837821472912) (lf 1071961175925571620) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085573325) (lf 1693419988264484952) (lf 8486529186987256873000))) (node (node (node (lf 581639) (lf 1117010367412633686) (lf 581639) (lf 581639)) (lf 1053944578930204834) (lf 122060556427466) (lf 3457387)) (node (node (lf 1812127763) (lf 8412697199984778100822) (lf 1812127763) (lf 1812127763)) (lf 105015844192414) (lf 1603338648727339076) (lf 8264898033328603856920)) (node (node (lf 102815008792731) (lf 972854492306014220) (lf 102815008792731) (lf 102815008792731)) (lf 129206375243971) (lf 7449960551) (lf 136351522717816)) (node (node (lf 99517145063587) (lf 107764891648068) (lf 99517145063587) (lf 99517145063587)) (lf 6107619411) (lf 141303889133792) (lf 128654941454442))) (node (node (node (lf 106507) (lf 1080990366486626406) (lf 106507) (lf 106507)) (lf 11745452199) (lf 1826911) (lf 3449251)) (node (node (lf 117108525703317) (lf 9150621008329054142554) (lf 117108525703317) (lf 117108525703317)) (lf 125907840311491) (lf 108203214782563847118798886) (lf 1053941279052611608)) (node (node (lf 121506840682645) (lf 104464343285782) (lf 121506840682645) (lf 121506840682645)) (lf 1495237412451287052) (lf 202317723713640) (lf 102266125484072)) (node (node (lf 8412490009117514285188) (lf 999910180702109770) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 52232775720983) (lf 3326231) (lf 1117004869317623884))) (node (node (node (lf 918828892453732493) (lf 8486466144289054965814) (lf 918828892453732493) (lf 918828892453732493)) (lf 1080961229026328720) (lf 1004422578034032798) (lf 1116976279532273688)) (node (node (lf 84022336846697872777953286) (lf 7674476113383164837896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 98531217821735768159698950) (lf 66528037642281) (lf 8486457120597125791768)) (node (node (lf 12819095707) (lf 1071961175254482970) (lf 12819095707) (lf 12819095707)) (lf 5436465223) (lf 974947) (lf 7527091329569755938856)) (node (lf 8486322021408760414342) (lf 48934106603545) (lf 3457357) (lf 1080963978207559734))))))
set_option maxRecDepth 524288 in
private def p20215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c7e2598638962b0eec58a4b1d87f62c6e2318a5f1633121458bc6250ce92c561fd8a5f078e2c4e3028670962313f42cf4b0f88a20f4207cc5b90b4503ce07c800501e52c3629c85b29617147c2d740ad815a0ee2584c4bf160f189c31e4b058b7216ba581c0ad00f92c0622583d295ff0b8c1eb4afd8c0618ac25f858307892bee1dd86030789122e03b848a95f3051c0b44af785d20f6257ac5bd0b5d29de2de8a7695e7016c09c4af18c7e143a577c42107a12bb61fc84a695d714e42864ae9889a0d0421f4ae7889e2b82572c05b065d2b8e083841507e12b860a3844095bf0ba450d4add877a28ce519861495b703a41eb4ad98732120a56bc407078a0b4c245c37d0732122a538c26f14e12b560ca818d013d2b4e27c859e95a310842534acf86260f42566c2330a2d2b2e07582989593197431e4ac7896a143a562c3bd08712b0e00281da958311342224aa1869a0d4416681a08ba702dc55045c98ba617da01cc2c905f6172401c4a7b82f602dc53d4abf88aa05aa55ec02300f52aee239843e957305f4064814e956f14c41bd44af885a12a625785ab09512ad60668287029d2ace321819c95631124234843e87d3042c08983e902712abe062817502b2053a556c1dd0512077a034c0a3003e01a20a9c43f02a52aae22c85ae95530ef421b4aa78086060c04f4aa5830a042a551c5230a352a1e12e827a8ae3010c543456f8ae215bc2d74aa1892e067254fc2c1153b0a341614a9b818e03c254cc51b0aa52a5e2088a3c83d70b1c0f545438a86027a336c0c3022501a61ad806886e702b40b0837300f5199e13485548ccb0b2c188465f858e0bea32ac0c30215194e1d4857c8c9f148c2d74371815a0dc2326c525049d176608e804882df01242ec816e8bd709a4161412b815e04ac0128a4c85ff189424142fd892e067a09ec0ff009b17ac17d404b80be012a01cc0390099012601c8048809f00e4027406180c204f217dc03f05f907ae01f82fa83d300fc17f403d807a07a207fc03d03d500ee01d80fe80d3017c034433587360d72031c06306690176021805c8c5b197c329460d8cbe18322f7c65f0bdd189e32f862c8113199404446258c4e189230cc6270c31182631386088c7f193431f46358c9a18d22ffc64d0bfd18be326862e8c7319b432746378cda18e2319c66d0c6517c62f886368bcb199c2f245858caa1612327c64f0b0905be05f803b02dd29960228a64824f010409348a9806222a20fdc04503f5080e022820283ff01140ff41fd808a07f2100c0450401042e021810a8223010c08841138086044a087c043021d0436021810c940301145004a958b7e16ba549c53104992a4620d85a0951f14c41bb4311808e0c42546c17b08fd0176012805c95170ea41bb4a8980260bda543c177013d2a1600a82f6950704141f94a8186160fca53fc2630aad227e1ab889e94fb10b42584a7b8712027a53cc395013d29de1d984b094eb02c404f405d824a0172539c3b30af917262fa85c894a7294c0ab45fd8bee199c2fe4a7184ee027a537c02f00f529b6055804504b2027a535c263048119a618b81368baf00bc03c40898bae0222328c6690ca216122fdc5f10bf5175612e85728b9b00c40d381da809700e4050804a80cf023413d404b80ce012c2e685d4948701145214a6984ae090252bc0ab0492295a533c1ad04be0902532c25903f5298e18583f68b8b17143044a4384b2290a530c66f0c2719a4309465d8cbe1972307c60f0c4e19d2301c6690c05297e2c884630b692976062815686e30dc403e466b8cda19ac51d4127815e049c02e4a5b8716027a32bc39708f5173632b85cc8ba7199c2e945c78b8e19ac2da4a59940618a252bc02d00f118760de821c8bf300bc03e45eb8bd618742fc4a55871e11fa529c011048129460bc82c0949f0c142714a4982fe0b022f4ca490bd105be0b780fe949b010402e45e18cce1782520c08d148117d633285f49497096c16045d98bb2292633285c88b8317042f5463b8cde0796334863a83bb077400381e4948f03240ab4a45808a0994521c1a703f5192e2af85c38b86192a520c08f058128fe2c385b3140b28142cf42bf801200540ed42bd857e026415e4a3d85c6115c1e845c58b8a198a51dc5870b6928be0c38a2f058128e620d85a4946f16e42d04a358356005a519c605078d28c62c985b4945f027423e4a2d882a28ae22c80df07a528a61de83c68ca7194c2c246058cbe1812513c6010c2319b43084a258b0a185432f86528c1719b43054a2385760a4c11d45998b32100c07e83e69443148c226834106ed287e2d8855d143b19ac33686448c47197432f8622943713242d683d091530a5c06380ee893b0b3c24e48a1871a0b3c1a8489f913e228427684f9114d228645484ef1149227e45188a109e6227a321c5bb0b4d176e32185da9433025c00b495d871e0d424adc45306f1251e4ae894707c2256a0d0c45306f9066e0d0808d0335285e21585a6942b02640ce4a13816a09fa252c25d0aa912761c68348892b129424e85ae891b125424685ae88f30b34509447788f2026c23b4a1386c228461c28348941f116c2d74a0d835a08e2505c65b0c5719a43154a0988a616ba503c3a3076a027a502c659140719b43354a01835a097c10149ff85560ac43c384010f051e3e15582b10f1d) (ReplayFast.packedGroup 6 0x2f3a3bbc77710c92f3e03b880d17f2094c1138331036606a45f781d70392203c404876715d612d427d8bce97f3095c5fbc1b1048119b63368136801b003404a824097e700c41294be197c20cf419c8ae100ee05140a08bf304822fbc12b8253006a2fd61d4891297e700340d48a7104a52b862268ae0975b2eb45f04bf18c12198c5ba4bef8482025400b4bed8856129a5f5c1a909952fa6501892697cf11342d74be58a7228fa5f1c03506f92f86226844095a7218c41d88570b0e0ff45694bdf8a1a14e442c4bdd94be20ea5edc63f0ce616ca5ecc85b17af0aac3fc4bd585e6075c2674bc982ea027a5d6cbad17912f4e26c8a0497932f243954bd18cb62dd2564cac917012f3e58384c097932f2419c868107562ed25e4cbc90e552f3632d859e9797098c2bb4bc9845e0534226837d067a0b9c3408016978f1cfc5e2c2ab0e512f0e18b84e89783001c00282410132053a5dfc865177b0aac3fe4bbb8ffe0aac43346fb88021bea5dcc3ab176f0b9c1be4bad867a01d45d64bb58456052c04f4bb384c6154a5d6cbad029a1caa5d8c40707f620fa5d7c68f05561a225d6c681002e08bc395477785621dda5cfc40708121b8a52ec45514b90fa60c283e889bb163c26e49fb8a4a27ea5ccc25917312dde29c8b76970b0acc5c24b71889a2dc2103c01d040d2d1e12d8b46969f05ec5a74a738b7a29ca329c5290ca5012e00c804a95df11445774b3388962b82521c181173d251605589449227116c489457b82ee15ea50bc4ed164128361338b328ba705ec2e945e98b76285a1b9c5210a29097e01583728103097c506407f8a56147c2948081012201fc03e85d900120d3a040c52b0a3e14a41a6834b0bb2002404045dd805a078a2edc2cd07ad17662d68ae08b9f0e5c131809e8b830e6c24140ff88220f42043c42507a1021620e83f48107069c0ff40498a42132a00dc29d0232082c05e801b010a00ec043808301fe17a402440858036082c2ee85db0b82173c07f80850bb1084e1098a428cdb044433681389757061c23d4ba9806203da5d3c2b30da12e9616a8b3a974711441e94ba1817202d425448a791760b544534abd814e2af20efc1a903bd28162c38a050b612e7e1c7843d08f52e76291833f0a2909ee13d852b05012e6e22a89fd8b7a23fa2a8c1a70405153e2a7809d0aa127ee119824c928b09142eb4905920a04644a2469d87fe100c20288b88d3727ec34e84010d3527ee20383fd0d4900f626d803c93f3116c0b5449f877a0f1224cc499093e16ba4dbc44d06f126d622c83d289bb14ec26e49278a762d2247fc52b0b5d0d66493835911fd26c625984be928310fc0a849298b0e16c2492c3410a29244e298807706f91a7e049808b022a067c34f44898912106c49289130232024c0458925022a067c04b804308fa258a489c0930116249408a819f012e010423e8912924b17dc04980950586122404b80450086106c218847d16ca19e2486c5270991241e1dd83c4891312241cc804700820cb2480c0970126011c02183f308f91aae0238043008224a448683e11249122624485a48d4f046c483469f8086187c0208695920e045c480461f823a04644a0448981f2187c0498097083611f421283f9136217dc30586950d561a7c35383bb091126c604b8095008e0114269855513f226d44d884d5136d27e64fe89f909ae27ea4fec4d909b627f230fc4310bee19e433e83f914620bfe17f86748bef0254049804500860a942ccc28d0581122624485f70b31182e023804509cd17de305861e8373068c2fb85e503712e6610b8a4d000e07ea5cbc28d04812e56227816a9727068c01ec25500792e4607a80ef171f11641e84b8d8a96138a5c5c091011e155a5c4c1af03f501e603c8a0f00f92e1e04582cd0066005a2bdc123021915de2bb85a90af52e16157877a8de70acc3794a5d82ce297455f4b838c7e185a378c6f109de1bba5c0c5890b3d2dfe2128a3c96fb12d425f4b7b88aa12b25bbc46116ee160c2c08b798a1218ec2d84b7788c22ca45b44b758b0e167a5b9c5ad02ce0594015807c96e30d041bd4b6f8b5616a40d0849f07a12db629c8b09896a2c242844b6b81a606625b4c461086d2d9e2988077049d2a2616e82ed002d25e60028a888c93189c324493180b60892496c97912620d54496497986ae0d644bc4b6592e20a744d44b63940616ca2c2c58516c318241e24b5f8a4e16ba5aec45b06f12d6e21383d296b3016c20e830b06552d5e02d813696ab12d42604b53866610da5a8c6750c4a121a1c0c52b049d00e61c080388b8b17141e345fd8c5a19c2164c25f035a07f20f4c57f0b060f92031c381059207a42fe8062969f124c23e4b4d81720ee2103c207034606d25a5c0e105312d262c785b2968f02d40bc809e968b02d45a1c17b013d2d0612b8243134306a411c4917922e082c4d04b3f815e009c526466b8cd6196259ec303002d2cde0218b36967712d42614b398b86198259bc04707e92cd601880f4966713841014b318a46145a066c0cd02ad2cbe048808f0aa52cb61c184d505f52cae0be80c902252ca630c86750c2e18fc29c85090afe16c2141c0ab00f909f6141808f04f92c9e22d807702d52c965928b270ef613ec42d4b2789fe13e43b94b2590ce1de427e885896470e5c252442f885e190a590c4b30981)) (q (ReplayFast.packedGroup 6 0x9bc13a8229153a026c1a88a538356294a114c2bb052608a40f0473395ea1ccc397473583060fda399cae1160a0cc4146873b0e6a2f6425a873f0e66161c1de8a2516d12dbe1b18b6f05760a345b585eb058609bc2bb4baf8b0e163c4774b6f95c20a540a84b6b86ce15bc1274aeb84d215da570c363067a0ce42268b05088205340a58293051a2ebc5388017091701d4127400d801a122c22b800f15c208bc03b8b1115fe244c2d78b6f07522baa588c3d107a60b3406b801695ff0b341e78017028605a245fc465086d122e117800d117e10840078ae108ae0f441e9848b059a0d4400b809101362daa45fc8bf08ae16bc575cb7f0b7d2b8622b800905e201d4534c351070a0df22edc01701de176a45fc00d117d298622b800905e201d41a883a106f9297604d82c2917f115c17183a906fa091403a864100260d44311c3910aed121624286230b3d201629c84651409122e22b83d106c212a21d5c463117d08a6002800902a2026c1a8400d88ae11042458339067a20140a28141001a115c171891307ae0eac074809f04522fba402c4570882122c5e08641018a2bfa245c339067a051c0a6848b0006190622b82e3147a0f5c21380ee891705341178457176a005c03782f106fa0f5c05c8bf287eb026c085436395c20d8c22d807707ea122c401880502ae05a40b38a5d032619041988c0a94bb2cd407a8253000e29a2402c0110026090404e83509007026404d8c288c83089c1988803101a20143208c2315d5190603b845b0662190458886190132027412b8ac514ba0d44129813b0326004c59a8168900f004c00480f490072fac6188a671142089c198880315d6190430c8c0916d2201a401c4e914c1122e1fa848b10052bc6158876a89172b841b183f500ee2bc424582270662305c4028c43180a2fac4264c1780ee2bc42458227066220146028beb182d30165638641180a201a60bcc3910b52bc622d8af1075a12b404e809b03260904003801102ae03d40b44a5380120782245c07708b60cc461c848b10ca2bc4628809d0136294a1fac36315c20fd25efc2e51225003e0078c46909316ec2d743f598460fd230bc867182e214a1fac22b044e0cc430b83f51832212457581e51622191c414882f106213e46244aeb8a1e12d45ef48499086212c42484f915d6312431b86449833307422d88a1066216bc2dd8c0b18122c4428784b5109a306442c4b11877a01dc22d83310c7a19043028619158a04ec0b480cf07920b4c489838506a2003c0098009162130264218849108214e4575863f03ca19cc3238ad30fea312427684fb108a31346044c498a722db42ae82d30732244a569c5930b650fd603b845b11420cc442b8847105a218c62488650916161c27c8c5102762b1430a865d15a6167c15982ab07f20fd2628cc3d02cd312660e88a1066216bc2dd8c48989f20c43f8c2ab0fe130fe15587f4962305a40b380f5016e18b60c5809e8c2f116c450822706622c1461f8c4b0c2e20a44128831096a143c31f8673162218b44134b1188c228ea30bc6170c5b0eb4600461788b62c1403b833116220ef430b85871886213425a850f0c5a18f230bc85b0c2e214a588c45b160a0cc4421884b108212d420385870a1e18f432e8b1116ea0aac3b784ef0fea2114626c1f509d1312e22d839106a20b3448985690b5d30fe4238c3f105931262718a6085e7116c2d780770b7a132416f82f3188f025c1a8448b908e122c4164ad788b62b5a179c45b05be0bcc1a880170122026c0a1816902ce03440cf4ad78cb6198c301862515ad311615986da98870ef422d8b690c2a184c302862115ad31061698912987f116c1988b0510ca122c1d684ad187b064c61dc2b30dbd122e432845b109e2ff42038b6905a6184c310848a86c70d8c3954c398b7230c42ba857304ae0e146144c37879230d63048630986709d410e4c318722098c6144beb97d6090404e8c2f86a230b616684c898570e442b94c29848200541a84c0b904a302c4164c2788320fba612c4f31701308e17284c89843072c2654c1f8a7613cc51f47fb85561fea603c2ab0fed1ffe15587fe86c7301c1b1822706621cec39e8aeb0a7218fc339873f0b0e16ca2afc4f90abd0fd61fa86df020e1ff260ec3910aa5306e2c38bda98332ddc4214c1796ee212a30bc61716d12b7656e8b6889a3072c2684c1583ca304e323855c94c3213c431882d108e21742308b6914c230462c7853b0b61302e4178b77104d301e57083630662302c2dd8c06981f106c1f74c0d81720a02605cae106c60cc42d78453180f1cec603873498131de45bb876e980f1ccc5bb873c9157118423188aa97c314e429f885e86c70d8c1d0839117c216ac2b94c058c322da61de8b6898070a5400b4be187220e845f04c018b7a15ca5f0cbe10aed289e1de8a2715892ffe5018a5e97c309d45828be097fb211c4278865077a101c5b48a27944e0f12464c46511912f1e3b882b110a50d8e5708bc704ea2ff41b18bff17c12f3e5e788e897ff0d44166827504ee00244508a37065210c45264bfd86a20b341228bfb87520df25e7c46111c12f1e5e7822f04562e5c5e34bf985621dca5f0c73f0e330ac438c4bcf8b722c141b1857c975b0ac43b84af1875a2a82256c5bd0959185e25a8af10c2d2b865d6844d08822f84570833d028a) (q (ReplayFast.packedGroup 6 0x303c1a880150026002416685db08520f42006c079001a16e421285a6801b01e431d800f001a11442de82f3095a129c2118a25069a0d3c04e809b002a004c00482cd1086176a006c63b001a0d341c8807f11420cc4425885308c20d8c2718860801b01fc31d884b10a601e422b8529001e2284198846114ca29842d7800d16d61cfc03b8b67122609442b588c7034e0d8c274886094cb01fc3e146418586288a178c46508c2233203fc63b05e20d3c1668009002a0d341c88385001e228403c833100fe190454e845916220f5c1fc80df10ae1b74146857709d209d453246cf85560acc3674a9d869a0e444508331096e138c39c464180fe18ec178834f059a01e4320845907ae037c622852b0991190631d82f100fe14ac1a78013002a2f6439b407f8c760bc41a782cd0012004c00a834d0722027400788a100f20cc403f823b0f76190422c8b1107ae0fe406f885709c61b7615986dc8c83026c04e8a9c85e30a4c178450d866212da178c0790c76115c294800f05e229842868077118e2fea286c0790c76003c29482f114c214341a880130c81205e158876c85e301e431d84570a52003c390881707521eec1788b1107f22a82178c45705e12a8619888570b0e12d43de88a10662138c29a8bdb0a110bc603982f106f9205e22b8529001e0bbc40b8c2d06fa0d44039850c94bb027452e484387ae05642d7852b108528ee02d8328944b115c2948af4918f2bfc588484788ca231a0e0c1c1099520960e184ca8c7701e4599873f00f22ccc602407f8a4e30b203cc07f00f220b225bc53f096e18ec5a4407981f201e240bc527070a30ba286c3371805090e13a825280f320942de807f048601e4286882880f301fc4188243104a0bcc2de88470a52114c2568a25102e01e2512c5291855215e25b84ef1591211e03f8243104a0bcc2de883111420cc41a68391108e138c4154847896e13bc31e872f0cba11545768b80904b01fc4138243104a1184418833106c620ac42387b3102f01fc295881704ea2bc2423c24311420d341c884e286c712dc31d8362903b2df4313cb610c6118661de83bb118914362938c528453301c429407f845214345f682290b52090c294834d070a143403f884710c901fe1988243045214ac294834d069e027400a823b070a16b4286807f0a4e12b404d8619096a00240098a9d0f6e064c1de87c301ea161c0b4813b144a2b1230cc85b051a2f5a286c243045214a41a7834d11421434295809d002a08ec00482cd00260e1404d809100fe16b454e83250862067c07a816a8a1b090c11485290a4e0cc4286885717fa0b5440e450d848608a42958529069a0e44450850c8453090c11486270b721cec50786188c4f08a4313886504860bcc2de88478e7630f45bd4627848608a4198884710ca28ec427422981f208a2179c38518ad08a611482f30b7a090c3138453075a12b403c8391180101e61a88aa1001202a403c462785e616f4121861884530bcc2de82430c4e0eb41148c4b0ae5189e2de861995c20d32179c2430c4e0bcc4508c2d06a20e44286c4e306621edc3dc8b6908c228ec30c88610cea0d8a179c2f30c4d0d8e29f858f0b610bce121800f06c60bcc1144363869e005428642f384860bcc1b1807703860942563c2d515f9189e313824306621edc3e18a3b0f71210e54f8a22902f08a41b18b668edf016c196462784860cc440b822906c61dbc03b885b1096214c1288b69036618543138b3b05a62fd23b7c243066208a41b1807716ce09d43b78c4317591dbe158876e902f2284198834d069e0e141c882cd102e216c410884b10a60ef456383f907de2ec240bc817109a206442083bd18922b1a40bc407108612d451d881705aa302c27e857704ea1dba421c84314772da423086190cea28ea563c2d5078a181c31785ff0c7e2e941af8ac703660194113825098b318445b44c57875a0d32629cc2d15c20d42604c45318a52a760a88a9d05752e6629a8576816302c45cc45d9981218c2121c2430a5617643904bed8b5a16a45f645d58baa15f262ac10707e1314e1d684a698a309e4138809e989b0c2c1f7406b80d62ee2624c3f906492fb61d98bec988f0ff420388c698730aac3d644b7896e14fc2844c318b7215ca614c3b30ae52c1e5838ba498370e4404f4c17832603d2121c24315ce1c82607c5b915c30e14615443b805a01ea121cae115ce090c6078b0508760aec149828d1836305c1614c1b811a026c1a58009059a01ec127825104ea13240f04c1983ea139a60bc08f013a09bc1a5824f001201ea607cae70e7e2b9c6024c0b897e282c5ba4c098c120f2a602c28d17892f465ff86008fdf2bf45e8473185561fba286c013177d090e570822f0e6214342dc824297e709d45f7c22517d72af4129424397b2132c009824317820d2a5ecc4cb0992075c1668a1906951da6158876897830e141c88578977f2a242644bb5870a0d2a398c22715c22dbc57383310e5e1434607873b0e6e2b1c31e86050e620fe451b436986d21ce2398c72d0e621c6616a89068a1b2b9c5da85ab0662089c39f87190aea14d41468bbf183614325dac2b908812dbe167838d06951c6613a871886d314fc5a44029864a00a4196422984522dbc1b484c896df08a45708b6f013630ba399c77b054e2002114c36315c21ccc1b6824f04a2) (ReplayFast.packedGroup 6 0x2d723c8c10705491c2e06e82988e0b064c25446c1915a119445a450b8a161c2c23287048d732e1415886b88d771aec15382a90d811aee37a82af0f2117be15982ab05621aea108c5ef0ce1083648b8211041a2452424c45510912ade2c38c668c5b024404d819e83230644316412d82d22cd40b3812d02d124fe22d8ab6925724ac025893e9903113c21f4c7d830a0a92616c04301260b0415247338eca1cca421c5250466145c4218147089e110415d8269030e2a7a421c5250466145c28d8391108630b41a448438a4a08cc28d851700ee116c4218bd516ce0cfc128825d0ad6072c0e18281011602d400b814302cd2f961468be498df280c5864c6187260cb25f2cc6118dd190e181832c8c83190404384550c860a345f283d301be31f2552c3f3154a0fba63fc4ef09f2217a63ec2870d9d143e113850e98f7051c2224643850e1f0c5f28643010d31e62c788d298ef2e143714be58c821084043450f8662143a582c19309611fc625a85088f6f117c335464198de0a1c1468bbd0fe20a341438c6f010e2f942de8b050c8212d439882d50f6e1eb41de858d0b09190604384550b7a16bc582864097cb0a1c6378be50f811fc66378287051a1fc263ac25b05851f1e15587c698e70b543f74be589f22f92638c42d14ed31be6378c17850e1f0a320c28d050e0a540438455028e2b9c222846d08d619041a5808f00122dcc60b8bf498df17a40434c6d88d22b9a609c62b18252a46548849e918f04fc4634c6b80b610b41974c698b220f9c2d84c678b22164c4414c65812211fa53ec3a714f9318e1de83bf11650ebe1d7839f013d22be20088ae96b7037c5ad43f5987a0fd2043c087051a31861438c3898bf01f40b34087850e021a545c52905c62a2a62ec1ef09cd0f9e30783e68d870acc3614c5b80b6088262cc2d314c9315e0df81cd002d314e0fa830509cd312e15587848f030aac3c04c49858609a413284e8810f021c3e14bd986160c925d2c2d50bb22e925dcc05b06552e4616a8ba5186a127a59dc279076e15da505c59f14162d5258cc40b07fa1c12582c529141d2a4661a8b3a8f732d8c3224087850e021c3dc4a31886228da480c07313f1230e15486d88f7f2c642da470388b60ce2043ca39010d048e23084631185021e0918287010e1eea091c123051a0a1c31d87bf096a1edc3d687b50b2628c41df85fc8a1711842318702867314a45824125896a142a091c44f028e0ce44808ae7083611cc2228b6f06960fcc0098009059a2fd41438b91024a048c1938b0302cd2406227814715ce11144638b328673113c0a3833908622a44573890115820cf45b04a9181b601cc0b44339889e051c54885a9050e2dfc5608ae706720cf4463841b052a2bb45ec8c0100562ee40cf4a9195220ce60a38ac115ce0ce4463847c98870b8c5324b839706142253cc04714f130161f883f3072611ea600c1651713059c01580f4953b099c5c44087850e300445f8086883f024423e4087953a051c227808715ce231c14a8445071e0d2c23e800917ea03d420f85a48eff0ac43bf4c0386060b42600cc01050e1efa600cc01050e1eda600cc01050e1ee2600c8bf18020a1c6014c01810e0a1c3d98c010f8228dc48683f905a6301261ec38f069930c60e784cc985f0e141a64c2b86620b4c1bb46158c2a181424f4c2588c63042611cbf5005e05a2607c53915a5301e2dc8a9096a30b941bb4a9d8f861ee460188bf180e2b9c22f87bf0f621f041cd8b511539301e0a3844f180d302e1c7834a980f243417682dd05260a5450c834b0889300e60187b69673288c59c8c2498071f0c45f80870f721efc3d98407180a0b4c4868c02980b127c3d8860106663162601c7c118032a543d84bfd8616138a5fdc30b09cd2fd60b28169015201f23b2c2ab05621d925ecc90116c10e261c4833906ed2cce1c7847c906705945958132810f0ba404348058dc60aa4400408788b2021c599814707a21114463838f082211f230bc4e709c607cc2a940878c2e1164043463b88c61184419461788b203fc5ed80df01d6243431d861701d2035c14984cd03b62f6400b88050f8213cc5fa48058c2e2f744024bd98082011c045809717b12fd636e830509ce138c16881f318392fb615986d897bb2fb436c84051069201630b880516ea19645018bdd17ca297c41e4bed881a100436b4bdb88b20f5a5ecc3b906512eb60bc816496f713fc27b885e8c2f219442588210666185a31dc90d0c752dae595812e900b210441a884f10a620144284b618526300a57fc19f02cd0fd6450834d07ea0fda576c16502d202a40cf4a6994d20dea570c38506a12b260e884cc95430b341a54a9d8a7224a254ac33316ed0bfe231840105fe24a2532c45901be109c1ec4a1f8a76287a530c4250b49289629684c8944714ec279855c918f02640c38a22917f14b461148438a5a283a31dc52d0bb7116c54a44dd88c610045024439827610e2214c3bf117d0bce29c85090afe16ca03cc4310b49003e2598a170c5218bc50186330cc2304426e83dd18490036179800d001e0d341c28391085214ac03c8c3110c901e6006800f05e60d3c16680790e7611641eb80df187510a600687be8757042c1fb400f85e6003403c800f10ca0a345de42f380f22ccc006873a80ff11841d5400f801e16e42948457141e)))) (q (q (ReplayFast.packedGroup 6 0x802353c6a7122204644b046a782421a9a2f0c5510449119e23385e099b71bc437a4c8b889e322a66cc3bf1705335e22d837699530e5465484e1002a0c4266ac8a711dd334e01a82f699a300cc07b4ccf8a821392519c18f095110de1de8a33086d33360bd819e8d2b147c64e85450ae9187e30f869498e311540c98c709997108453b4cc98b361ae25c1c333170610da614c5bd1851331e2988a0e998b07d41114cc38892111265fc28d189132ce29684ca995b071c3854c9981a6040420a813492fb004c560897d087d2db61be837905a60cc45b64c2d846627ec1288c21815601ea60ac1c704992fa625385ad0ae52f4e20e8af297670b545be4ba38e1e0e6c37c4b9390620b54410465384ea194a2f9c5f50be52d6e101821a96a7099c1114b3784e207c411148ed91da15ca576c54919692a862928516950b2bf45e64a598e1e0aac3764a178a5e075426548f3839614bc26548ed872e32ca469c5ad02cd1e9608383f28f43118449443e78b220f9c2da4023804632b23cfc02d16051ad61df8b528d63150428a44f78d6a0aac35844f591a61c541ff88ba89e313d427887a30f5613b43d344f589ea13dc3d084f30f3d13de27784f90f4913d627b84fd09fe23b2278c4f111e613d447744f189e213ec47b49f7836208e24d9c421174526061c28aa092fb06040a74947863e0c84258401b804e078400d81da927b24f426c8997097a272249ec993097a268a482c6d908c61b5a2f6c1a3004e023c526450195da05dc0b240c98192326207ac02501e9135e057819e871b0e34167831085f7135c5c985ed0be21402026c4d9009a0bea3f3c34115811f86061810e8fbf041c09b47dd81ca0a623edc035150a078a3e3c03503c51aae3d886ab0fbe1f1c2dd87dd0b4a106c1fc8b1b0fb51f1e35585a30fbd1ab60e785a30b52132a355c2850f8d1aa602d8cbc8d4b0c3c27343c787760ff45f883c68c37039421383d48bfb17f42da446788ce1b2c20386c68bc31f8c3f384090d99119e206840b0fc1018623380610bc2186a007c4f3001d1a8e29a8a3e8d3f2fa4314469b868e10fa345c92714b2285a340ca01043919ee2168704847b305428440ad86ce02b211ac2350456021a0d1c215034e07ea0b7c5150479025e2898bb2812b1494610401b8a5e1322001c003012a01141558689051a30b2001c01b012e1aa40b7800b0006109421880f482df025c354801b0d3e10c433d40978d1e19f423184888037025c049847d0cfa010c020816f026a006c0d186810cfe1a4c2444681880624120d1c043008204d434f867a8037010c0208135003619ec20689048037010c0208135008e011420089050d261aac4fb89b312fa251c352801a82df025c049847d0cfa002c00181a301ee03d434584630d56122434d804312fa01144d98115008204dc105829d02b205744c0893d014200640b741a38d16068c3518097012611f435584890cfa010c347840112fa1a0406f86ac834719f404b809308fa112c22081a309121a2c34784010d0205644c641a38cfa118c345403d8706068c01e49af91fe021a060c45916b502f606080bd078d1ab608c86768d4b136c5e946a38cfa118c23086a28d27118c33d469188c61a42346c44b087d19f633e86ad05561a3233ec67d0bee1a4c244845f166e1a946618047008a0f8c1ef80fd197e26ba661c68d053a19f259bc41b166d19f6244845f012a024c0238043198619f42fb8cc50862021435282c307ba25ba662c5f7012a024c0238043058625aa661c5f705521a4a2e2c5c50b3d330603d8252997f10c433e4acd8a4a2b32346c68d050a1a4a350c2e909911a6e1ed869b0d420fec3564ca989c22bd2652c28503c1327e28f8ca4927f01dc49f4c7b889e31ea545c45715152f562988bd489a314bc2684b718a462dc258bc449195120962278c9e8af714bc412420f88960f420dcc0c30af5013610781b8807b136c026803c946b009c51a448389062c5c2da4cbd861610741964cbb84ea071c1124cb98c56131265bc4c903822a2265ac0b714b532ce12e8b449593016c083841d0269182e148828f0c16314c5448ac9170919ae3358b749963026404d855289d7145c04084ea995f09c42a48576995b029c03e4abb889e2aea402c6cf10092dae5b5816298f3161c63c4c83830e0b0255dcc81088a2aec0c0809e98ef0bd464148db8a821524120417582ea055a455c16b02ce031459a42f185e222ac46d426f84a2094c13782408d731ae463b4cab83b2245a30ac61516d132a62348440994f0ccc25b42e185c20f5a652c5410a2d328e0ab81668c470e843114ca181ba067a64fc1450881327612b825d0a2d326e12b8238993305f408640678132019a485c1a9047d2416482811d022e242a64bc17d0192042a561c01115853256166801698cb02346324c798b2231e2649c0dd02692cce5998444992309a42ab4c8f8a4e0dcc28d81a91909323619e83769433113c0a28a191816111250cc44f190211041a581451431322e0a0844097832f041a64b1396260f2a644c2cb122d0fa61f4812e990f149c11f8373190b146c2a2823899070b8448b4b85851e2e121b8c02f06e1319e0c28136970b0a4400b4af584ce07f2462c0990aad22ae23188c48d8322ac360491785160a2400b40d788b2005c06b83d2922b115457a48b580ee) (ReplayFast.packedGroup 6 0xaac153879a81071e0c15888828037085400d8083034e07ec3a2401b8346069c10a81fb0036009c02084e3060a245a0d1c1a7042a07ec00d8267050a068a3a2c28500351c7e07183d48ad7162c2b5471b94ce093a278c19308aa059226dc4db11120ac43c444db85560a9c3d142a185420a9c158874485431c6c155871e842724b44bb892f06b625ea0d0c531034107ee10a8027034e01040fd8ca509b507ee1098215063e009c0d3804103f6339c0418af50aee01e46a984f083f7009c02081fb1aa60a823ccc3fd080e1e62150c027042a26040fdc315034e08544e281fa8423084415049c584ce138a109c2151a56084c52289c49a57085401381a70082329665284c71a55354e16e8b849aa312c40bd84a69a9f0ecc192437586ea29ba6a6c28d0e55352e67683911599352629282310a2d351e12382249207046408b8902823b250c08e89089a8b01641124d43846619322e4c1c7053107ae0f585c900d1350623288348deb0a744c943ff9a820ffc37a83fd0dd10ffe1ff840b110535063738873080a21e25cacb9502c534fe16c8c8c972b2e540be4b058b5a16a45824bbf8a5e2efa2ecc2d50bb2235a1eec3dd07be25aa2ebc3790bae0dda534c0770a6229a269ec1ed044134ee2138a3c9a730fe4099458f8b1e11842da4d37993a3032302c6051451158e1cd85629a6310740838133018e34c269ac2e5148d33ee67d84151a46038c16583d08bc3041c2f04d3387220d2207bc013001203da698c10702661f7c01280f6974f2e9c4084bbf8af62efa697c1bd0392005a696c2b30da92d265018b489a570a445df48bd91d6102445e4d298d5e0acc39f4d278e622082692c2b30dc11dce3b982af0db53226622885a943306c45338a6b09c9053e0a7844481c7034c071801686c3112c1b0483b991220ea4bec33d12f90bf60bd82fc8023004450c4d0d884228f23fec4270ff922b61da88ac83d70dfc0f54ce784b2343205cc0b919cd04a60bb81289a4710543d24d1b84b62942056c3850159025e1c88096948f148426446b18a3e1ac20bec17d148d28d60208a34990b147c642426f8a5609ba50cc00514312c4622c8b10991b113464646bb8bde1aea53ec45314f90e262268388987730fc4254c0984b22d12077c0ef01e600cc1074b51808605f45034255887a257209ec255027914b6229852d074e2d425ffc5bd18112ace559866c8dbf0b542038a8487cf0f9c36f4af788b2037c2138af696af0e642b1482d89660fec2768c3511ad0f9e1f38a61105926be22789ae8907118c2414aab8a562aaa4b1c11712c520ee6638086891714c415c848b16c11ee629d87b887cf0f9c51c883a91ef0edc432c32f0cca0cb2427cbff0cb10f9e1f38b1d109d17ee2fd865e8ffb038c17583d48857139c27182670b750f9e1f385e910c90f9e61d842d0b360f9c41d877705561ff4083805b1a3604da1f3cd1b11ee20b41fe83bb0b361ddc1f380fb16ad0f9e215845f07cd23de68d88f701be1cea690c2db07a123de211859b11ee04e268fc0df027121762168138901b108c51545bb872e154a215c42b0b761b7e43282ab0ffa0a34406442b8856219442e8c3a885710ac36f4d1d8b6628742b046df90ba1b7c15985a110c90d861078361087d217642e842d0956346e0c9873a91f314c42d748f780b61dda47ac05b061632f430b88638716138a42ec4550e7517b62f685390a7621722f6cbe110c514fe2f688f70a7e23e22f6c5390a7623d21bdc44d0a5a0cf416f837a89b708542f6413d8706136c09e447588ea322a68cc44f028e2fd268bc5ab0b452436172890c982714e46098b7c9a2b146c28a8d1384c615523dcc7b90ab923b6476857c9a230fcc0618aa49a1f12cc46b4c898a46283a608c0dd02712cf629084ce8e33117c608456b8802282a1fdc3fb0e31159e2b585670b5d248e148828f15122432084c3f107de042459e4047808e32220a7c14f02aa060421f492192460d5c4904977925a25da686c21703f9342e24e8a11064d34260b3802b02c9341e018802d02d1341622880e507a533e60ea8cf898ef07542d68c77099d340e2de8b0a9a0307d43c88107051a0fc41f98a410726061c187809f170a096c02888cd04352a0620e8a8099ff147c292827e99fb11b464549258a46249260dc015047208fc1318b9c97731494119825096870e6c2ae4b19883a2ee2504c5290b7a2822121c52b0392090a2a1c5450a85235e16a84be919b00c40138134915b065c257469d8d3a2334205840d11590116022826718350e3e1c78b42919b1a7446b88cc83430e9c0d048d78d3a102445948c19182118c46b48d98246236237dc6fb0e1e1c041fd87088dfb06040ab46fb8df62c6437e46fb880e1bea324c4ed0966157432484be99f710541e94cf98a5e133a67bc2d3066224fa67ac4fd0f3133ce1fe871899e30594595805b025d33be00280d517e933b629282330a3533ae1a08aa2916b14c445a4ce98b5605aa673c25d0ada09fa1b3c367160600245da4ce58a9e15541c8851a825304a40864ce38612138a32fc37f0cbd06be0d782a30405296e05c8a5a99c3144c535400b8026002c0028b6094b7097452d4cdf89c20c461ca831094eb010453a4981834e32921b0c36113013376036816a92c31b4c1598820922314ac13a8c148bc310745ab42018bc2)) (q (ReplayFast.packedGroup 6 0x45407784d30b360a6c2c381850a6a151c2a08ca9175a0a340b6845900ce1e5c5788817178e0eec4948c690cde19c417f86510c0618340f48907017a00ea033c08d0b7a10b46388d51064a0cb42d68375003629cc137806688b3166c1cc83b3102e0bfc5e3418599c603bc3078921177e096c0fb81f90c822eb4046817b030206142bb827b0ae616ac6a681651a1203445278016830b19043078921177e096c0fc8bad02f6061433484e284b719043078921177e2c3c5ed818704b615245d6425b8c822f6c0c384590c1e2c3c4908bbf0aee096c5d64bdb8c1e2c3c3208921177e13942a48c7d175b11f423f809f0b7a10b40cb8bac88b3183c1d984588c830a143204afb80360ca2457c3a5076e027a320c60f01de24845df88af0b0e166c40b8afb0c822f1c3dfc4630f7d2bee1cc83b309062f1a45bcafb0cdd19062de842d0c8122be1fc87970b7a0ecc320c6410a8e2fa222cc0ef12422efc2cd8bc715e2116440b479797b61e5427e88af116d1e563ca84010f2d19a618c866897b7311c1fe840719e919062de83b3085a22b45f48a330c812a9e2cd82850d71248614283ec81b303b406c45998322036c09743ed81de3322151c3ed09c20a8c1f943ed87da061c2cc43ed854a0fb427343ad8b7a14a41d68bff11da2bb23d1c5ad0b5615d2077cb1101dd19062a4809e81df183c49081f507660a146578aa7161e19041fc87a301de2d1e5a386d5080a208a5a3c3fd08161b5a320c60f12422d0c14287210c1e0a144908b4303ea2a9c66782b30db619043684b4384ea07ea3d1c4550d3629da077c3b30b7a1e8c34e80ef15192c3e2a3830909d12a9e1d98caf085a2d0c02d876f198a0c2413c86f5154e04da490c921161e0acc5a382850d5d2d1e629828507ca1b525a2c3310d192c3e1428b0e968707d460c82a509ca0e540818549013e281c02b8cc4924324843074b0f8c1e24840fa82b30dae116436c492198a607d402d8291166e3314110827912422c3c5a182750e412d0e1468d1b0582040c5a2812e961f07d460c82a506122c3a420c41100b6348c5168ae319321ff43ef83070606005c1ac884103da088a56dc30307e50efe0c98d1e82ab03140aa42f9877e119417c460f9686183c1428c7e8c1f2f6c5a344598776118c20082f887cb116449682eb15b50be62c384e709ca0be429a83e50c1e24a25edcbdb050a2d0c27c8d2497b72d0c27c828d00b607d4110829118a624844074a4b882e041c02d87df032e063c5ed81f1054a0a34525822297b7105c34b809f179b0c1c3b74bc9882e016c0c987de977f041c54040d981b2005a5d6c449096212ac2368696970b0b6c0714b6198ca22b2077c4211602031c0774b5784ba13925a3c59b050a2c925a2c0db12592d0e142828d10112c5e27284e70612154a588c1f517f52c3e081809e961714e45a14b09861e0fba1f4c28b07d12bd62118d04881f103c5874aed8b7a0eb422984b095ab0d1c28a43e988aa064c55f8b9b14121e7c01183e909592aae03b845b02cd285658b846915720fc2325c5390c9510e622d843891fb11540c9816502fa04ca38dc189013d19e62a5854d013d06c60d8823e8bef2aac22c85f686b3023c50a40a5814a00e21aac225044610ec38d41998122026c0cc42138426046433c835906aa0d6c47e46838d0605a2568cb5712252aee09c81350316044a280c0c90a012ace04685f8953b325c28045cf82fe2eb2001c0030b9d2a260018bc88e3f000c38f4a7b800633ea538c0031811296e0018d2e81c7000c0714a4580062efa476c00311d9122e001848a940f000c62849f7800631da491c00312450e3e001838e8213000c08449e1800634022a1c0030a8527160018a5a9377000c5764981800632d24bdc003196d0646001819092ef000c55d496580063252497c0031955035e00180d6922f000c48b43af80060eba496c003170924860018c5691f7000c5b0488380062c42424c003151121060018b448deb000c5a346df800629c234dc00315a91a660018a7a813f000c04f46978006281a00bc003002d110e19987f082a7054c221469389f231ca313c0dd164d15fe16a86df0afe160431384be8d232b1c5e6443980ee24fc0b4833108711a3e298807704a11a261998b088d0f3274055827e8d0b000c34d80168d0705d40b5467f87c607aa05ac0b504ae0a0233ec0cb021919e649088fa8cef1bd44b245f79616021a1ebc44b07ad12261698328834701f40b14093834625c2045c0770a62094a020c52f1091000e020800305560ac42fb86890d0a1a0c65686868007000c3478003050e1a62020c0030082022c15982850d1d022e0018041050a19da021c0eb17b5010602082ab056619e2020c697055219fa001c5f70bd228e433e84890d22000c1548692800728e400180930116010c020843119262aca001c5e91472000a3d1c45115a11e6e22884a68f130ff44834745834625ba37dc4b309da12fa34ec451199517ae11982bb051a061c2f58acc8cbf139c54e84e28c77145428d826313ed17ee1308bf68be70ba421285a10b560f422efc9f513c2141c4dd43e1883228ca1efca6704990b5e31d8d4110810b1e0b1808702ad007e1ad801f058e197c2f982d6807700ec2fd85de83f714ac53941a78d3a1bea0d1c1a307c60f7c4ea41a393ae0f844f540838106) (q (ReplayFast.packedGroup 6 0x34fc24543598c1e17340a4805b09120d641aac1c911f505262e6860f0292016c13a852b06a90d662e6821f84ea24c20a4c5cd0c1e016c65d84fd0c1e0ea41ac8caf013e167402d85cd0a5609d410f81b30752009465d814906d512261d4866886d715dc2cd8bd7189e2ef461f82231522138424441498b9a194c13a83a90aee2104295805b043e16ac4be8a5b02920dac1948cdf0445087e1ef821e908309d42958253049e06f446d43598b9a183c02d8cbb09fa016c65d8b430d520c2c1d48b1912f233441ac4007800e06f4660480b831e12ba100c201044515b6155877c89a316242b6441f804a13420e2c1c5083e004c49748078dda102c43a47a1918211844644643883a190a379c05b01ba1bcc5b547998a520ea416c8cd7191a228419446f1804a0aac15986f08f2f2e2c59d44fd804a13f2268c59b09a113f65eb84ef0ff5134626d802509de13f4268479580861e2e17582db122d1de606086ce8ecf039c0e689168ebf322c457471d88ea20941d54699820a2a022e6c0250b9a0a1c34c469d804a17ba2e6c5cd0d3a31c41f946ff80b63042379c0dd17a51b061458aa481cf0a6407389168d3b173404380250d330aac3e2466985b20c14194466586162a0a2e6c5cd0c830a1c392460f804a18362cd82a08c170a64144865f060a03622e6c02517891666213820e8adb162c2c6887e89a30aac3c5437586ea0932265c547013d132629a87a0898f117c5a2445985561bca224c1cf0e150fce01286ce87d3060423e43b1839e32ca0a7c449029d05260a48ac0870f03741f4870a862f0a1c189ca1912210be615986ee85d300945eb42c9804a1d9215fc02302d50a6e048827e84fb2fac10f41fd84ba088a0fcc2df1449076e1398057044904a616481fc81df00b4018816a81771d7c27f87d6804b009405d80ef05d21344618860b025213cc3de4129804a02ec07782e918620ec469282e9084e286a077c0ef0252076c279802501de02ec02481cf11e61ef20edc02501de02ec02481cf11e607e2077c3b103b603bc13e84f3050a20aa13ec285105d03be01280bb03b609f427980ef0b0e0a141f3883907fa1ef426882d3120e31bc300427d804a0ec405d81db04fa03bc14283e7107a2f841fe87c109a20b4c4838b490c0109f6142885e8253009405d8521148e07d427382cb052204a20edc0bb0c160092077c025017603bc1d88b1103b6073c69284f30db907e61d887c081df041c05d802501de074420e81c187e60c0c49640ef8176292c02d822103e203ba094c4cb0382074400b40bb850a0ac41d8829b1992076c012827d0a5e0afc49681db0062009413e84c7025202ec216852f117e0cbc29082bf176a0e8c1da8bbf119a04e42b8819303f20a3455c8cc30b3a205c17c871c84fb076c01284c905ba00d449640bb850a0ec405d8b7b04f90a6e3ba84f30ef109f6146876683fb07f412c824c83b7076c266802483b7116401241d9811e02741dc40bb8762009418980bb05d2291c266827d03b602ec01282e9099a0c4c1948305125a0764664827d85d204a4213832e8177009422c80ba83ef1e643ca40bb804a0ec418983170b36291c26680bb08660cbc0edc027149a006c59784e48177009405d8129899a014c00d829b09cd02ee0128a47076202ec2728b1704ba0a14146820d0ecd02ee01284cd03ee1324297831306520a140ed802d158607e4184832f07620c5c1c381030252027c13e80ba870f0c4c1948025099214bc26681f7050a076c0fc83090b321c8218bc30b09ce07dc18b829110910c5e57d84cc8627009412b8025070e0ec445f856d0a420ee40478b2f016e02cc58b84e3062e0c4c2668aa7050a173409c4387870e218a2b6c4c908b30bb416e892c84af0a44522423b8476095c5e5441f90921322202cbd1120d0fb6188857286b30edc18f831d027204d41ac85708763248c0124389981600321bac43b049d0d8658986c085ff0e2423e42a387620e8404f427b84f622c420286fe84f7102c1fe870684b70ecc2de842d0ede2b943328393072a2fa20f4c42716022e14107416f84ea27ea012c28d004a0a1440440d785b6035a0b6cc350985009614684ef004a03ce142880a81df016c0838841083a2b243ef8285052231541f98699060e2b940c88cd081a714ac36f857c817b211c46a406782de1462008c80701e6113c0088141171100ee046841e8053147c2a08572804b0a1401d83ed084e183c07780bd00ce00942a4825b09ce07dc0b68028804b109c27281f903ee05b42bb81e9011a05ec0c0827b0d3a15cc23b85ab088a083c580802501a507a60fc81f703d205b621383b3115e11dc0c0844b088a083c58087fd01a7034c4b2406780760fb4213860f00ce05b412d802882db150421383a90ad215942b683611782096c151816d12590a8e213805305d60caa12dc3050ffa24b2033c03b07da109c077860f09ca07e4033808d04b615dc13d85730b560094271829b860a24b212dc4e30c1e03bc1f6803b00ce040c27281f7084e0c1418c80e30269019e272806703d315dc27181f703f20c1418480e30dbe29b453a892d03ba0bac01b406780ce22ba014c3250052061616d892c82db0b6c168402585d60cbc01283d8817b10446268bfd0a920a8a01dc2850075019e0fc84e48077096c0fb81f90c82117c3078921177e) (ReplayFast.packedGroup 6 0xc5c1fc85f7050e1c943ea8449050a037438587d10f8a0a2c0d981cd096a16345158b550f9a18a431c83c30782016c37f89591576062c0238cbd09c626ec47a45f787f2071c65682870fba1d241fe805b12621d2c1858cbd0cca271427143178b9a001c18b82870e4a1f5422482850e161f443e281b30b1a282a27ec58714150c5e2e688f3038e32b414383170b921f743a4874f0ea2038434987470a62245c02d84fd05b20c1450c832905a202b412845cd850e0a14155854985661b922a3c0eb136913fe3c58aee89fb016c216830505b20caa279c1f304da086a270c25309c20942274c68f011613861368240895709b410e43f380660bda1d1c69b02c90cde0e68b4a817702ec57743138716185a174c2ab07fd089e1558312825b0cdc30b40bb85b603644d94011985e0c92003c12d002200942cd8227025a001c05d87c109fe1d7205dc007025a0a1c05d4227942e1cca096c007004a0ba43ff82e9025a0044003802509e60fcc3fd88bf11e61ebc2458455085a064c113836b01a225ec2d48b0509560ed41d188c716e6051c23f43f385d20fca245c0870f5d0ba61418011800e0044143800705d20094155886c85d30ba414384f9004a0aac435443985a610e2215ccb10b760eaa206c1910de50d2e20b834a87bf10b40c986fe87b3107457280470edd0f5620e839d17990f4e2d4824c844f089c185842b0cf50dae02d819310b90d6616c876685070a24145884918610926124828285930c14195412d859204b4479872085d313e4174434b88d23132189c807080e103437342c390560ff441c427d885a2bca113cbfd17f6099c0714151880e0ff441a410186162c6462e82d905ce005c0808a80818704e40618136825b001c00840e38716154a008c0250b362eec27c8bd6800f00440718795004a1734008800701c60f7c13a891102a20ea40968a8a81c7038c164421f88220f52071c5cd043e001e2e68011000e038c11381d30d3a245c16d861a844f00943054215857a066c0c4412585d600c41ec40e38592001e2e68007122228641438007800e00440128a3d084e1b3a003c5cd024a0c4c2e6800704ea0494295857d0b56004401280e304f90496143802500221de414385cd04ea001c295857d0b5600440128bef01c706f4367800b884e038c1e940078b9a001c1898011004a1de400385cd076e0044005843b0249038e2138d2101c504961db82750a5621041ba87a314ce13a45e18ace801709d4295827c800f17345a18011000e01bc2fb8569149e23ea003c5cd076e09d4008852b000e01ac0058a5b060a0b6c1688c2f03d222a41eb406b84ea122a008c5cd00d600441d48bdf024a107c1d488b504ea2d9c096c5770c4629fa092c01100d617341d4891305ce0b6409289170591049603b8275011615dc52d800b10810046092821500220f7c2e641258b9a00440358125025a08562e681250022060e13a81c71222299c10e412d825a074c0128149922e0c1432f412d8b9a0094144865f04de0c140388916824b0a1c00840d38062058a008c2c90b9a01ac295827500de23cc008808f011a02441db806d00b22cec0698253049e16ac0de8241171623ec2448013057204b2008c4fd0b9a09d409285770a5615f42d5806b00de2d0c2cd8caf0a8e027c008827d02920dac1fc848900b608540d386a505ee2f620a4c141088a322c5b7834b059a05ec009832900b63002008c5cd04ea0494035806f168600942cd801103060fe4244805b034e0c2c0058aa4802301ac2e682750aee151c657809f027e14ac2be85ab15ce05240bd8b6f06960b340b2832900b600420c1c36b004a24c43674125824a13f20a4c44f02960522092c59d0b9a14ac13a812504fa0e94113809f0a9207cc0c18222844f00942e6859b0a5609d4035827d03660264113844f0ebe05040bd8165019e2f5c6278731174a2ef2113c5cd0a5609d4012827d03660d620c1c319003613a2092c3a5024a052604f854903e61392092c5cd00d601bc0928183030e05e4006802511f60c14168831f063a04dc367412580d604fc2e68b43074a01bc13a852b004a0aec47d8227060a138c29a8569135e0d34168831f1a8e0494129406f80e2090a035c5cd0a5605240468091076e09dc06985770b560b0c035806f04a6093c1be81a914d60b6447d42c38c1e0524048808f0b9a0edc13b85770aae0c5c1614489865a0cbc18282f685871cac0a480910b9a0edc04680d304ee07ec04785770aae23cc1f986a908fa009429a82c30b560034244822709c204960d9812489c305242e68277091714ac5f7448985760a544a043df942e107a0a4c60f004a05242e683a504ea15dc2a383df04ea24440e3868087bf0e942e682750aee151c10fc8f309f905262e6860f11e605220a8c2750a56087c48841498c1e05240a8427d87be08720a8c1510de1087e50081c704f905462e6815106260fca0a8c28707e505262e6860f00b632ec27e85cd0a56183c13a815106ea089c02d8cbb004a087c0d981490a6a04962cd8bd7189e1cc45de8b070249052610f85cd0c1e0524295827502a20dd4115809f00b632ec3d18a4f0b3a0d2c0a5836b836600941acc59b17ae313c3988bbd172230fa10fc5cd043e183a0a5c14b088905462e681490c1e09d429583a90aee0d64648855714fe002c04c82bb02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3941788989139a266c25e875484e30a24110822504e21e2c06c82c904050f363c583cd00b20a1c07685cd0fc2066c15e820f02aa11dc10a83cf07a216b4107847705121d0c0f980d9060a293c18b80e306490f3e23b819b057a087413f825d09ca1d0a1e6c19b01da0a1c15e82890f1603642e6820f0dd611dc285898684970a2414382990842109420883cf079a1f84320824b04ea14ac488821d17de0364533833f1515092e618819b07f20a1c15e85bf0b5e23e429280e509061cd44c48abd06361c2453380b104951c2607284e70e9d120e38b870f0e122e8c55b84828e9f1d5c49e874b8552222200fc4bd003d141e4ee89b90a0e27ba268c17709a1084e1098752824304844b781191235048608d812112111b3607286cc8e87262403f89868dd71a9c3f086551a220264046830f0dd51cd64af8119121d1ca614386a9922e306c35446ef8e220aac37747238a3e321428a47138132023413f46f988ee142c4f546eb84fe2d6a372c7090e1e1c0438887150df220b438b46a98c46245a189c305149e0c4c196407f80fe048a17ac23905e9053e1a3814e8d13105c2e64627830e1cd2311c33f154507960f288ea8bef226c56e889883cb22e444e88e503ca239a2ecc879110a2b7444345c596661102204c71511761024473456d917a1c5a1e3c475078e25da2a4c8df145222ea05ec3b9091101fe05e87a109da01fa05ec7a109da02f2297c38d059a0d141dc832480230e34008452d860a085a275c38b1699039e07381d3122d11ee00482d107ee290c23d844f067a2fd2023c033008d1346145810a87eb055c469434f87ea004c1a744238d4a245a1f0c54109d50f1e1a1809e87871c24232870c842f085c27343c1867e245a1b3c6e908ca1baa18bc67903e614541a2809e85eb339428b426384c608e214ec9a7053a25ba078c013001203c2170ca9b053100ce01980350531048e09182e085df22cc07e887885c3232c23288d884ef1c4c44580fd11a109be1e0829883cb13b425985d882fb18ac0f28b7d18561fc2072c0e505561d0c098c2ab026209dc2a482f502f904c607282ab0a920b8413b817d04de04c2170c0e5055609dc2a4800711020bbc43b83c7019e188a13bc2ab01ca15240be82e104df32b4158878c82fb2ef4072c2ab01ca21b413b40e58a9209bc072817d04ee1b94098819301ba27e41b3845502ca14b41d383e10cf60954009828702ad09de15587ad05561ca4072854904de05f429787fe84df0aac1e18723062e285c0be407b84ee01ec13743c3862e05f4072854908aa189a18bc0e505561524003856c85df28b4211417d81ca152418b817d05560f0c07282ab0a920bbc098872287870bd4268431782fa0aac2a4831705de1f2218bc2ab02fa0c5c0728549000e0f0a2c0c3b315c90f0e1e184d185de1c8a1e1c19308aa0374385816503662cac69c8a0a85eb0bd45f287c482fb0f0c2cd8c4f01ca0aac2a4800709a21cc42b680e50a92114c5eb82ab000e166c394880902fa14c403b8807177515b63f9858b0b8a1ca2268cbd70b360b545d986310e52182467987f318e21d3c5dd8689187d0f0e072854915ea0aac1e14457874e31aa1e1c7790e51039615582e101ca0aac2a482ef856221b4656856c85c317dc39140e589a2166c0728c4f0e961ccc5eb86a90556152400383c30cb6167c5c085810b161fec40e87f305a62d62072c6a9055615243fc82ef08ae039424580df127e244c17083d715c11fe635482ab0b3608a443184010ff1218e35482ab000e0f0c32d859f0b161fe654b87f28787079431587f9091612d45be8b5505a606cc1e187288d53218c15585490d5221b437285f68d53218c268c6a909150c5e2c5859b01060c5c26846a98b361aa2072c72301ca1ca2431c2ab10c621ac436c2870e8121ae2a482ab10c617dc65682b10adb0a1c2b6486385561ca400387790b3608a43988bd709ea313a42fc62b0c0612fc2c183c890bb0ff4348484787762b5a21cca29093e033c21c484187522b923ccc05b0f3120ce1698ad090132f943d74807874e2db2354c8f30e6505f620c86a8826310640c9845501ba2afc0b2802302620d9c143817c86cf1064558846906ce1c123ffc1930b361ccc5e980d112f51d7e1cc867a8d1314e4344474f98e231b455884691012203c198867b096a14e41cc823c8e97166c1148407189d1b960ea870a8cbf1cbc348872c8c4f064c06e81651656197a17ac1930c4d039607282f48d53064c576415182a2208c20088268d3b0e3419342f593ee33e417082f48cd3016c65d4665812223da2e2c59b0c461de40678c4f07fa0eec2e2465f81ba11540c9816502d610b450b8131004614b41d384af0c7310f40c08a548c4711540c9842d1065108e22a819301be108c419460f87522f7a05ac08b016a1a3a305c95d001917ee4898965116909de295808f04ee2fdc12645498d9e0aac14385488bef021c3e24061945201822e6c6c10606245a12cc2590405068e457857c8223044459587e1011a05dc0d142f585ea245a245c48b0e410e1e14283868aff09645ab43bf88460efa27ac4070afd11c62278af887c311c41f042fd816e0bf20b8c2b50bf501860b8806085f71494616427b84f613d2104c20905f516363fd88608a1f24bc07343c38d1e143c49f43c180662a6a18bc0070b9a) (ReplayFast.packedGroup 6 0xb4414182d306421b343f1814f012e0a5c481811d01fb13440858ab31729025e29a8299044a033c2b383cb089e181c3ea87cb0fca18fc2214063808a018c168832100d701ac13381fc80d7155414d820080c7004c15e80450032134c3ca84330d4a0f6c16881f3064210ac282863b0b5a01ac14b8c23153a0fdc0c08657086a018c48186c480c725b4031896a80d7004c15e82250e26284c08587350d89011600c806b195a1d9c16680090722016c04b80fd06522c0c05c83b70de6088c0c5804481fb0b341c8855503b20ca204bc05b195a139c19481f316061032035c0970b4a025c03585c9038e00643b3801519c20b340218391057a106c3f080fd0b4616a4128824d00da05740ad826d0e35025e03580190ece005467089110b92071c1c880970b7e069429286170a9d069612881610b5d01ae00c8767002a0b34021800907220af403586c10222169414181a7034a02e40da85650ad216bc227834d0a8a1504101829d043a0a5c4e38cdb12de045c4a941b58772016419541a580321d9c1668324817b144c11f406b80321d9c1668043001202f452180fd00d60c8c58182fd0172089414b816281fb0e44219847d08ee03e41a38cb080d702f452180190ece0fe41668043002a0f6c141841b01fa0ca402c8023034a01ac227847515fd01ae52182bd187a195c2a2817b0406058c14b81b500d506962a08caf078e0d3a07ec3910a6a03f4521845f059a0cc42738617065207cc1a3805900460e3c0b180cf0d8a16dc33a86250fae1f143e785c1055a17da07ec5550a9e02641a38656817b00643b382cd008600241c880bd160602e407e83f708660c8c07c85a3044a0ee414b80b719d103f62688b95052e0c8c11240bd87f200643b382cd0086004c1c880bd086603e419485a300b2008c2d580fd0aaa153c04c8347033e328a07ec0190ece0b3419480090222010c19884e70c2e14b400d83470532033c0d2820f037e03f43e241bf855221f44398add10f5069615e8966832f0af44b989e713b2273c4f8867f127102f61fc80190ece0b34021800900260e44198853507b60fdc38e84d102160d34046851100fa2e540678297099e106c0d280bd14b205540cb41b58fa224f43e941a587c2028405e8a5901b2065e3808add0e1902f615982a90bb102ee2c982110b65028615e806b93ce27644e781eb1271013e02b8197026d00661438725142e02ec03c80bb066e013c00c891705b2115a00cc725038e01ac0278725038e0af405d8115040a016c216801901ca069402d83370626245a00cc0bb00b61c940e382890032084a03dc2cf0602345200cc0bb0e4a071c3ee85c9019e013c2168525066e245c14480a100b60a2c15e8931149e0c140ed8489184214d433c832b0732125400c869905a626242ce87490c320f2430385c30ac21d42027c725017619a405d83370e4a01ec29889170512071c15e8115040a16fc47c805b05b206d407280bd149e14fc4cf89d1123e008402741b585b20f04168830102a70c1468a40bd8a62153c535824d04a209b41b68a99061a0b4203dc0bb0e4a071c14482bd066e045410280bd01ca01ec02d8153034b14fc2a7899f123e0074027c04f0b9617940da8207034a26b450089bc82a702ec15e8725038e02f40728289066e01ec02d88f5126213cc0ed82211432308412885ad122e293c65885bb008a054c17887590e9a1d1c19989de817b1c940e3852517e602ec19b87250a4a245c2e480cf038e1f742df85af08ba0d1c28a80bd1a2a026c1cb8ab5088d02f602d85250a2a14d42a583051262076c1688b4d017a0b4c32183f90e920f2c55b8b630c0103c628f85411851038619b83c101c206fc078414f81ca224a050c9170026053a01cc587114e165c438401980b6134c10289351236028400c8917060a0cac4ea896500722772096c8a10259084e11282590441038614c80e10d5106be23b84bd00fe27320ccc2f1156e16d2078c5231546098c28a40bb850e02ec35940d981da1bba05dc0d9017617a439281c704de1724170802b0342015407882bd059206bc3f081210e6a0664250849309362abc2208349042506be20b86c102420c2c32a8099035e0882164c0d901761c940e3826f0b920b8401581a100aa03c45a180e50a4a0b243f083cd0d4e125419743cd81b21c942e48b430176071c13780f105c2015401581a101ca149416487e1057a1cd41b0c4a3093616ba164c4170d820c2c1838d15142a342a138c7170e2a1a2c388424b85520ffa065c0cb021d090e072854f0a7e27bc08d897484830d842d94215931e01fc4c6420f8d8e1b2c58a86c881b30a1c06c41558de228fa06cc0d902a9066e04c87130401055605d8299050e0a2413782e1005601543208243044a0884136820302aa28e43f086b3057a066c39a415589ee066c0aa832b0d4e0c2c3f04155850e10cc18584e3065214d41cc82b30eb634742c9874081db13e422c40d9838e1c9205dc0bb038e190205dc289049628f4138806b01761e2c1258271050e0a6407685cd0fc20b2451e8abd00b20a2410783d102aa11dc2d6821517de094406c826d14ea14b412083010a5e0b42164c19b0d4e1aca138c28901760a1c1258adf0b4a0a6407685cd079a09c402c878b0fc2083c1e8815508ee16b42d582150592150c34a88af0ae50b2623b819b057a)) (q (ReplayFast.packedGroup 6 0x84026403d8176022425e89c9007a268a05dc9d1097a267a059c9f513b2267401e89aa81470d3461e862d0e8500461668011064a0d0c1dc405f859a007403184e300d2008c3568039002a08fc0098a3900b6043c02c801900120af4191805f089e0d0c051801b04320a5c135816b15122fd2051c2bd00c61ab4166801d09c628e4009806900b6043c191805f06861f4405189d11392272c4e7855b09aa1faa051c023002a004c08782bd040a028c10e8203013211f40cb84bd1329028e162801519ce1c4c26b8989097a267c044c993132e19dc09e406986520e145a681d90401018e00c82cd00860cc401c8131003a0af46188a4f0a7e018c4e889f5038e33544cf84b7097a23c2031c1310b7e1fb429985af089e1f3c3ea8b770fc900e6004801d002600e428a85250a3a020400a8239013a02642d68019011e01f401f868508fa076464d82bd04460f6426b8982807f055c3418ca102cd00e600e801900c6138c51c803900b214bc00c801d00c6138c01c8347147211dc16680bb00260af4218810f0646017c0e385250a2e280410e8245007e01fc4f289f3133626a42ad81af0411017e23b82bd004600fc03f89d713ca27344f9893709aa156c1ad88a4807f11dc4fa89d913ce273c49c89f112e600fc1c1805f014601a43d0812302e6174429e808880730b3400a83290426071c01c4063859a0d1403183250656028605983b880c7006416680bb003a293c02185bf068e0cc41628015057a08141fc810b038e17246568525034a084c06784330b5e280419183db02c202840f285f700c6225a050c6f10141042e1fc8019059a02ec00e8a4f00860d141a383310026005401c832900b6008c2198111019e1a0c2d682f50132042c23d4111857a01140f285f7014a1f5c07dc7d1015b13b43e940a59272279c1ad89ce808b1bc402240638736274c4d28999007a27a2022cb750cb61f443e68ac70f9500e61a283470026005405681d907720bd404680b707e9007600c801d00d600e422d87670596018c07d8529141e15a41bb403980321d9c00c801d00d600541658a0d0086029408880f9002a29ac488813105960af4181830518620114178889308ee06644f887cd139a19bc25d861905aa00e432841118e46071c61940a5803a029407dc3050a9d02ee0e78b3c814b007400c806b072a02942928152814b007400a8a0d0012004c00c806b072a0c0c182807b008a038c25285ad00fa087414b868280d70b3c3b34063927e1d9c60d8622803b018c035801906b20072035c0d90031018e00e801900c61c0c00c8767003a018c19f8799003200743b3833f02620b34021833d002a3384031891100120e44198845b07620ea41948325029e0fe4219806b019e0a6454e801b08f6108c462406b8a6a1f9400982bd0bb201ac2ab809904ce195c0858b65179e12d428487cd0c0a18f2035c5d90d4a079c3f180bb086e03ec22f8a6280c700643b3833f067a04b42a7401d80c603e400e4045889e3204222839707d10076031807900c61ab402280190f2a036401982f712f2005400e81c7014a153c03583210b4e16a408840a5838e168c27385a904ce020431d829715322cbc65885bb0c5a17e464082c6803b018c51c86ad00321e5402282bd01b225e4087803305ee00541698205053216942d18321063a16a42d58213044208942698267024209cc09785530b7618b464087350a16279448e89df13ae266c00e80a4825f0fe40678535057a152c33c851b048a04bc0ac8b4f088a012c12085910b2621a2025c91d126e012c4b88119123904be0b3873502820604285891d009624da090c63b165e09fa088cd15013a0bd2071c08f0122155204bc62d02ea2d3c64040638032018c656809700b61bfc3b7818b01722d4c4c040978032018c65680450512025c391813108920fe4213841d029e1f8c4488ab7077603641698585096a1f5204bc01900c632b404b805b01c5025e00c8063195a01141fc805b084e107403584e703e603641698097026216ec4488c810fc622dc0cc40978032037465683370c76025c2d68b2b17e9025e035812f09ce07cc2a5819080c7025c0e3828900c609d448888db0d01018e00c80630a8e025c1458aa5034e071c15e804511e604444e18217094a2c8c3168c810429044619684eb0449025e00c80630a8e011404b802302220c7c23380ec8223006402280d881fb136466a40d985a21d9a04bc01900c6025c15e854706560cb401985690aca16bc22786c10222069c09086f8812f00640318547008a038c02a8023012e0c7c07e81b3039e006c17b815d034e1a9406c415d857a05740afc9dd13c627b444f893482bb006415e86a502220a743e240fd8032151c14c80d5154a069c076c2bd13ba278c49a83570d55025e04b832481c7011400c832b065a0dc41c580b903b20ee40718225134202dc28d85ad052e05aa06cc2270ada102434587d0812f0e2c0da4063857a011429a80190ece00540098063038e172456582d1086621241908213044213cc65d81e70b7e10ac29285af02be262404b886f017603ec14f87350e2e2e8c68e409781da036415682f880c70114031832105a1018e00c879508660af40228063012e004c00a821305a21c8c5c580fd0d9a0fdc666873481fb0a5c07e409780c6004c1fc82bd008a006435881310f2a) (q (ReplayFast.packedGroup 6 0xb4c37d401d85aa30dc46b40198a6a2de2009c07705b20682008cc670cd9000614380010026282400f81cf038e000400c8013070e007406584551a06073415e81310b7a17a41d98795007600440108bf5157e0a2c0ba86f70096006c01c84a7087a092c0764039857a012c190831b007a00fc01c87e8807f045c4b4403d929e25344a880fd12a900ee00c800108aa004c68181310bd2007c1c3801d01960af40108767060a139c00d804b0ded008614b801f8032000422a80131a060e1c2de820505322b2c06a8289173624545048b5f01f206c400f803f0f2e084c01e8021007605646618441059e0b342498d4e80770ecc2de845514ee12b45b98947063610f4168402182620af41d985bd08aa00840a787e3031a186401d403d8ece006201dc7e1019e011401e82d3059a0c841e484a70c022a341cb803b04f60ffc2cb8b1e807b00f4168404586020c6c23f84a6807b0b14167834d013a0e44101803d016500fe1d98b9b01aa1154657803f095a0084235846d013e281c6a2403f876632bc0c681950ece132c527402188aa12b463286fd16e5007e01f801880270a1c00c8767000200641ef8021008a006409880010bd20af400f854f0a7e255c009804d0dee043c08b8974808b006401080010f2a007c06e804d026217a415e853f0a9e1f844ba80cf09021bdc121804502360bbc191831b13162adc2d989e913b60564249866f06fe25fc4f98603017e0f8c030404d8032008409880010bd20af400f854f0a7e105c37b824309a2262a025c903023901164ba8119123d008600f800100321d9c0048021195a0374385819301c2004455f4021800217a400c801f0ece000422a8009008a012c1a3828905161a140e782970366008408782bd0f2a013402c82e9023e09c202cc01f00321d9c00481c70e520a5c0e7800100222afc249849702bd0046124807d00460042026c943009a254c174811b04e101362498948808b00042f482830532006400f876700120a2c144800108aa084c0228685068e330c23581591a2a16a44a380d906360c6425840458032000400f87670512010c5658299019e0084022852500f6013437b824b112e016429d889480b30af444b8059156e16cc33786030a9213b43a5405993da0d844c4404d8a4a0b1415e8205009a14d428b8a010de202ca026c2e902a9011610980450dee092c15e889701f6008c4f6898909420c8405287ca808b0ba4022402180321d9c004800108aa0084025803f8e1600fa025c297038e0a2c341872917ea01f40468156803f0a1c00f404385b2148c19f83a719ad007e000804d0032115400f80dd032633c200fc0190ece0c1400f85c900120a2c000804d0032115427184e704ce010c65885bb183a3204168815705b22fd2021c29909ce006c27182670516043c2a5869b0c3e1b1200fc305003e006400085e9026221bc15486f6803f139c00c80eb009a00042f4804b0162007c02183ff05520aac37b4043857a270a00fc0190002138c2a584e704ce0134144828b052e1a6c02580b1021e134c22a804306420c8c1688ce10a2216bc60a84910046065c15e8985137e24cc4ca801f1381012e026828b09ce006414b80010bd2138c133854b0d36043c15e822500b20cac353832d059a0ed434b80b919fe33f42468a99048a012a02cc297044a013414584e7003200042f484e304ce152c34d810f057a115402f85250b5e09cc18b849119fa06240ad80590097012c1e182ab06cd017e08786c500b30af439a404d850e007600080190042007401fc0190ece00fc000404380121ca4291833f093222d201fc0090d11008655884690ece0b3c613871c803b037420c88fc80030a1c00c8767003a006400080210306000407c8019003a000401081310fb100e6034888e80432cec0048013002a2e7428f85150a2e0d1c01081c704ea08b452782030439008603e8239193602643d1803e8003000416c801d00022e7400c80150042013401c81f9057a27d4021805f067a2b0402c8c8102820c0423e405f80fe11dc4f94059867a0b42021cb9d02620af41818a390bb62e7429f89db13a20f6c168836506de27a40f5893a8043071c2744001802a007415e8019000201ac1658043186201641818301004204c402f81c70b9232b410980630fc21b9418d824280bf00041658c310fa20af4000801500b20c0c00c801d00d60c04010823f00bd01a616a87ca80c7084c18d85a480b30c1400040398fae1f5429b87d28043002400980150a2a14742d685250472023c04c807d007e11f43424001802a007400c80390042013402c8001038e084c19085a48003006400e80390042013402c80010b49017e02f80ad0fad017e2ef87d4807727b44f7896f0a0e275426a82768003004c00a80210072006400e804d00b228e400084310642084c0cd82970b46345c611809702ae33a421f803b0bf10166009801510921e540988009057a14fc4fa8059038e32b410983210b9a069c4f740598fda02b4449404d803a293a010c00105a1004604782008003006401c8131058a004c00a801d057a081416680630d5a138c51c806900b2016c08780110646017c0e385c90b4616a42d580a309c2056c2e28099040602cc01e8021011201340db8001037501362f185e70bea17c459685030ab6274a010c9db13a227a44cf89ad06fe) (ReplayFast.packedGroup 6 0x10b40228077074e059c38286391169011600d842d008a00942cd8111015a2bc453283bf05a60c7c4d887050c52117c2e3406b8036003c0c9842d00b604dc081807b0d2e01ac382407b83e209b4111404585621dd2007c04500360094216800f08a60e9c68680e101b2023c547400f902e00ac0d98739001e1cf2022c01b02ee14c407580251a1a10b402d83a708ae01ac40588650ede0b4c16c809d071a01ec0458931044225140f380a50089022e0bb853100360e9c216805b00d6202c432809d0ede0e3403d845705b20b4c68680eb004a091c52b80a50446079c022c11b01d9006e012859b008a006c516808b178e043c578840701aa01dc08a841d075224ac3d283151225035600d8025008a28b4045810f0972035420e819a81ab14c40ab868f02e203da045c045032e006e022801b01aa022a07bc791051e04a206ac59b178e2a5c5788407004a10742c3848508be3152045c0250972043c01584150335006e04580450036035407b40fd83e212aa06ac0450036035456440f7883a0f546988181126229c462a40d581ee0724496408b808a009401581b30392022c2c3859f0cb618ac0c1408b820e0fe40e0401b952e00ac0de8a7b08962b8c6918393082a03545d5817b0f22006c3ef4045804a01142cd8bc7102e10040758120808b03ac01281a702a205f4085827501fa022c0d9814902a22dd433086590c6a280c022414994160f9a07ec025021609d40d3815116ea196c31589310366131459080fc821705f40d3815101d600942cf865b0cc2170c085853100ee06340a4883315f9052633085c30cb618ac0a4417d834e0544075802501da06bc0d38151004a2dd433086590c6a280c0be804584ea03ac02d83a9044615dc0f38535008a16c422f8ae90f4106be0d381510e72307c39e41a78182016c2138d3b005606f400585ad034e09d459b866508760dd45cb8d430e55069e39c814f0e7900ee2cd859f0cc2170c57886910222196c3bb803b0e7906963358a3f08be14d42578aa1159a08b452841a180ea0b9c0d0419b820e294c466892c81c7038c298859b004a205c5e38af10b160eec2cf8d4d00ee2b5a017c025005e0a14087c59b02222f1c27a8af0805f0a142cd81b3004a12e45298817178e162c2b584010eee167c32d802f0c56043c2628c590e55066620c89e0807714e401d41979592036c0cac41d020e070200fc59b01d634b469286dd168e1a442cf89610cb6198431585c3003d0636428883d108e20ba0c4c82f029e20aa098c1310586053e29d855f143a249a0a4c82f003e20aa085c0eb004a05442cf8659140619842e1865b0c06042c0a4814f0d222054612881a83030004698805b03021e4437a821a823703ac01282c3096626c4314873d0c66046a0c1cb210e71042620b809f08de04220bbc001005606cc0bb418180022b241488ba882fb03ac0a8865e80ab030400080250b36349436e89610b122fb402a83f90b3e19842e1856280ab00dc14780d6806f01c40e4805505d603a401b40d781ae2e3a0bbc73d0d161ce2002c005028a03445fa4175993e15043588143046a0cec0c8414388b6050a0b9c45b00e62f8a0b7c45b00e62eda0b5c2310d1d057e000868702be089201fc03f0a29058619f801682bf1a1c2ee81ef0445055e03b852308b602d4347808b164e059c1168231181a03141408b5d170e0df20a1c1550286055a0aec44f104a1a120adc33f05b2300a0acc67917f9050e0a180d102c9055e5ce8b31046e005a0aac0db1201054e1a08c7a829f042c2b18812829320d44138cf3103104b651e8421025904f63118354826b08cc5dc862300ea23ea098c82f07fa20f2097c34119d904b61a08523152e0b8c34687e703020bfa091c2ab0efd04665e280010c1900ae08c8285000201242cd802b09b5046601580490e6d00ae015828502310486427859e8233353401540bb88ca3362056c58b10b902ae16a83c8805f0a3c0f4402b8b3602b407281210b361c843b2872b100a14945dc802b13f60bec0b7826d005e2af4055800517761cbc27c869309ea0fe411480bb026a04e42b88495060e0462090c72d050e1d1a08fc2ab0fe504760fa8c5a823714ec26f4119957a29bc1934117885a160204cc2850131044e22a83a282231da4410410b8216207a017c2fb005e00ac00483d7021f33b46a583488217214427a882e81fb206c16a882a8093133417682dd125a012206cc2d301b103ee20a871e81db167c32c8a0306d21cea075c58b0b1220e2071c2b103ed038657883fd102d0366578881717e2241a06ac415020e3012065c82f1046309441340bf85da0b7447d402f85f600bc5dc40bb827204d40bb811281670d044928d1501c60e2c2eb40598cf20162058ca17050a02c459e81310c8102c632082dd0a1d02b600082a08093012407240a5871a0c4428c40a3889e051467740a1854e223204cc0010291025e000828903fd023e1c68324811b0ac43c040898ba623b203fc32506560e14050407d88b629a203dc3af12b501ae630886480bf09a402f4069942215ca031c2d315dd018617583d680570bec0158bb880bf2924641844080b32b5400b4001850a0002026c4c10c5e19842cf804b8b12162c1598706808b12cc26f403f872e345201ec67909c900ee2ae839902f900e634e8376804315045fe401f95a2)))) (q (q (ReplayFast.packedGroup 6 0x2042025c913116a0b4c1988614805717a4015403b982633dc11e402b80f20a14530802b0076018402a8a39163a012a030ca6100561dac01d8a39163a1db202ac2af0da9012e15786d680771dc415786d88057000401d802b01f2012a015c03b00560004025c28d174d00ae2f4802b051a00ec00086d1101e1cac03d8a4107ce022407985a30b56298451c806b0096015451785cf05ae067c030408989da249c325867280f7000401d880f00f6153c07985ed09da27d203dc1f50b4a0a941488c1909ca0fac658810c80570a34044807b007600ac000880f01e613b429d868b036603f41608a510136199c4c8402b962200aa044c03b01120004407807b01e613b4259808b0d3e1302045c001101e03cc29d84ed007606cc07e89f50aaa18b44c4408983ea169401582a507d6306203dc00100df0a343d7406b83ea00041488b3501ea0882030c9631295017e07480608097012c02ac0c90002140414881b91801012e0fa828d054a017c272402b81f207d42d284e705220a34629831b198a088452d87130055011634f86fa807b0cfc49f402b83ea19f41528a41005500ee01e842f0002003c3e18b43001e0004022803d085e218443384ed0e7e00ec418804b05a60b5422b8820808b00f425c803b0002066400d811d00aa01143ed403d80760004007803d01f21f0c39f883104ea01bc00d8931032a21840d984b300d60b4c16a807b104101ae0b6806a80f7194c1d485ab151e0e3451d403d8002003c01e828f00f200e439f403d801e01ec04482d3007a000403c87c30e7e006c4898861073213b463c87b88113000403c886680f701e401d8001001e1f0c39f88670036218437d86310c12065c035c831009a241c41f403d8076000400780791726003c03c803d00360004433886109da1bec315864710a6158c410406780b62b9432183f2809b214c5d88830807b003c00080790f8500ee0608001001e109c2d2873e805f06f469e402b83ea00f2007c02b005e000400782b305621ada017c02b001e1b0a015c285001e00bc015800f0e4100ae0cb802a8073041c564841d01a2036c56d801680570a14015402f85621d72015c02b0562003c3ae402b8076016c017802b009a096c098800f074e10b422980eb004a2dd432d862b0c061ecc03383e716fa0b4c01c8b0501d9019e1d3842d08a6148c01c82d300ce0d04059803f0cf5019e4d8849f10890136007848b004a00bc0a88b750cb6003c01587b315fa0b4c035804d07522882026c02b005e016c01d8025001e05445ba865b0c5601ec0d9822103e21964501804d15fa0b4c033806b82a201aa033c523068228841ce8555051a019a03dcb210f7901ae16b866a809b032c415403b801e07d408e81b300b600bc0158025097200ec022c05b198a15fc0fa811d085a0e9c02a83ad0ede1f1c13f830909ca06a45b08ceb0aa500ee25c815116ea196c32c862b14062d5426283e705a6148c667815f09ca2dc429a82d7125100be0078721188600ae142800f005e00ec01284b9008a013401587db022e05dc02ac11700b631ac66283b50afe09fa026c025005e011401d800f09720134638813116ea196c0c48ac70f61013602d8c53023a07d46698c6b198a02e4272404b8a7626c432486290732280c38c867a808b166c40b8111015a2bc201dc28500760544012810f03ea1a8c272403b81d6003c0a880250f661a443d8403788a2064c06f82bf077d00be142800f01821c8200fc56f06f1003e142859b001e1ae400f8b11001e1b74017859b0d722d0c0a78d24805f007c2cd800f0d722c440078bed004a166c36e80371a5a13d42038961005e166c00786b9004a09d41d486a30aed00de007801f0b361ae42088a97008a015401b827501ae07b430e401f8b36003c35c801f00762d0c6298d25009634b45a3869312c20684496401f801e00ec2cd86b9004a2d0c00f804b808a00ec2cd800f0d722bbc01b8184808b003c026403b801e00945f68bdd0076166c35c81f50096011469684f512c201342df8cc6809b166c694404b8b361ae413a8ccf043a0f9c0d984fc808b003c2cd86b9007634a462983e48077003c0128bdd0b361ae401d8433008a09d44e340458b36007e00f8d288077003c36e802517ba2e0432c8a030096166c35c803b04ea01141d48a8b0aee0cc429a88570b620f9c09682d6808b1b740128bdd1702198431a865b0c5612cc025859b0d7212fc02682d303660874112802b03ce2e3c26f8323173100ee00786dd005f307c692400f805e2efc007402f805e00ec022881718e201aa029c401009f118c335403b805e011440b858b004a166c216804f0a62114c1d38a3d01c2167c32d862b00a61ddc01d8c4116f9014e012842d034a27b2027c02f085a011440b80250b3612e408880ad15e21144027880d0055013e5298125125900be022802f1a76038a017c045004a043c01780c100550116007801b8522314c52d811c801f011425c801b001e10640cd8107009e064c3ef80530381013e20c8107005606840e040458036003c5e4801b001e01140d08194808b006c00785e1031e016c03d81070832013c01581bd03920422007c01b001e31c402288170036003c035c5bd0a560094216806b14fa02245ff406b8b3604440568af108a227f2022c01b1686003e03588170036003c0c9845501d6) (ReplayFast.packedGroup 6 0x104419340ab91ae160c05540df89f200ca00ec4b30039036631188fa81af01a400080d580d20a1c35e40cd801627fa044c0890711032e0058122811b002c04640838016020a064c00b0e6100be0bf802e818f002c61d40c580161e3a05fcb290d69024e04980bc810f180c3098086812701e404940bd801608a200fc001003e1eaa05ac1930051022600b860a80eb1094213802880d302f404480750dc217a40348b7f0da501d603a8089817a17a405a4075811202f436985f30db617a403a8c07005102f604f86e2816b027c3718a390daa1b5c58e86d880eb1b5c36c809f0dc6297c337860307f61b542128069146e1b82034c09f0dc61b641cd80a30dae297c33a86250902241424340318016349a00fc2a70161005e00f85bd002e00c42dc800b02321c9a00fc52917cd005e00b8069089a052c00f86df15262b040a6852900ea296c1d48d3e80eb113419c80b4803f01a429483a1003e01d469f88fa802f01a4226801f00ea2b040a6814b0a5208bc1158017054634fa034c529089a16bc226833900d202e613a80b5850e00aa034c295067a113419c852900d206ac52d801703a600aa034c25307a601d41178016803f11340a58529136e007c03482a2816714e43f8833118f500ee29c845b0a6200ea058c00b1002002c143886e814b1c2c0c9845501de2ab2049c0a50142024c46140a58142024c00080a5054e1afa052c2a90143024c00580a1014a1fdc15780010f0d02be2398ae6814b00a4050800b014a0abc51c87f300021e0a052c0a108062c6a050c02914c20282051c4130b490286014800b0dce024c3768a39163a1ba204fc59b0051024e2f480298052024a04ec59b011f002c5dd4089812617a404985b90d5e20ec3684087877a10e203ec071049d01360a8804c807712d403b8b6d073200ea020c147011100f60058c4f00020232018c153010d003e0078b271556031401e868f03f200c201ec00f164e2aac062803d00ee32cc01882df06f624fc15c8803019900f601e8bd5006205ac00b403d85be00f2007cd3503f2010422d8077001e03440b4814505ca01f2020c60f008200040ea80b48083023c0208092811f023c0fc800f0c5a0d4403b845b028a031c0b4408f85ca24fa044c5eb15cd00ce005858d006600043d3408180162972034c22b049d00ce00580a0800b001464f40278016136a00dc5bd094e16b42be801b00d200042de879b17fe2e84196832f150e0b2c0198a1705ed006e03480010b7a129c2d684a9015e02040138b3f024e0a141438a3307e20af451885d5013e0e5400d8082810312a4034800102560a62014c001005101be0058c4e8037006c3a240698b7a01a42d0809280d317a45198069174209740158a790edd01a62de84a70b5a29ca030c00b17ad017e005811f107d0156295824c80730754058403580160af2018c1d70386005a016c00b0ec900ae00587328053002c35d4009811e002c00480010a821ac42cd80f1005200ac0ba80928057138c167849d00be23ea014c5410d62327c01484e505d606b4040888304ea0c742bb40298002166c5328092801303042f74005800a14a41d48173121a01ba002c00500de009c01a8009035200ac2de83b304760cbc014851f082e00b2015c0f9005500b61f68328805700140378061005616ac15c8d06805702240308235000a01bc018802d00aa00ac01c405580c20014051803900020224002806f006200b40308471001201a4358809d046a009c2a8822304f21b3c0c8818b00a9028e1468060813b305c030402b8a3e33a40b1813f115e068c13c802a80f7107c091869101190186002806f004e01ec5a085b90102083411181dd050a1df41558792800b149c48a8089148e02fc030879f035202245238849006a149c350807b191e16ac23c815d0146001417e88aa80c3022452381a9017e2d0403085768137268c10589188127002c402408f80160392045c00b0b190226043890a80d3147c289806880f706a411c8b411216151428f857480df06a40f1800103bd01ae16a84fb182500e614381dc805f0adc0664025850e06ac0f0401b87ba024a005c28500de095c005400f8af62f5400b400b8016003c5fc806b0016003c03c8772801701bc00d802f0016003c012828f00721cda012c01b001e311200dc06f11e6003c42d8a39001701bc0058b43003601bc012802f83960122012c01b001e20dc01280531099006e00d88f300dd006e00580f900d5002e03788f3001e022c0378089001620a441b88590036215429d802f004a0ff45028b3908be1d7c39b402f801e01ea005c08908a2022c037805b005e002a044c09d0112022c037801b001e026a044c08b01820274044808b00de003c00d8859106e213442a853b011e009439f408f89ba023c472409d80f2022a044c08b001e01e4044883708ae0b4c171885b004a20a43c483fd17e1022604580891886003c03c806f0036026e42a800f106e16544268859184a19c432e885b004a05442cf408b80de23cc04585e9001e3222047cbaf1146233c477839b08c6287a045c06f04ae003c622884d106e022c1fc84030b4a1c42045c00f106e16443df884c8113003c39b407b885e216a035c00f10b5018605e8c86801f0a14007403f8a4a0d1c01f815c806f310c01b4055874a00ae28f85430ae5003e146800f0056)) (q (ReplayFast.packedGroup 6 0x10a402f805d00de2b145b4813b01260a4c030809b16ce04d469b8004805301040084025940618dc01f402180c6011200dc1e90051005e00b8287003d005e15a852b050e005c070824c802f0a1c00b82b50042006c0298c9f0066009c0d984b30106024c26180110c520104501858f008d006e14380170022006c0198009004a011c25b8333006100962868c7a8037005c1438011003631ec5738b6f030e32fa00dc02f050e004400d802500e2034a012c00900a6009c25a8021051a23ec012830f0c4e3122012c047008600f455b85fc802f0a1c00b801b002200bc5554021817207ea00dc179004200d400d81790a5600940ce80a9056a093a012c02515d600a40408190804b006c0bc80b7033e067401a8049153e014c295826100aa01f402d8024809305e400d80b7033a00d4029852b00920984132805500fa088c012404982f22a7a00dc5bd0a5623fc24a848f0936006c2bc401f802203040144009809e002400083e68007000c00f4033800600ca021c00305e100f60018c628073000c408403780062002015c0030f25008e00187c2803b000c3b1401180061cfa005c0030ef5002600187a8800f0284047400582e60782001c003000a001a001c003000a1902001c00b01ca000c2cd8027009214840e2859b0052002c001802715ee00f400280e50a4200ac69a8a4712f601cc16980d106d602f42038097008e34643d7400580160394001859b004e00e404a802a8007166c001800b005200140728119085a004414380dd00120a62008c00b01ca000c08c80050b3600a46388193085a12e4015809d00b609f427c80c3077e04dc06780db007a004402582d5015a217c02f8647020a019c1cc83b51446056404540118026296c0c9868f00ee116c0b38531074e12bc009895b0bf609542898d48800f002c61c40038016166c0148119000a000c25c80010149000e01b84b90b361ebc3908587000a1154003800b01ca00ac011859f00520fe402d81930022000c09b8c6d019e036c08280470086007403383b502b1010e02188fa80470014390865b0046027c1d3842d03261edc25440238c0618ac25c859b0e42001422a800b01ca00ac00380370f66008c3d8806506162b1c055841717fa2e3420580cf0a9a1a6c034813302262d443b74037806e13fc00240378b361c8401b8004800f001c27c8d030f81002622a819319ba13c40e98d03122e002447e4023810a1ef200ec59b009601bc04583bd0039000e22a8193157e05940998139027e2cac02b805100462f9406c814300060242008c19308aa09f402d80db002204dc33d88ad16560e9c62f40618bd608cc67682bb093a0a3414a8627184e0eaa013c0270002018204dc077046604f45dc407580ea28f204bc615093e0cc4300837314061322025c59b006200040654047812e012c0238097813601e404b40a18a720f9a04dc04f0552035a04bc04f0016025c0638001189500de01b8028812f025c06340998a6a145a04bc001012d012e000804f0095025e027879c812311546818193083212a40aa839f11f62e743118b091a25023601d8be4810f13b406f408380de0b54018402d88c200b203dc461077a17f2039c1d1009101963dd87b1015a1ed202cc8f30055014e14a8a44809f0a9c02782b10161013e03c80a08097002c3c2404780161fd200fc01f0fca2384471884b0a72011c3398c0f050a2212023c63f0fe2285c46e401f944e127c30386010bfe18fc501861106ba2aa41cc845f008e007c1af83350096013c17988e8809f019409d8455016a059a025c2f30eb1011e433873f066a214c33d8028807f1fc426385b0805b021c025862115b100860058c74802b01fc03440098a4a05140a0801500b200fa002c00b0012166c002806f017a101c01680e5023200a401082d305aa032422d8047009e017c20e88410b7e193a023c0050012166c037802105a600b401480bd080e13bc0458b591636017a010c0050b36002c004806f017a101c072804709de13e4045808f0042101402f4047800a166c004806f017a101c3f740058012002c2c3859b023200a400082870e16023415e828b000a0fe4066859d080e014c039866f0b6a117c62683ef012e0c0c02380e7146a026c3b040738b3600a400581190e1606cc65c40058b3600040028083001202342c3805300e6024454240738016046400080e50972147c010807b0752056c0b78916800b00240058001011a166c01481190e16039425c83bb00a60f14304866316ea107c048809903a60012029c59b00160464144828b0002039416982d50196148c03983a90bb5002600581190f2a002c08c859b005228b405e805f0012014a048c4f90189002600581190b3613bc27c808b0012023a042c7b11a1e1eca039c45b0a46335c1be807302c101fe154811501410186030885a80bb028c0148411152e28b4071821f0b32186c03f805d180603ec149872a80bb30bc24e8c3d069a0c9c042809100b6017203fc0e30c3601fc60380a701c309d401540a781c6087c54b859901c203ec601830301fe16b42078a2d01d2144c326837504be029a074c0e300fe1e8c07f40e1802a038203fc0e30b32104454b807f01c21c7a03fc0e3081e104454b830300fe300a070c52504620382071c2db0ffa245c47d8a2d0e55038628b8d330a35029e03680a708ba) (q (ReplayFast.packedGroup 4 0xe001808f007200340028038800700e400780310016011c2ac8059004e006c002806f010600240038ca7077a12d4199801700662e0c001805f08be0fe4626400f8016011c01c80050012003c04980110026068447d400b801600c400f8039001200840058031089a14c42d7855900b2009c008802500be164400c4025869616fa010c00b006201640138087003e002401d8010803f04bc01c400b86a6007c0058038803f00e40198059004e006c0418044803700c42ac8059004e00140048007096a017402f85910176011c00580250066021c01086451616024a005c00b0526006a005c059004e0014004801f006215640378059004e0014004834b0616024c1cd806b001600440578616803f017c2c88011003302cc31f86731619005e1998465017d003e54a8031002e003c00840178072005c0378027152a00c428284810ab20044046802d010e2c945cf81010099005e54a807500610036008800d18f6011c2958915003e01bc049800900a6009c25a828d006e164c03d400d8012014c01384b50662022400682cf08be0d8c1468033006e138c2c98018800b08cc002808f002e00446768acd05760e4409f86df0a8601b41c04005802200a4002833119d900a6337852504660264569828d006d00164218029008e156429282330c26) (ReplayFast.packedGroup 1 0x180010029000e03c80028003000c000804f00fe01e406a400380060014011400380060016000804f003a0004027802b050e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20215 : (runProg 6 (evenMask 217) (s20215,get4 s20215 0) p20215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h89 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s20215 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5325 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z968,Z2248,Z3707⟩,⟨⟨(R Z298 u69 69),Z5477,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1233 u96 96),Z2454,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨Z523,(R Z6733 u16 16),Z523,Z523⟩,(R u100 Z1792 100),(R Z2689 u36 36),Z4866⟩,⟨⟨(R u71 Z746 71),Z7392,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1990 7),(R u57 Z2940 57),Z5092⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5371 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1020 u92 92) u116 116),(R u100 Z2279 100),Z3759⟩,⟨⟨(R u7 Z335 7),Z5740,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1367 u25 25) u31 31),Z2498,Z4582⟩,⟨⟨(R u28 Z566 28),Z6857,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u100 Z1859 100),(R u126 Z2803 126),(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨⟨(R Z810 u96 96),(R (R Z7586 u24 24) u116 116),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2059,(R (R (R Z3118 u116 116) u122 122) u123 123),Z5180⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5390 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),(R (R Z2344 u105 105) u125 125),Z3808⟩,⟨⟨(R u1 Z402 1),Z5791,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1603 u96 96) u127 127),(R (R Z2582 u54 54) u58 58),Z4766⟩,⟨⟨Z629,(R Z7038 u16 16),Z629,Z629⟩,Z1905,Z2852,(R (R Z4952 u14 14) u29 29)⟩,⟨⟨Z894,(R (R Z7698 u24 24) u31 31),Z894,Z894⟩,Z2138,Z3326,(R (R Z5205 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5410 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1169 71),(R u63 Z2404 63),Z3862⟩,⟨⟨Z480,Z5833,Z480,Z480⟩,Z1746,Z2658,(R Z4796 u26 26)⟩,⟨⟨Z696,(R Z7198 u16 16),Z696,Z696⟩,Z1951,(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z5066 u22 22)⟩,⟨⟨Z914,(R (R Z7785 u31 31) u116 116),Z914,Z914⟩,Z2198,Z3443,(R Z5270 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5334 u26 26) u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,Z974,Z2255,Z3713⟩,⟨⟨(R u7 Z317 7),Z5497,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 (R u89 Z1270 89) 121),(R (R Z2479 u16 16) u64 64),(R Z4254 u26 26)⟩,⟨⟨Z535,(R Z6755 u31 31),Z535,Z535⟩,(R u100 Z1797 100),(R (R Z2740 u54 54) u61 61),Z4874⟩,⟨⟨Z754,(R (R (R Z7459 u16 16) u31 31) u116 116),Z754,Z754⟩,(R u71 Z2012 71),(R u57 Z3020 57),Z5096⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5376 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1050,Z2284,Z3775⟩,⟨⟨(R u71 Z362 71),Z5750,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 (R u28 Z1400 28) 32),Z2502,Z4614⟩,⟨⟨Z579,Z6878,Z579,Z579⟩,(R (R u100 Z1867 100) u116 116),(R u126 Z2812 126),(R (R Z4937 u14 14) u26 26)⟩,⟨⟨(R u65 Z843 65),(R Z7602 u31 31),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z2068 100),(R u126 Z3201 126),Z5188⟩⟩,⟨⟨⟨Z162,(R Z5394 u26 26),Z162,Z162⟩,Z1114,(R u126 Z2377 126),Z3828⟩,⟨⟨(R u65 Z424 65),Z5797,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u1 Z1672 1),(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z4775 u22 22)⟩,⟨⟨Z638,(R (R Z7073 u16 16) u31 31),Z638,Z638⟩,(R Z1919 u69 69),Z2858,(R (R Z4969 u14 14) u29 29)⟩,⟨⟨Z902,(R Z7769 u31 31),Z902,Z902⟩,(R (R Z2161 u46 46) u58 58),Z3351,(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5422 u29 29),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u71 Z1175 71),Z2428,Z3875⟩,⟨⟨Z484,Z5848,Z484,Z484⟩,(R u100 Z1752 100),(R (R Z2664 u116 116) u123 123),Z4804⟩,⟨⟨(R Z703 u94 94),(R Z7257 u31 31),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1955,Z2912,(R Z5077 u26 26)⟩,⟨⟨Z940,(R Z7790 u31 31),Z940,Z940⟩,Z2222,Z3498,(R Z5301 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5338 u26 26) u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z990 28),(R u100 Z2270 100),Z3733⟩,⟨⟨(R u71 Z322 71),(R Z5557 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 (R u89 Z1277 89) 121),Z2486,Z4334⟩,⟨⟨Z544,(R Z6789 u16 16),Z544,Z544⟩,Z1817,Z2748,Z4892⟩,⟨⟨Z795,(R (R Z7488 u16 16) u116 116),Z795,Z795⟩,(R u71 Z2019 71),(R u63 (R u57 Z3030 57) 63),Z5100⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5380 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,(R u100 Z2288 100),Z3782⟩,⟨⟨(R u71 Z366 71),Z5756,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u28 Z1412 28) 32),Z2506,(R Z4736 u14 14)⟩,⟨⟨Z594,Z6912,Z594,Z594⟩,Z1871,(R u126 Z2818 126),(R (R Z4943 u14 14) u26 26)⟩,⟨⟨(R u89 (R u65 Z854 65) 89),Z7615,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,Z2072,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5197 u22 22) u26 26)⟩⟩,⟨⟨⟨Z181,(R Z5400 u26 26),Z181,Z181⟩,(R Z1127 u94 94),(R u126 Z2386 126),Z3835⟩,⟨⟨Z467,Z5807,Z467,Z467⟩,(R (R Z1706 u105 105) u113 113),(R (R Z2612 u116 116) u122 122),(R (R Z4785 u26 26) u29 29)⟩,⟨⟨(R Z647 u69 69),(R Z7138 u31 31),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1923 u69 69),(R Z2873 u127 127),(R (R Z4976 u14 14) u29 29)⟩,⟨⟨Z906,(R Z7775 u31 31),Z906,Z906⟩,(R (R Z2183 u105 105) u122 122),Z3372,(R (R Z5229 u22 22) u29 29)⟩⟩,⟨⟨⟨Z290,Z5462,Z290,Z290⟩,Z1215,Z2434,Z3883⟩,⟨⟨Z488,Z5858,Z488,Z488⟩,Z1756,Z2670,Z4808⟩,⟨⟨(R u7 Z720 7),(R Z7262 u31 31),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1963,Z2924,(R Z5081 u26 26)⟩,⟨⟨Z948,(R (R Z7794 u31 31) u116 116),Z948,Z948⟩,(R (R Z2238 u105 105) u123 123),Z3613,(R Z5317 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5366 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1008,Z2275,Z3739⟩,⟨⟨(R u71 Z330 71),Z5715,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2491,(R Z4414 u29 29)⟩,⟨⟨(R u28 Z554 28),(R Z6848 u31 31),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u100 Z1851 100),(R Z2769 u125 125),(R (R Z4905 u14 14) u26 26)⟩,⟨⟨(R Z805 u96 96),(R Z7534 u31 31),(R Z805 u96 96),(R Z805 u96 96)⟩,Z2030,(R u57 Z3034 57),Z5158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5385 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1070 u69 69),(R (R Z2320 u46 46) u61 61),Z3801⟩,⟨⟨(R u71 Z370 71),Z5772,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u89 Z1490 89),Z2560,(R Z4752 u26 26)⟩,⟨⟨(R Z598 u92 92),(R (R Z7007 u31 31) u116 116),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1899,(R u63 Z2827 63),(R (R Z4947 u14 14) u26 26)⟩,⟨⟨(R Z888 u26 26),(R Z7656 u31 31),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2080,(R u126 Z3301 126),(R (R Z5201 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5405 u26 26),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1161 71),(R u126 Z2393 126),Z3858⟩,⟨⟨Z476,Z5820,Z476,Z476⟩,(R u100 Z1739 100),Z2623,(R Z4792 u26 26)⟩,⟨⟨Z679,(R Z7150 u116 116),Z679,Z679⟩,Z1931,Z2878,(R Z5052 u14 14)⟩,⟨⟨Z910,(R (R Z7780 u31 31) u116 116),Z910,Z910⟩,(R Z2188 u122 122),Z3422,(R (R Z5233 u22 22) u29 29)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5471,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1227,(R Z2450 u127 127),Z3990⟩,⟨⟨Z492,Z5869,Z492,Z492⟩,Z1765,Z2677,Z4857⟩,⟨⟨(R u71 Z739 71),Z7267,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1974,Z2928,(R Z5085 u26 26)⟩,⟨⟨Z961,(R Z7830 u116 116),Z961,Z961⟩,Z2242,Z3649,(R Z5321 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5330 u26 26) u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z2249,Z3708⟩,⟨⟨(R u7 Z304 7),Z5479,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1234 u96 96),(R (R Z2475 u46 46) u64 64),(R Z4062 u14 14)⟩,⟨⟨Z525,(R Z6739 u31 31),Z525,Z525⟩,(R u100 Z1793 100),(R Z2692 u36 36),Z4868⟩,⟨⟨(R u71 Z748 71),(R (R (R Z7435 u16 16) u24 24) u31 31),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1996 7),(R u57 Z2945 57),Z5093⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5373 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1021 u92 92) u116 116),Z2281,Z3760⟩,⟨⟨(R u7 Z338 7),Z5741,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u89 Z1381 89),Z2499,Z4590⟩,⟨⟨Z573,Z6858,Z573,Z573⟩,(R u100 Z1862 100),(R u126 Z2806 126),(R (R Z4922 u14 14) u22 22)⟩,⟨⟨(R u1 Z814 1),(R Z7597 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z2061 100),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123),Z5181⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5391 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,(R Z2345 u125 125),Z3823⟩,⟨⟨(R u65 Z415 65),Z5793,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1604 u96 96) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z4768 u22 22) u26 26)⟩,⟨⟨Z631,(R Z7044 u31 31),Z631,Z631⟩,Z1908,Z2854,(R Z4962 u14 14)⟩,⟨⟨Z897,(R (R Z7701 u24 24) u31 31),Z897,Z897⟩,Z2140,Z3335,(R (R Z5206 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5412 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u71 Z1171 71),(R u63 Z2407 63),Z3863⟩,⟨⟨Z481,Z5835,Z481,Z481⟩,(R u100 Z1749 100),(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z4797 u26 26)⟩,⟨⟨(R Z699 u94 94),(R Z7199 u16 16),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1952,(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z5071 u22 22)⟩,⟨⟨Z915,(R Z7787 u31 31),Z915,Z915⟩,Z2207,Z3488,(R Z5275 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5335 u26 26) u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z978 28),Z2258,Z3716⟩,⟨⟨(R u71 Z319 71),Z5499,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u89 Z1271 89) 121),(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4278 u26 26)⟩,⟨⟨Z540,Z6760,Z540,Z540⟩,(R u100 Z1799 100),(R (R Z2741 u54 54) u61 61),Z4876⟩,⟨⟨Z785,(R (R Z7460 u16 16) u31 31),Z785,Z785⟩,(R u71 Z2013 71),(R u57 Z3021 57),Z5097⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5377 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,(R u100 Z2285 100),Z3776⟩,⟨⟨(R u71 Z363 71),Z5753,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 (R u28 Z1401 28) 32),Z2503,Z4654⟩,⟨⟨Z583,(R Z6879 u116 116),Z583,Z583⟩,(R (R u100 Z1868 100) u116 116),(R u126 Z2813 126),(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R (R Z7603 u31 31) u116 116),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,(R u100 Z2069 100),(R u126 Z3202 126),Z5190⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5395 u26 26),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1123 u94 94),(R u126 Z2380 126),Z3829⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5799,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u65 Z1689 65),(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z4777 u22 22)⟩,⟨⟨Z641,(R Z7079 u16 16),Z641,Z641⟩,(R Z1920 u69 69),Z2863,(R (R Z4970 u14 14) u29 29)⟩,⟨⟨Z903,(R Z7771 u31 31),Z903,Z903⟩,(R (R Z2162 u46 46) u58 58),Z3352,(R (R Z5224 u22 22) u29 29)⟩⟩,⟨⟨⟨Z286,(R Z5425 u29 29),Z286,Z286⟩,Z1177,Z2429,Z3880⟩,⟨⟨Z485,Z5850,Z485,Z485⟩,(R u100 Z1753 100),(R (R Z2665 u113 113) u123 123),Z4805⟩,⟨⟨(R Z704 u94 94),(R Z7258 u31 31),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1957,Z2913,(R Z5078 u26 26)⟩,⟨⟨Z942,(R Z7791 u31 31),Z942,Z942⟩,Z2224,Z3505,(R Z5304 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5363 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,Z2271,Z3735⟩,⟨⟨(R u71 Z327 71),(R Z5575 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u89 Z1279 89) 121),Z2487,Z4342⟩,⟨⟨Z545,(R Z6790 u16 16),Z545,Z545⟩,(R u100 Z1845 100),Z2761,Z4894⟩,⟨⟨Z797,(R Z7492 u31 31),Z797,Z797⟩,(R u71 Z2021 71),(R u63 (R u57 Z3031 57) 63),(R Z5113 u29 29)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5382 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,Z2291,Z3784⟩,⟨⟨(R u71 Z367 71),Z5759,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u32 (R u28 Z1413 28) 32),(R u57 Z2509 57),(R (R Z4737 u14 14) u29 29)⟩,⟨⟨(R Z595 u92 92),(R (R Z6983 u24 24) u31 31),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1879,Z2821,(R (R Z4944 u14 14) u26 26)⟩,⟨⟨Z864,Z7627,Z864,Z864⟩,(R u100 Z2073 100),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z5198 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5401 u26 26),(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1128 u94 94),(R u126 Z2388 126),Z3837⟩,⟨⟨Z470,Z5809,Z470,Z470⟩,Z1712,Z2613,(R Z4788 u26 26)⟩,⟨⟨(R Z649 u69 69),(R Z7141 u31 31),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1924,(R Z2875 u127 127),(R Z5010 u14 14)⟩,⟨⟨Z907,(R Z7777 u31 31),Z907,Z907⟩,(R (R Z2185 u105 105) u122 122),Z3373,(R (R Z5230 u22 22) u29 29)⟩⟩,⟨⟨⟨Z291,Z5464,Z291,Z291⟩,Z1220,Z2438,Z3884⟩,⟨⟨Z489,Z5860,Z489,Z489⟩,Z1757,Z2671,Z4810⟩,⟨⟨(R u7 Z723 7),(R (R Z7263 u31 31) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1965,(R Z2925 u116 116),(R Z5082 u26 26)⟩,⟨⟨Z950,(R Z7795 u31 31),Z950,Z950⟩,(R (R Z2239 u105 105) u123 123),Z3632,(R Z5318 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5368 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1017 u92 92),(R u100 Z2276 100),Z3752⟩,⟨⟨(R u71 Z331 71),Z5730,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1341,Z2493,Z4554⟩,⟨⟨(R u28 Z556 28),(R Z6852 u31 31),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u100 Z1853 100),(R (R Z2770 u113 113) u125 125),(R Z4906 u14 14)⟩,⟨⟨(R Z807 u96 96),(R Z7536 u31 31),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2044,Z3071,Z5163⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5386 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),Z2330,Z3803⟩,⟨⟨Z386,Z5781,Z386,Z386⟩,(R (R Z1497 u94 94) u125 125),Z2563,Z4753⟩,⟨⟨Z599,(R Z7008 u31 31),Z599,Z599⟩,Z1900,(R u63 Z2830 63),(R (R Z4948 u14 14) u26 26)⟩,⟨⟨(R (R Z890 u22 22) u26 26),(R (R Z7658 u31 31) u116 116),(R (R Z890 u22 22) u26 26),(R (R Z890 u22 22) u26 26)⟩,(R u57 Z2086 57),(R u126 Z3302 126),(R (R Z5202 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5406 u26 26),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1163 71),(R u126 Z2394 126),Z3859⟩,⟨⟨Z477,Z5821,Z477,Z477⟩,(R u100 Z1740 100),Z2632,(R Z4793 u26 26)⟩,⟨⟨Z683,Z7155,Z683,Z683⟩,Z1937,Z2884,(R Z5054 u14 14)⟩,⟨⟨Z911,(R Z7781 u31 31),Z911,Z911⟩,Z2189,Z3427,(R Z5259 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5473,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1229 u96 96),(R Z2451 u127 127),Z4014⟩,⟨⟨Z493,Z6723,Z493,Z493⟩,(R Z1787 u36 36),Z2679,Z4859⟩,⟨⟨(R u71 Z740 71),Z7278,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1975,(R Z2929 u116 116),(R Z5086 u26 26)⟩,⟨⟨Z964,Z7831,Z964,Z964⟩,Z2243,Z3651,(R Z5322 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5332 u26 26) u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z2252,Z3710⟩,⟨⟨(R u7 Z305 7),Z5486,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 (R u89 Z1265 89) 121),(R (R (R Z2477 u16 16) u46 46) u64 64),Z4130⟩,⟨⟨Z526,Z6744,Z526,Z526⟩,(R u100 Z1794 100),Z2719,Z4869⟩,⟨⟨(R u71 Z749 71),(R (R Z7456 u16 16) u31 31),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2007 71),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5094⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5374 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1022 u92 92) u116 116),(R u100 Z2282 100),Z3762⟩,⟨⟨(R u7 Z341 7),Z5744,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1392 u92 92) u123 123),Z2500,Z4594⟩,⟨⟨Z574,Z6866,Z574,Z574⟩,(R (R u100 Z1865 100) u116 116),(R u126 Z2807 126),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨⟨(R u1 Z817 1),(R Z7600 u31 31),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2062 100),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123),Z5184⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5392 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R (R Z2346 u105 105) u125 125),Z3826⟩,⟨⟨(R u65 Z418 65),Z5794,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1659,(R (R Z2586 u54 54) u58 58),(R (R Z4770 u22 22) u29 29)⟩,⟨⟨Z632,Z7049,Z632,Z632⟩,Z1909,Z2855,(R Z4964 u14 14)⟩,⟨⟨Z899,(R (R (R Z7703 u24 24) u31 31) u116 116),Z899,Z899⟩,(R (R Z2157 u46 46) u58 58),Z3337,(R (R Z5208 u22 22) u29 29)⟩⟩,⟨⟨⟨Z247,(R Z5413 u26 26),Z247,Z247⟩,(R u71 Z1172 71),(R u63 Z2413 63),Z3866⟩,⟨⟨Z482,Z5841,Z482,Z482⟩,(R u100 Z1750 100),(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z4799 u29 29)⟩,⟨⟨(R Z701 u94 94),(R Z7206 u31 31),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1953,Z2907,(R Z5073 u26 26)⟩,⟨⟨Z916,(R Z7788 u31 31),Z916,Z916⟩,Z2210,Z3489,(R Z5290 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5336 u26 26) u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z979 28),Z2261,Z3719⟩,⟨⟨(R u71 Z320 71),Z5501,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u89 Z1274 89) 121),Z2482,(R Z4286 u26 26)⟩,⟨⟨Z541,Z6761,Z541,Z541⟩,Z1803,(R (R Z2743 u54 54) u61 61),Z4881⟩,⟨⟨Z788,(R Z7483 u16 16),Z788,Z788⟩,(R u71 Z2016 71),(R u57 Z3022 57),Z5098⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5378 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1053,(R u100 Z2286 100),Z3778⟩,⟨⟨(R u71 Z364 71),Z5754,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1404 28),Z2504,Z4666⟩,⟨⟨Z585,Z6909,Z585,Z585⟩,(R (R u100 Z1869 100) u116 116),(R u126 Z2815 126),(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R u65 Z849 65),(R Z7604 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2070,(R u126 Z3207 126),(R (R Z5193 u22 22) u26 26)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5397 u26 26),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1124 u94 94),(R u126 Z2382 126),Z3830⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5800,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R u65 Z1692 65),(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z4782 u22 22)⟩,⟨⟨Z644,(R Z7098 u31 31),Z644,Z644⟩,(R Z1921 u69 69),Z2864,(R (R Z4971 u14 14) u29 29)⟩,⟨⟨Z904,(R Z7773 u31 31),Z904,Z904⟩,Z2175,Z3353,(R (R Z5225 u22 22) u29 29)⟩⟩,⟨⟨⟨Z287,(R Z5428 u29 29),Z287,Z287⟩,Z1209,Z2431,Z3881⟩,⟨⟨Z486,Z5854,Z486,Z486⟩,(R u100 Z1754 100),Z2667,Z4806⟩,⟨⟨Z705,(R Z7259 u31 31),Z705,Z705⟩,Z1959,Z2914,(R Z5079 u26 26)⟩,⟨⟨Z945,(R (R Z7792 u31 31) u116 116),Z945,Z945⟩,Z2233,Z3506,(R Z5310 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5364 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z2272,Z3737⟩,⟨⟨(R u71 Z328 71),(R Z5579 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u89 Z1280 89) 121),Z2488,Z4350⟩,⟨⟨Z546,(R Z6807 u24 24),Z546,Z546⟩,(R u100 Z1848 100),(R (R Z2766 u113 113) u125 125),Z4896⟩,⟨⟨Z799,(R (R Z7513 u24 24) u31 31),Z799,Z799⟩,(R u71 Z2022 71),(R u57 Z3032 57),Z5148⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5383 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,Z2295,Z3789⟩,⟨⟨(R u71 Z368 71),Z5761,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u89 Z1484 89),(R u57 Z2512 57),(R Z4749 u14 14)⟩,⟨⟨(R Z596 u92 92),(R Z7005 u31 31),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1897,Z2825,(R (R Z4945 u14 14) u26 26)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z7630 u116 116),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u100 Z2074 100),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z5199 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5403 u26 26),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1148 7),(R u126 Z2390 126),Z3840⟩,⟨⟨Z472,Z5817,Z472,Z472⟩,Z1729,Z2619,(R Z4789 u26 26)⟩,⟨⟨(R Z650 u69 69),(R (R Z7143 u31 31) u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1925,(R Z2876 u127 127),(R Z5045 u14 14)⟩,⟨⟨Z908,(R Z7778 u31 31),Z908,Z908⟩,(R (R Z2186 u105 105) u122 122),Z3375,(R (R Z5231 u22 22) u29 29)⟩⟩,⟨⟨⟨Z292,Z5466,Z292,Z292⟩,Z1221,Z2440,Z3885⟩,⟨⟨Z490,Z5864,Z490,Z490⟩,Z1758,Z2673,Z4811⟩,⟨⟨(R u71 Z733 71),(R Z7264 u31 31),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1968,(R Z2926 u116 116),(R Z5083 u26 26)⟩,⟨⟨Z952,(R (R Z7796 u31 31) u116 116),Z952,Z952⟩,(R Z2240 u123 123),Z3642,(R Z5319 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5369 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1018 u92 92) u116 116),(R u100 Z2277 100),Z3756⟩,⟨⟨(R u71 Z332 71),Z5736,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1349 28),Z2495,Z4562⟩,⟨⟨(R u28 Z560 28),(R Z6853 u31 31),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u100 Z1855 100),(R (R Z2771 u113 113) u125 125),(R Z4913 u14 14)⟩,⟨⟨(R Z808 u96 96),(R (R Z7537 u31 31) u116 116),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z2057 100),(R u28 Z3091 28),Z5170⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5387 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1073 u69 69),Z2336,Z3805⟩,⟨⟨(R u1 Z389 1),Z5786,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1601 u96 96) u127 127),Z2576,(R Z4754 u29 29)⟩,⟨⟨(R Z625 u29 29),Z7031,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1902,Z2832,(R (R Z4949 u14 14) u26 26)⟩,⟨⟨Z891,(R Z7659 u31 31),Z891,Z891⟩,(R u57 Z2089 57),(R u126 Z3304 126),(R (R Z5203 u22 22) u26 26)⟩⟩,⟨⟨⟨Z188,(R Z5408 u26 26),Z188,Z188⟩,(R u71 Z1165 71),Z2396,Z3860⟩,⟨⟨Z478,Z5826,Z478,Z478⟩,(R u100 Z1741 100),Z2634,(R Z4794 u26 26)⟩,⟨⟨Z689,Z7167,Z689,Z689⟩,(R (R Z1945 u46 46) u54 54),(R (R Z2899 u54 54) u64 64),(R (R Z5057 u22 22) u26 26)⟩,⟨⟨Z912,(R Z7783 u31 31),Z912,Z912⟩,Z2194,Z3428,(R Z5261 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5474,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1230 u96 96),(R Z2452 u127 127),Z4022⟩,⟨⟨Z503,Z6725,Z503,Z503⟩,(R Z1788 u36 36),Z2681,Z4861⟩,⟨⟨(R u71 Z742 71),Z7287,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1976,(R Z2930 u116 116),(R Z5088 u29 29)⟩,⟨⟨Z966,(R Z7852 u116 116),Z966,Z966⟩,Z2245,Z3663,(R Z5323 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5333 u26 26) u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,Z973,Z2254,Z3712⟩,⟨⟨(R u7 Z314 7),Z5492,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 (R u89 Z1268 89) 121),(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4194 u22 22)⟩,⟨⟨Z529,(R Z6749 u16 16),Z529,Z529⟩,(R u100 Z1796 100),Z2735,Z4871⟩,⟨⟨(R u71 Z751 71),(R (R Z7458 u16 16) u31 31),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2010 71),(R u63 (R u57 Z3019 57) 63),Z5095⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5375 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u100 Z2283 100),Z3763⟩,⟨⟨(R u71 Z361 71),Z5745,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u32 (R u28 Z1399 28) 32),Z2501,Z4602⟩,⟨⟨Z577,Z6869,Z577,Z577⟩,(R u100 Z1866 100),(R u126 Z2809 126),(R (R Z4935 u14 14) u22 22)⟩,⟨⟨(R u65 Z840 65),(R Z7601 u31 31),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u100 Z2067 100),(R (R (R Z3123 u92 92) u116 116) u122 122),Z5185⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5393 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1108,(R (R Z2347 u105 105) u125 125),Z3827⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5796,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u1 Z1663 1),Z2605,(R Z4774 u22 22)⟩,⟨⟨Z635,Z7050,Z635,Z635⟩,Z1914,Z2857,(R (R Z4968 u14 14) u29 29)⟩,⟨⟨Z901,(R (R Z7728 u24 24) u116 116),Z901,Z901⟩,(R (R Z2159 u46 46) u58 58),Z3341,(R Z5211 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5415 u26 26),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R u71 Z1174 71),Z2423,Z3868⟩,⟨⟨Z483,Z5845,Z483,Z483⟩,(R u100 Z1751 100),(R (R (R Z2663 u113 113) u116 116) u123 123),Z4803⟩,⟨⟨(R Z702 u94 94),(R (R Z7239 u24 24) u31 31),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1954,Z2908,(R (R Z5074 u26 26) u29 29)⟩,⟨⟨Z917,(R (R Z7789 u31 31) u116 116),Z917,Z917⟩,Z2212,Z3496,(R Z5296 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5337 u26 26) u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z985 28),Z2269,Z3722⟩,⟨⟨(R u71 Z321 71),(R Z5549 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u89 Z1276 89) 121),Z2484,(R Z4306 u26 26)⟩,⟨⟨Z543,(R (R Z6784 u16 16) u31 31),Z543,Z543⟩,Z1805,(R (R Z2744 u54 54) u61 61),Z4887⟩,⟨⟨Z791,(R (R Z7484 u16 16) u116 116),Z791,Z791⟩,(R u71 Z2018 71),(R u63 (R u57 Z3029 57) 63),Z5099⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5379 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z2287,Z3780⟩,⟨⟨(R u71 Z365 71),Z5755,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 (R u28 Z1411 28) 32),Z2505,(R (R Z4735 u14 14) u26 26)⟩,⟨⟨(R Z593 u92 92),Z6911,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R u100 Z1870 100) u116 116),(R u126 Z2816 126),(R (R Z4942 u14 14) u26 26)⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z7614,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,Z2071,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5399 u26 26),(R Z165 u36 36),(R Z165 u36 36)⟩,(R Z1126 u94 94),(R u126 Z2384 126),Z3833⟩,⟨⟨Z440,Z5805,Z440,Z440⟩,(R u65 Z1698 65),(R (R Z2611 u113 113) u122 122),(R Z4784 u26 26)⟩,⟨⟨(R Z646 u69 69),(R Z7137 u31 31),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1922 u69 69),(R Z2872 u127 127),(R (R Z4973 u14 14) u29 29)⟩,⟨⟨Z905,(R (R Z7774 u31 31) u116 116),Z905,Z905⟩,Z2177,Z3355,(R (R Z5228 u22 22) u29 29)⟩⟩,⟨⟨⟨Z289,(R Z5429 u29 29),Z289,Z289⟩,Z1212,Z2432,Z3882⟩,⟨⟨Z487,Z5855,Z487,Z487⟩,Z1755,Z2668,Z4807⟩,⟨⟨(R u7 Z716 7),(R Z7261 u31 31),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1960,Z2920,(R Z5080 u26 26)⟩,⟨⟨Z947,(R Z7793 u31 31),Z947,Z947⟩,(R (R Z2236 u105 105) u123 123),Z3575,(R Z5316 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5365 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R u100 Z2273 100),Z3738⟩,⟨⟨(R u71 Z329 71),(R Z5584 u29 29),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u89 Z1322 89),Z2489,Z4362⟩,⟨⟨(R u28 Z549 28),(R (R Z6837 u24 24) u116 116),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u100 Z1849 100),(R (R Z2767 u113 113) u125 125),Z4901⟩,⟨⟨Z802,(R Z7532 u31 31),Z802,Z802⟩,(R u71 Z2023 71),(R u57 Z3033 57),Z5150⟩⟩,⟨⟨⟨Z87,(R Z5384 u26 26),Z87,Z87⟩,Z1067,(R (R Z2316 u46 46) u61 61),Z3800⟩,⟨⟨(R u71 Z369 71),Z5768,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u89 Z1485 89),(R u57 Z2518 57),(R Z4751 u22 22)⟩,⟨⟨(R Z597 u92 92),(R Z7006 u31 31),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1898,Z2826,(R (R Z4946 u14 14) u26 26)⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z7631,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,(R u100 Z2075 100),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z5200 u22 22) u26 26)⟩⟩,⟨⟨⟨Z184,(R Z5404 u26 26),Z184,Z184⟩,(R u71 Z1158 71),(R u126 Z2391 126),Z3854⟩,⟨⟨Z473,Z5818,Z473,Z473⟩,(R Z1735 u36 36),Z2620,(R Z4790 u26 26)⟩,⟨⟨(R Z651 u69 69),(R Z7144 u31 31),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1928,(R Z2877 u127 127),(R Z5049 u14 14)⟩,⟨⟨Z909,(R Z7779 u31 31),Z909,Z909⟩,(R (R Z2187 u105 105) u122 122),Z3382,(R (R Z5232 u22 22) u29 29)⟩⟩,⟨⟨⟨Z293,Z5469,Z293,Z293⟩,Z1224,(R Z2448 u127 127),(R Z3986 u26 26)⟩,⟨⟨Z491,Z5866,Z491,Z491⟩,Z1763,Z2675,(R Z4824 u29 29)⟩,⟨⟨(R u71 Z736 71),Z7266,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1971,(R Z2927 u116 116),(R Z5084 u26 26)⟩,⟨⟨Z958,Z7827,Z958,Z958⟩,(R (R Z2241 u105 105) u123 123),Z3644,(R Z5320 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5370 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1019 u116 116),Z2278,Z3758⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5738,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1351 28),Z2497,Z4570⟩,⟨⟨(R u28 Z562 28),(R Z6855 u31 31),(R u28 Z562 28),(R u28 Z562 28)⟩,(R u100 Z1857 100),(R u126 Z2800 126),(R Z4919 u14 14)⟩,⟨⟨(R Z809 u96 96),(R Z7538 u31 31),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2058,(R (R Z3092 u58 58) u64 64),Z5178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5388 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1074 u69 69),(R (R Z2342 u105 105) u125 125),Z3806⟩,⟨⟨(R u1 Z398 1),Z5790,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1602 u96 96) u127 127),(R (R Z2581 u54 54) u58 58),Z4761⟩,⟨⟨Z628,(R Z7032 u116 116),Z628,Z628⟩,Z1903,(R u63 Z2836 63),(R (R Z4950 u14 14) u26 26)⟩,⟨⟨Z892,(R (R Z7697 u24 24) u31 31),Z892,Z892⟩,(R u57 Z2095 57),(R (R Z3315 u96 96) u127 127),(R (R Z5204 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5409 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u71 Z1167 71),Z2401,Z3861⟩,⟨⟨Z479,Z5830,Z479,Z479⟩,Z1744,Z2635,(R Z4795 u26 26)⟩,⟨⟨Z691,(R (R Z7193 u16 16) u31 31),Z691,Z691⟩,(R (R Z1949 u46 46) u54 54),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R Z5059 u22 22) u29 29)⟩,⟨⟨Z913,(R Z7784 u31 31),Z913,Z913⟩,Z2196,Z3430,(R Z5266 u22 22)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5476,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1232 u96 96),(R Z2453 u127 127),Z4042⟩,⟨⟨Z514,Z6726,Z514,Z514⟩,Z1791,Z2684,Z4863⟩,⟨⟨(R u71 Z745 71),(R Z7369 u31 31),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1984 7),(R u57 Z2939 57),Z5091⟩,⟨Z967,Z2246,Z3675,(R Z5324 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20215 ok20215)
