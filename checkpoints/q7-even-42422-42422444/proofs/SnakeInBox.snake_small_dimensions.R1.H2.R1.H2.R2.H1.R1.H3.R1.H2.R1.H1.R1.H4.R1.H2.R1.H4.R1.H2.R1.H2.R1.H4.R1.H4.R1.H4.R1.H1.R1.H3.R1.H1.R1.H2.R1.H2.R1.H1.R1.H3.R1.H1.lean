import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 8191210140627843104918) (lf 810742497369554988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7231952416195958210572) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 79174032212100) (lf 94567060045864) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339370061833) (lf 7896107285733515526202) (lf 31339370061833) (lf 31339370061833)) (node (lf 58829979607107) (lf 137999715483684) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 891800692518862880) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 136348771008632) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1117004865827717196) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 1130522266477199422) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 107759119499332) (lf 2039929) (lf 2039929))) (node (node (lf 3825475593) (lf 94564040146984) (lf 3825475593) (lf 3825475593)) (node (lf 1548469) (lf 1080990361923174502) (lf 1548469) (lf 1548469)) (node (lf 8120901705) (lf 6494001586253917896712) (lf 8120901705) (lf 8120901705)) (lf 3277083))) (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 8855355984270085161004) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 137998775959574) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 7969714097152671875092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 1080958477897957420) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 102263037837370) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 134701181108260) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 828753594659717158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403111059) (lf 810733701947621404) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 116556689047636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 1130534361642156102) (lf 119311307415701) (lf 119311307415701)) (lf 1941693)) (node (node (lf 837756402579759242) (lf 1080966172666970152) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564831) (lf 1130491476527284232) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 8781478916191355863048) (lf 14832804045) (lf 14832804045)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1035922479409578028) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1130494776270176282) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243881) (lf 7453367392674450538516) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647185) (lf 109957605818375) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8855355999663247949896) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 138001057775658) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 972868785957175334) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 918820094346887196) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819161239) (lf 125351037239386) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881943) (lf 138004682096744) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 88521223348365) (lf 1117009263874179112) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 134699302060040) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424664121374) (lf 1071931485487693832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 9150539922645040398388) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 1130494776672829472) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205487591464) (lf 909809593470238742) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1433735) (lf 9329164378) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 8486529204579442917448) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843418185) (lf 1130525564072607792) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056518695862450) (lf 891813886658396216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214780949) (lf 9150611967044938924060) (lf 2214780949) (lf 2214780949)) (node (lf 2039993) (lf 125352782102624) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 666607518621007880) (lf 48934106603593) (lf 48934106603593)) (lf 3293453)) (node (node (lf 2080595991) (lf 1080989262411497512) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 137998105182220) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 666609717644263436) (lf 1859683) (lf 1859683)) (lf 3162439)))) (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 6509830173) (lf 7527109346167288709164) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172896167502018) (lf 137998642053140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099004218327990436) (lf 828739304229896204) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 109960827576454) (lf 9328869416) (lf 109960827576454) (lf 109960827576454)) (node (lf 58827831877675) (lf 9150503897146556252218) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 1103486373316771876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 6494001601647080685604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 85768349745180) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 112158642536524) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (node (lf 136905708437688) (lf 972886377069412422) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 94565113888808) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1117019159881777254) (lf 12685058205) (lf 12685058205)) (node (lf 136903762026697) (lf 8781397851398063046664) (lf 136903762026697) (lf 136903762026697)) (lf 3440925))) (node (node (node (lf 1204359) (lf 3293535) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 9150548925446248644652) (lf 55528088969251) (lf 55528088969251)) (node (lf 118211393167559) (lf 1130507970141470742) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720846534) (lf 6789140490831622602772) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293082253) (lf 900822189384204346) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 1026922978078392378) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 1103483074916057126) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 7231952430489609371686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 837755299040804892) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 1026938369496268886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 138002266128458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523735103)) (node (node (lf 18143888236565) (lf 954873077803057192) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308705) (lf 137997836435464) (lf 12819308705) (lf 12819308705)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1116987273641803820) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 1130507970409906202) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642341) (lf 81370840432660) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385055) (lf 112159514951756) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 954873080621727816) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 138002265882666) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1071957873766367274) (lf 2007251) (lf 2007251))) (node (node (lf 954848892909928580) (lf 963856088204754972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974287270054) (lf 8456503386) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122609976631495) (lf 7231754255613330292744) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 103914386137229) (lf 126450683035688) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (node (lf 122609909481630) (lf 6051198665889813790732) (lf 122609909481630) (lf 122609909481630)) (lf 3359035))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 98963160825908) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125765) (lf 1130504672277626912) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630361895557480490) (lf 720660608143589402) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 136348502524000) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795094032) (lf 1035937872572366920) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553310987325458780586000) (lf 1130512370469748792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007221) (lf 909828285167910968) (lf 2007221) (lf 2007221))) (node (node (lf 2214780937) (lf 1035913684658733084) (lf 2214780937) (lf 2214780937)) (node (lf 1414164371814629418) (lf 126452293746784) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 7969669054559328321544) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 6375596055) (lf 1080990361923141672) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115943860034904068) (lf 1103464382010146836) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 675616915288408076) (lf 15504023779) (lf 15504023779)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3424597) (lf 286731) (lf 286731)) (node (lf 88521290514576) (lf 837764097147093036) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172895966150788) (lf 137998642249748) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 5903633724897170210836) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 126450682626059) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 963872581281824826) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112163810721930) (lf 1103490771363348516) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192058031) (lf 90165322530852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869924) (lf 9150666036628746534988) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12544182333624451366932) (lf 1130525565414785092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056379) (lf 999910174930747466) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 98962489376808) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 1117024657439916144) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117012018962530504) (lf 6789194527430081380360) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3375461) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 1116987273641672748) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 137998776270870) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 6789194534027151147028) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 102261024309255) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877965025444) (lf 1035930177333149754) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062962225558880396) (lf 1130512369261789222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175186096) (lf 7969822193439333613606) (lf 16175186096) (lf 16175186096))) (node (node (lf 5704491029) (lf 900805693824106524) (lf 5704491029) (lf 5704491029)) (node (lf 12819308711) (lf 1026938369496318038) (lf 12819308711) (lf 12819308711)) (node (lf 52232775721031) (lf 16845176912) (lf 52232775721031) (lf 52232775721031)) (lf 1040505)) (node (node (lf 1279039888305635348) (lf 1080973869248479272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416589985) (lf 1130507969201946632) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701911) (lf 891787499989942280) (lf 69825498701911) (lf 69825498701911)) (lf 3522861))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 10846892702916925472774) (lf 1116987274044571692) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 48933166964745) (lf 137999044706330) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 7231862349700968775702) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187975) (lf 117654187327495) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 963880279876485192) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 16845176874) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 828759095439196208) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248516) (lf 1035913683048022044) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107989973884518550) (lf 1080990361923141722) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653068439) (lf 5903624711100845686792) (lf 135804653068439) (lf 135804653068439)) (lf 3227913)) (node (node (lf 8117414157133615939724) (lf 8456454184) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 122609909481630) (lf 6789068428839538032652) (lf 122609909481630) (lf 122609909481630)) (lf 3277119))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 57728185999399) (lf 8855464075059188760628) (lf 57728185999399) (lf 57728185999399)) (node (lf 118760746303684) (lf 137999447359520) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177901) (lf 828747000811290650) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 8456503307) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1080973869248757832) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461164236816) (lf 1130525564609478712) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800663) (lf 101162049732664) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972877321) (lf 9150666010240467468316) (lf 5972877321) (lf 5972877321)) (node (lf 9224227824150620029082) (lf 131949851967584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769429) (lf 7969714090555602108424) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 12819112095) (lf 136347495776296) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 1103469879568367636) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 7969687071156861091852) (lf 15504007331) (lf 15504007331)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 1130491477466808342) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 693635711844433940) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1663115) (lf 837764092583575559) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 1035930175722438714) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1103500666968145956) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 891802893152731172) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112755220) (lf 963886876946251860) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510330785989) (lf 1103500669249847366) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007277) (lf 999917871512141912) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 98964502642728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 1103464381204840456) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558297154224275530) (lf 7453313342881852227592) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1116987273641721900) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 137998776467478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 7969822183543728963604) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 9150666026733141884986) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1130525563401519142) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7453376409769309945894) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 8412634117704157593628) (lf 99516339626131) (lf 99516339626131)) (node (lf 16577405079) (lf 1035945570495938646) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151174) (lf 134705073422430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991329)) (node (node (lf 88521223397517) (lf 1026932871938015272) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465954111648) (lf 137997836746760) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451407) (lf 74773770665992) (lf 69825364451407) (lf 69825364451407)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 9150503893848021368884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 137999044902938) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 7969822184643240591382) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1302667) (lf 126453166162010) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1026930672914923592) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1130512369932877872) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 855785091249979448) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 85770363420700) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 131949851967578) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 6493920521460625080328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 2214846491) (lf 131948912312360) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1130504670935449612) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7453151215494289850380) (lf 53332689952801) (lf 53332689952801)) (lf 3178821))) (node (node (node (lf 2751602697) (lf 85771235835932) (lf 2751602697) (lf 2751602697)) (node (lf 57727649128485) (lf 98964503085108) (lf 57727649128485) (lf 57727649128485)) (node (lf 118760746287240) (lf 137999447556128) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 7453313356075991760928) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 8456585227) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 1117002667207360584) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586627) (lf 1130511271360757822) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 7969885260326791331908) (lf 2040055) (lf 2040055))) (node (node (lf 5972959253) (lf 837764092583575592) (lf 5972959253) (lf 5972959253)) (node (lf 1548475) (lf 1117018059967381604) (lf 1548475) (lf 1548475)) (node (lf 8120901717) (lf 6789140484234552836104) (lf 8120901717) (lf 8120901717)) (lf 3293463)) (node (node (lf 14966579355) (lf 136347898544168) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1130494775867523092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603338648727339076) (lf 7305649320498383061004) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1130507970007253012) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 7305739392490930634764) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 900799099506311300) (lf 94560953106443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728186064937) (lf 900822186095870010) (lf 57728186064937) (lf 57728186064937)) (node (lf 99739700883462732043010058) (lf 1130500274499485732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 909815091028377632) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 774704900767809564) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 112158642487372) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1130525565012131902) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 972885278631592004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959241) (lf 94564442800168) (lf 5972959241) (lf 5972959241)) (node (lf 1548461) (lf 1117019159479009382) (lf 1548461) (lf 1548461)) (node (lf 119311441764553) (lf 6789149491433807593480) (lf 119311441764553) (lf 119311441764553)) (lf 3293467))) (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 9150503889449974857772) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1130500273559961622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 720657311219318804) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 1116987273641295879) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 1116994970223116346) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1130534359360454692) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 6789194543922755797030) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 8855247889082935050268) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9150611997831264501844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 138002265931850) (lf 121510330671253) (lf 121510330671253)) (lf 1810621)) (node (node (lf 837755303000948874) (lf 1116994970222805032) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819341497) (lf 1103472077786349576) (lf 12819341497) (lf 12819341497)) (node (lf 14832803997) (lf 7305793433487435923464) (lf 14832803997) (lf 14832803997)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 8855473077860397006892) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 137999044395034) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 882786896194338836) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253963) (lf 109960491778120) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 9150503904843137646664) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 138001460477994) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1071947978162110502) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 954848890023739420) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577454231) (lf 7114326106) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415303) (lf 5460866824533992112136) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 121506840682645) (lf 1117010363385823272) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 137997836943368) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 5534689831825006821388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473717))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 1080962874132348980) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 137999447048224) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205353373736) (lf 82470352060438) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1695879) (lf 126450683084811) (lf 1695879) (lf 1695879)) (node (lf 11215841098488869093392) (lf 8855464086054305038408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192781) (lf 138000521297968) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 7969885253729721565240) (lf 2040053) (lf 2040053))) (node (node (lf 1543675913) (lf 1026906485403975708) (lf 1543675913) (lf 1543675913)) (node (lf 16711622837) (lf 126450951569504) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 5903633718300100444168) (lf 66526426882133) (lf 66526426882133)) (lf 3326221)) (node (node (lf 4228112411) (lf 1117018059967332392) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1130525561656688652) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 8781316788803793485836) (lf 6913040483) (lf 6913040483)) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 10625756950164884652048) (lf 837764094731173932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7822338331541218279556) (lf 1103500665894404116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 7969876222341210996748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 109960827576452) (lf 6442778631) (lf 109960827576452) (lf 109960827576452)) (node (lf 58827831894059) (lf 918836587021303866) (lf 58827831894059) (lf 58827831894059)) (node (lf 927853687049044106) (lf 1130507971080994852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332567638062) (lf 6789149506826970382372) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456905) (lf 1026906483658653724) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1130514570298343492) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 108858631127110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 32437673631771) (lf 1080958476085461032) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 1117024657037197418) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962530504) (lf 792708304429465608) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3490077))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 963864886713696300) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 1130511268676403222) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 6494001592850987663380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112710479126669) (lf 918836587893719098) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 1035930175990972474) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1130504672680280102) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175186156) (lf 7305739406784581795878) (lf 16175186156) (lf 16175186156))) (node (node (lf 7748434236364146507923) (lf 837755299711893532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 117654858448982) (lf 12819308723) (lf 12819308723)) (node (lf 9003002017000365523092) (lf 1130534361910591562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523604031)) (node (node (lf 18143888236557) (lf 109957605818408) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819243169) (lf 1130500272620437512) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 882780300735184904) (lf 53332690034775) (lf 53332690034775)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 94566456573996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1130511268944838682) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 6789122477532624715798) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 963880277460566088) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 16844980266) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 6979977258) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 963856088607408156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107989974287270038) (lf 1117018059967332442) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (lf 3350935)) (node (node (lf 121506572181645) (lf 7114276904) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 14967029918) (lf 6124985642184786214924) (lf 14967029918) (lf 14967029918)) (lf 3162431))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 1116991671688233012) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 1130507970812559392) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355938164155175485482) (lf 7969714100451206758426) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7600842271574581133446) (lf 136347495694347) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914660876304) (lf 8855473093253559795784) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901283135817486237712) (lf 1130514569493037112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7969903268128231079992) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475607) (lf 1080949679992946716) (lf 3825475607) (lf 3825475607)) (node (lf 1414164371814629402) (lf 136347495776352) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401673) (lf 675614717875765256) (lf 5973401673) (lf 5973401673)) (lf 3260687)) (node (node (lf 6375858207) (lf 1117019159478976552) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 1130485979774369812) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 6051225687487578062860) (lf 15369789635) (lf 15369789635)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 7822320301741961707564) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 1130534358286712852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 6789077440436839301140) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 131948911853575) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 963872583295090746) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 1130512369127571492) (lf 113263322349706) (lf 113263322349706)) (node (lf 131957436235982) (lf 6789194542823244169252) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869908) (lf 1117004866230616140) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 1130534361507938372) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056429) (lf 1071967769371410506) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 1026919677798285352) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1432179320012783646) (lf 1130480481410842632) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136354006221000) (lf 792708308187611144) (lf 136354006221000) (lf 136354006221000)) (lf 3293473))) (node (node (node (lf 1597579) (lf 3391845) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1026915279752134700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 1130522263792844822) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7231952420594004721684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 102263910301754) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 1080966172667363386) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970472097464460) (lf 1130514568285077542) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175169712) (lf 8191183122324250886182) (lf 16175169712) (lf 16175169712))) (node (node (lf 5704687637) (lf 9150485866255372320796) (lf 5704687637) (lf 5704687637)) (node (lf 12819308695) (lf 1117010363385905238) (lf 12819308695) (lf 12819308695)) (node (lf 52232775720983) (lf 138004682096720) (lf 52232775720983) (lf 52232775720983)) (lf 1040497)) (node (node (lf 1279038238836817932) (lf 1117002666804314152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466222612656) (lf 1130511267736879112) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825498701855) (lf 909801896888844296) (lf 69825498701855) (lf 69825498701855)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 9150422829054728552500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1130522264061280282) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 6789149499130388987926) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302673) (lf 117654187327499) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 109957605965896) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 138004682096682) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7969876242132420296752) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 85769021243420) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 126452293746778) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 6051198663690790535176) (lf 135804116066455) (lf 135804116066455)) (lf 3260681)) (node (node (lf 8117414155484147122316) (lf 125351037239336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385)) (lf 3309887))) (node (node (node (lf 1368199) (lf 774704907143184412) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 9150611980239078457396) (lf 57727112241161) (lf 57727112241161)) (node (lf 972888033719779464) (lf 1130522264463933472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676941) (lf 84669375315994) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 9329164384) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 109959619362888) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 134702523285560) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 972878681561825336) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155863) (lf 1080949680932519964) (lf 5973155863) (lf 5973155863)) (node (lf 1126004373065261210) (lf 136347898544224) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510288981) (lf 720650714149552136) (lf 6510288981) (lf 6510288981)) (lf 3211543)) (node (node (lf 14966595743) (lf 8456585256) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 1130491477332590612) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 720652911562194956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 918828888023990316) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1103472078725873686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 7969687075554907602964) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 900814492802809900) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 102261695660090) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1130522264732368932) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 909817291662245924) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 774704903854850076) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 1080980466318393428) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1130525565549002822) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 1071975465952804952) (lf 2007261) (lf 2007261))) (node (node (lf 102815008792731) (lf 102260621656104) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564859) (lf 1130485978969063432) (lf 1564859) (lf 1564859)) (node (lf 1558297154224275482) (lf 828737103596027912) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211559))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 94566456492076) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1130534358420930582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 8191183112428646236180) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980976582794) (lf 102263910547514) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1080966173606936634) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 137999850209318) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 909818391173873702) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 8486421093999130017820) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259559) (lf 117656200757334) (lf 12819259559) (lf 12819259559)) (node (lf 119311441748167) (lf 138003608305758) (lf 119311441748167) (lf 119311441748167)) (lf 925793)) (node (node (lf 121506840682651) (lf 1117004865827602472) (lf 121506840682651) (lf 121506840682651)) (node (lf 103366442483872) (lf 1103500665089097736) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451359) (lf 1071931485487497224) (lf 69825364451359) (lf 69825364451359)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 918833288486420532) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745221) (lf 1130534358689366042) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 828744801788035094) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 7114276871) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1080973869248675912) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998051014) (lf 1130514568956166192) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 7453367412465659838520) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 1116978477548699676) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 136347898544218) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 6789068426640514777096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 2214846487) (lf 136347495694376) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 1130507969470382092) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338081) (lf 666609716033650700) (lf 6510338081) (lf 6510338081)) (lf 3195205))) (node (node (node (lf 4899282953) (lf 85771235967004) (lf 4899282953) (lf 4899282953)) (node (lf 31338833158153) (lf 9150666023434607001652) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1130534359092019232) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7969822190140798730272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1117024658312331376) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 9150539935839179931724) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1130512370872401982) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 891820485338775620) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825377289) (lf 900814488306286632) (lf 3825377289) (lf 3825377289)) (node (lf 12685107381) (lf 9150666049822886068324) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769417) (lf 7231862342004387381256) (lf 66526963769417) (lf 66526963769417)) (lf 3326231)) (node (node (lf 12819095703) (lf 6862999537914772619308) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 137998641741844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727339044) (lf 6789149493632830849036) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440973))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 2214846493) (lf 810742499382820908) (lf 2214846493) (lf 2214846493)) (node (lf 125907840311429) (lf 1130512368053829652) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820260036) (lf 7453313345080875483148) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900799099506311300) (lf 94567328481320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128457) (lf 9150485882748046737466) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 1103483074781839396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324271) (lf 87967910199328) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715085) (lf 900805692213231644) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 1035940071327137868) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 138001460822078) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543862660726840) (lf 909835983359918150) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5973155873) (lf 1026915279751708712) (lf 5973155873) (lf 5973155873)) (node (lf 1548445) (lf 9150666050922397696102) (lf 1548445) (lf 1548445)) (node (lf 136903762043093) (lf 7969741112153366380552) (lf 136903762043093) (lf 136903762043093)) (lf 3326235))) (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 1017911383462019235) (lf 9150539918246993887276) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 118210990497987) (lf 1103483073842315286) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 6125057704176870785044) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 1116987274916986924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 102263037886522) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 137999849701414) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 792724800862027814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 9150666041026793046100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 1130522267282505802) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1126034063100707004)) (node (node (lf 837756402512576650) (lf 102263037575208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819341473) (lf 1130493675550572552) (lf 12819341473) (lf 12819341473)) (node (lf 14832738461) (lf 7453367386077380771848) (lf 14832738461) (lf 14832738461)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049378) (lf 1035922480751755308) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1130500273828397082) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 909808493958610964) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385035) (lf 1117002668079775816) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 954873078608461896) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 138001863180330) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 972878680487821354) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 8855392004271011168284) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577257623) (lf 131948912312410) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 5682227753418909384712) (lf 119311441649815) (lf 119311441649815)) (lf 3252619)) (node (node (lf 103914654638221) (lf 117656200593448) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 1130534357481406472) (lf 13356277955) (lf 13356277955)) (node (lf 105785658223678075989245982) (lf 5682263784414951669772) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 1116991671688183860) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1130500274231050272) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 8191327228716233981974) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 131950724382816) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 9150611991234194735176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 1130534360165761072) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 891813888269008952) (lf 2007269) (lf 2007269))) (node (node (lf 3825393685) (lf 1035913683316555804) (lf 3825393685) (lf 3825393685)) (node (lf 1531963) (lf 1080990361923141728) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 6124994647185017716744) (lf 5973401685) (lf 5973401685)) (lf 3162383)) (node (node (lf 6375596059) (lf 125352782102568) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 137998105378828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 7231799293808627335180) (lf 7181475939) (lf 7181475939)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 10805829789) (lf 8855274919476792344620) (lf 10805829789) (lf 10805829789)) (node (lf 8412634141899923931268) (lf 1130525562193559572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820014244) (lf 8191264172823892541452) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 106507) (lf 9328918568) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 9150539925943575281722) (lf 58827831861283) (lf 58827831861283)) (node (lf 927853687049044106) (lf 1103489671851704356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 110621361578709332299202606) (lf 747687705076613156) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879587985) (lf 1035913683047612444) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1117004865827848268) (lf 1482805) (lf 1482805)) (node (lf 1531272257522516036) (lf 138001863278660) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 972886378143219782) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 32437539397651) (lf 1116987273641295912) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 131949851967594) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 828737101985300488) (lf 119311374647496) (lf 119311374647496)) (lf 3522845))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 1035922479141044268) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 1130512368188047382) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071983720075411622) (lf 6789149498030877360148) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 102263641817146) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 8855473085556978401338) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 1130507971215212582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507124990128) (lf 7453313359374526644262) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 1117010363385856086) (lf 12416606375) (lf 12416606375)) (node (lf 9003002018649834291348) (lf 138003608223824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826438225983)) (node (node (lf 15944730714125) (lf 1026930672914726952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685090993) (lf 1103483072902791176) (lf 12685090993) (lf 12685090993)) (node (lf 53332690034767) (lf 891787498379329544) (lf 53332690034767) (lf 53332690034767)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3539307) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682631049348) (lf 9150666019036560490540) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453641) (lf 1130512368456482842) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227497) (lf 7969714098252183502870) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723245044590002182) (lf 112159515197516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 963880277863219272) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 138003205521450) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 118754235842602) (lf 2056439) (lf 2056439))) (node (node (lf 954862087049461892) (lf 963856090620674076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675349635222) (lf 125352782102618) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 118211661586583) (lf 630578719991365640) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 6936696433977169445004) (lf 131948912263208) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 14966964382) (lf 666609713483513868) (lf 14966964382) (lf 14966964382)) (lf 3211583))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 98964503003188) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125705) (lf 1130512368859136032) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177957) (lf 6789149501329412243482) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 136348770959456) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9150620998433449492552) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 138001057972280) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 909828286778523704) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959255) (lf 1116978477548781596) (lf 5972959255) (lf 5972959255)) (node (lf 1414162721943142426) (lf 8456585312) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901719) (lf 5903651732698609958920) (lf 8120901719) (lf 8120901719)) (lf 3293455)) (node (node (lf 10805829787) (lf 126452293746728) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 1103466581033435156) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 693631311247785996) (lf 15369789603) (lf 15369789603)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 8486403088396713525292) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 131948911853579) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 102261024571450) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130514568150859812) (lf 1679437) (lf 1679437)) (node (lf 131957436235950) (lf 792723701350400036) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 11363446580124630417428) (lf 963886874932985940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531272257522401300) (lf 1130514570432561222) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056413) (lf 118754235842640) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 1080962874132037672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070832476190) (lf 1103463281693196296) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136354006204616) (lf 7231952413996934955016) (lf 136354006204616) (lf 136354006204616)) (lf 3326241))) (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 1035922479141093420) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 1130525562327777302) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 7305739396888977145876) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 1026922976333217799) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877965025420) (lf 1116994970223198266) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854107422429315212) (lf 137999850012710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 828753597881057318) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 900805695837372444) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416508055) (lf 117656200675414) (lf 12416508055) (lf 12416508055)) (node (lf 48934106488855) (lf 134704670769240) (lf 48934106488855) (lf 48934106488855)) (lf 1040481)) (node (node (lf 1279039888305586188) (lf 109959619084328) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466222612640) (lf 1130512367248523272) (lf 104466222612640) (lf 104466222612640)) (node (lf 52232909938767) (lf 7969903241739952013320) (lf 52232909938767) (lf 52232909938767)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 9150485879449511854132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933703852101) (lf 1130525562596212762) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642313) (lf 7969741119849947774998) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 9328918618) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1117002666804461640) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 1130504673351368752) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 96764003221552) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 1080949679992815644) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 131948912394330) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 6124985639985762959368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 8117414157133615890572) (lf 126450683084840) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 137998104870924) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (lf 3350935))) (node (node (node (lf 1630343) (lf 837755301926486044) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 8855473082258443518004) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514207752328) (lf 1130525562998865952) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906676909) (lf 7231862355198526914592) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 126452293746699) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 9150666034429723279432) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 138001058168888) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1071957873766760504) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214764553) (lf 1116978477951549468) (lf 2214764553) (lf 2214764553)) (node (lf 1126003273486450842) (lf 8855473108646722584676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 10671579287) (lf 1117024657037197352) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 1103472078591655956) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 7969714092754625363980) (lf 1876069) (lf 1876069)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 918828888426643500) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1130493676490096662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 6789122476433113088020) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42333143965709) (lf 1035922481624170540) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 1080966172667232314) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1103503965503078436) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 90166933454884) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1117009263874228308) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 134703462809670) (lf 121510599237829) (lf 121510599237829)) (lf 2007229)) (node (node (lf 6862900449933387776138) (lf 1035930175722176552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 1130488177992351752) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154224209946) (lf 7969822176946659196936) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9150611975841031946284) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 1130491477735243802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 828743702276407316) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 918844284475113544) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 1116994970625966138) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1130534359494672422) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 918820093004709916) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259543) (lf 1080981566769725526) (lf 12819259543) (lf 12819259543)) (node (lf 119311441748119) (lf 1130534363252768862) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 86322065875085) (lf 112158642372648) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1130522262853320712) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 8191327221019652587528) (lf 69825364418639) (lf 69825364418639)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 954862084163272756) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 1103472079396962336) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 7453367393773962166294) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1695883) (lf 131950724382810) (lf 1695883) (lf 1695883)) (node (lf 1071961176731410598) (lf 1117002666804510792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535523156041) (lf 138000521101360) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 882806687403638840) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 85770363469852) (lf 14429708439) (lf 14429708439)) (node (lf 1515701) (lf 1035953265466703968) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 7453151213295266594824) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 4228128799) (lf 8456503336) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 7969660049559096819724) (lf 53332287299617) (lf 53332287299617)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 1116978478823964700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 1080962875072053300) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829979623499) (lf 1103473179177041956) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 828750299346173984) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 136348502573176) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 963882478899740748) (lf 1482931) (lf 1482931)) (node (lf 14430150867) (lf 1130514569895690302) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 909834882237677636) (lf 2023655) (lf 2023655))) (node (node (lf 5972860937) (lf 954857684640038952) (lf 5972860937) (lf 5972860937)) (node (lf 12685107373) (lf 1080989263351119972) (lf 12685107373) (lf 12685107373)) (node (lf 6510288969) (lf 738665112659066888) (lf 6510288969) (lf 6510288969)) (lf 3162395)) (node (node (lf 14966579351) (lf 7822230229749414133804) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 1130500273425743892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603336999258325028) (lf 909804095509184524) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 7379535393577343860780) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182341) (lf 1130514567077117972) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260004) (lf 828739302619283468) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 109960357789828) (lf 102258474024967) (lf 109960357789828) (lf 109960357789828)) (node (lf 57728185999369) (lf 918836584605384762) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385855918090) (lf 1130504672546062372) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332567834702) (lf 972865487422292000) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11879456909) (lf 85767947091996) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 1117004865827766348) (lf 1466531) (lf 1466531)) (node (lf 963886882651390098) (lf 1130534361105285182) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905708437720) (lf 8781560015069509140550) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5973155849) (lf 1035922479140667432) (lf 5973155849) (lf 5973155849)) (node (lf 12685058221) (lf 1080990362862747750) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 747672311913824264) (lf 136903762043081) (lf 136903762043081)) (lf 3375389))) (node (node (node (lf 1138823) (lf 3277151) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 8486466138791496826924) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1130504671606538262) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 6493992585651732906004) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 1116991672963498036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9150611983537613340730) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1130500274633703462) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161873) (lf 7010591501604692099110) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 837755298638151708) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1117009264277127252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 1130525565817438282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523735135)) (node (node (lf 1286173) (lf 918844280247222312) (lf 1286173) (lf 1286173)) (node (lf 12819308721) (lf 1130494775062216712) (lf 12819308721) (lf 12819308721)) (node (lf 121510263619740) (lf 882780299124572168) (lf 121510263619740) (lf 121510263619740)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3359083) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1080958476085968940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1130504671874973722) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273269289) (lf 909808495569223700) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253959) (lf 112159514902604) (lf 253959) (lf 253959)) (node (lf 4228243499) (lf 9150539933640156676168) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 138001997414442) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 101162049536042) (lf 2007267) (lf 2007267))) (node (node (lf 810733704834072708) (lf 9150539909450900865052) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 855785096216887446) (lf 136347495694426) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 5903588682303826657288) (lf 135804250415255) (lf 135804250415255)) (lf 3285391)) (node (node (lf 121506840682637) (lf 6443188264) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 14967029966) (lf 5903624713299868942348) (lf 14967029966) (lf 14967029966)) (lf 3522869))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 1026919677798645812) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 1103483074513403936) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545429098570) (lf 972859989864153110) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 136347495694343) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1026930674659786824) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487368) (lf 1130507972423172152) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007253) (lf 8781541992974418231352) (lf 2007253) (lf 2007253))) (node (node (lf 5972877333) (lf 8855473069064303984668) (lf 5972877333) (lf 5972877333)) (node (lf 34638576050203) (lf 1117019159478976608) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 6789077433839769534472) (lf 6510288983) (lf 6510288983)) (lf 3211535)) (node (node (lf 4228112407) (lf 126450951569448) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1130534357749841932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3391829) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 9150422824656682041388) (lf 10805813393) (lf 10805813393)) (node (lf 8412670170696942895236) (lf 134700107366420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 76972793921548) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 126452897726504) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 963872580879171642) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263389532298) (lf 1130511269615927332) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507192058063) (lf 8781397866791225835556) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 792721505079361672) (lf 85769020833820) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 31339638464533) (lf 112158642618444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522515988) (lf 1103500669115629636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905573990584) (lf 111057654382666) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 50031738724379) (lf 94566456066088) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 136347898544234) (lf 69823216705583) (lf 69823216705583)) (node (lf 136354006221012) (lf 74772159741960) (lf 136354006221012) (lf 136354006221012)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 1080958476085837868) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 1130514567211335702) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108012517094375590) (lf 828743699055067156) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479093893) (lf 102263910252602) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 9150620990736868098106) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 1130511269750145062) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 828753596270444582) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3557007381) (lf 900805693421453340) (lf 3557007381) (lf 3557007381)) (node (lf 12416606359) (lf 117656200626262) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 16442523728) (lf 1761367) (lf 1761367)) (lf 14093884494345342271550)) (node (node (lf 18143888187405) (lf 1035937872303685672) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685025441) (lf 1130504670667014152) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701915) (lf 7969885227341442498568) (lf 69825498701915) (lf 69825498701915)) (lf 3457325))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1080958477025542188) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1130514567479771162) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 720658410730946582) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187979) (lf 117656804606038) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 9150548940839411433544) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 138003608223786) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 122052770775082) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 85768350154780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974287171734) (lf 126450951569498) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976533143) (lf 5534689829625983565832) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 8117414157133615939732) (lf 136347495645224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161600707) (lf 1130491476795719692) (lf 14161600707) (lf 14161600707)) (node (lf 122609909481630) (lf 6493920523659648335884) (lf 122609909481630) (lf 122609909481630)) (lf 3244351))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 1026919678201331764) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 1130514567882424352) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177933) (lf 7969822186842263846938) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 9060728928) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1035937873914544200) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 1103500668310323256) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800679) (lf 972878680488017976) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825393673) (lf 85770363551772) (lf 3825393673) (lf 3825393673)) (node (lf 1126004373065261234) (lf 1117024657037197408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332287332425) (lf 6789122469836043321352) (lf 53332287332425) (lf 53332287332425)) (lf 3326223)) (node (node (lf 10805829783) (lf 131948912394280) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 1130488178797658132) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 693631313797922828) (lf 15504007363) (lf 15504007363)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3539285) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 8855337969871575646252) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 1103469879702585366) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 675621314945531924) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 136348770959400) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1026922976333479994) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 137999715794980) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436039342) (lf 828752498369429540) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1812127763) (lf 7527046286976412385308) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 9150548947436481200212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307530389) (lf 138001997496390) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056381) (lf 130849266532432) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897477251082) (lf 1116991671687872552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1432213954964602910) (lf 1130484879457419272) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 52232909840411) (lf 7305739390291907379208) (lf 52232909840411) (lf 52232909840411)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1080958476085887020) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 134700241584150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 828743700665794580) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 102263910383674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763625100) (lf 102263037968442) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 1130522264866586662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974931) (lf 8781478932684030279718) (lf 974931) (lf 974931))) (node (node (lf 83418980840616371454885892) (lf 918820092333621276) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16577405095) (lf 1026938371241181270) (lf 16577405095) (lf 16577405095)) (node (lf 52232641372183) (lf 1130534362850115672) (lf 52232641372183) (lf 52232641372183)) (lf 991345)) (node (node (lf 88521223397525) (lf 954875276826345512) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222547104) (lf 1130514566271811592) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364451415) (lf 972852292208951304) (lf 69825364451415) (lf 69825364451415)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794660253702) (lf 900818889976905780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 57729796874309) (lf 134700510019610) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 7453313350578433622038) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 126452897726554) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 109959619231816) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1130507971886301232) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 7969849224932702535736) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 1116978477548650524) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279119913) (lf 8456585306) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061571222) (lf 666607514460258312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 1302559) (lf 7114326056) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1130500272888872972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338129) (lf 7305577262904345001996) (lf 6510338129) (lf 6510338129)) (lf 3547567))) (node (node (node (lf 1122313) (lf 900805696709787676) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 1116991671688314932) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303624) (lf 134700912672800) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906480301) (lf 6789149504627947126816) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 136348770959466) (lf 2214731785) (lf 2214731785)) (node (lf 16174686353) (lf 1080973870188331080) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 1130534360702631992) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 891820483728162884) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475605) (lf 810742494416699432) (lf 3825475605) (lf 3825475605)) (node (lf 1126004372998078618) (lf 9150621013826612281444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 6493992579054663139336) (lf 5973385289) (lf 5973385289)) (lf 3277079)) (node (node (lf 12819095707) (lf 131949851967528) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 1130493676355878932) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 6789140486433576091660) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 8486421102795223040044) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821732469624815622) (lf 1130494776001740822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127008828350631) (lf 720657309608706068) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 94567328989228) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 1116994970223067194) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104516) (lf 1130525563267301412) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 1071946878650482724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 7527082315773431414812) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1117009263874277460) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 138001997692998) (lf 121510599237781) (lf 121510599237781)) (lf 1941725)) (node (node (lf 711654513434574986) (lf 102261695397928) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1564847) (lf 1103469878763061256) (lf 1564847) (lf 1564847)) (node (lf 1558295504352788506) (lf 828737105206640648) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1026915281496997932) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1130493676758532122) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 8781478922788425629716) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 253969) (lf 109960491647048) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8412634141893413404744) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 138000520839210) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 91266445082662) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 12013854871) (lf 1117010363788755030) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881991) (lf 134706147213416) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 121506572230797) (lf 1026937269984591912) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1130525561388253192) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 972852293282758664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583015338118) (lf 8855392017465150701620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 1130493677161185312) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 882787995705966614) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1302663) (lf 136348770959450) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 109959619280968) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1130522265537675312) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 882806689014251576) (lf 1728691) (lf 1728691))) (node (node (lf 963857191810515078) (lf 1026906484061798428) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622837) (lf 1117018059967332448) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 7969660047360073564168) (lf 53332287348821) (lf 53332287348821)) (lf 3260685)) (node (node (lf 6375612447) (lf 1035953265466703912) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1130514566540247052) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738332016672) (lf 8191020978444014092300) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 94560953106439) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 1116991672091082804) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 1130494776941264932) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 882793493264105504) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 136347898544139) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 112156629221452) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 138001460625470) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 972885277557784644) (lf 2023639) (lf 2023639))) (node (node (lf 5973155861) (lf 963864884028997672) (lf 5973155861) (lf 5973155861)) (node (lf 12685107357) (lf 1117018060370149476) (lf 12685107357) (lf 12685107357)) (node (lf 8120967257) (lf 8781388844198808289288) (lf 8120967257) (lf 8120967257)) (lf 3195163)) (node (node (lf 14966841503) (lf 810742496966901804) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1103483073708097556) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497681061) (lf 76971182997516) (lf 130307497681061) (lf 130307497681061)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p40517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac20d4fdf819a1fce3bf874790d21d9a3a1c4d10b9900360ca877f0f021d0c3a387670fe6033400684829fbb3f1c63d8fd719ee05dc0c08c13178a015450a80808ee31dc43b64a158e2e285243ac7170e2a1c4404a809703a221ec14488749fb71c447ecc09703413ee67dc81ab012a2f9a7ebc6d90d9a01c4039834c9f8f3f1c0378bc507523f5463d4fc787523f1c1d38ce49f8f334c061829919460a6c5f38c7b1f8e2f147eac3331fa305a461d4fc780ba3eee08180809e9b07dc7d94a3f81022f124ffc77713f721443cf489d90ce1d32061c9fb06ba27ec1d38ce50186227409b8ca304c20cc465e49fb8186227467b89fb026e328c13e8d4093f733dc061889d0e2e1b64362832106460184123821b197a09a41378bc51ef633924bfc0570101220604c8f4c8ee30944122c7490f41030e36b86cd131e260412280c303fe07dc69e8c5b0b6e165c4bf8d2b1eea156a063c0530101030e1228c3b13121c444bc8cd30516030c67b80c70e7b05ac63d40c393121c444bc8cd3051621fc44180c307520e9c63d8ce501fa3f1425c8fba848b26243888979110a334c145828d10fe2204441898101861c5c38a81fb049a316c0c78245120631ec0e8873d06660eea39ec1fb05a6041c0758341097232f4699825101fe0f6e3d080cd0e921db2126c7111f8d0916669871112f2262414580c6845316bc4c140c790fe220c06183ab19ca3f0469940c38186316c0f08c3b018e3f443d983410e7e32f43cc8fcb19a5031e7e78c7b0186316c0f08c3b075233dc038889d147e031c1a08cbd04c609bc6518bc500c23eda063c7170db21b140638323026f0914011824c818f1c5c38886d90d8a328c193822f13fe06444fd40c39f9e31ec0eb80c7018602fc44e8a3f0e22025c0d081a5036e069c0dc8021006a04440908c1317ce30ec02380a30eb21d6c3ae873f0e861d1439e87b50ee23f441238ca3045e08a409b801b02ce058c1ed8d37178a344c7e9c46f14313f467e78c7b019202fc1d582e319c93f3e0eb871103b2076c62d8c3b1f9b025c7e34fcb8192031c7e4c21904a13f1e09081a49f8b0b8c7e1c0cd0f66219c3b24fc182020b8c3d9873f0eca033425d84bd14413eee07e82e30f661cfc3b280cd144e173469e4fb9834e06a40d58c1317ce3e9e02d80b4944f13242628a219a423dd46954a1f931a1cc44c74a1980de021a44ec7130daa1b14513889d178a01bc4bd808708de181244ec89d144e1c4c36a86cd0d8a181c302870900ca0ccc1af8c3b048600d40b18c130a42053250bc07305ae086c12f4a1582160eea4bdc7130daa1b1402b80590c15228602c8084913b289c38986d50d8a181450c8fb9113a1aac450489d9a821b1438986d50c0a1b3431e889d0c5211a44bd48a1942e22845238a2f07f20fbc7d38a20913b285444e8a41145a0fe41f78fa7143d3ee66a087130caa196c355898a94331b5436287130c0e18140328fb9143235043898d330d5611945268bc50d523cc46724a278d9a1b1469b8a271f761c1c6a08a1908c234ca7dfc075078a3e927dec0250072090a7ddc7130daa1b3436286050e0e3ee61fc83ef149228c44528a231f4f124423e8d2a944f34dc51383331f4d3ed638a86d70d8a3ed27dbc10901013ed61fd85249f671c447d4c0970349289e7d48d370dae1b543668c3b1a8218ac5138fb18aae3ebe2ac8fad83fe3eae26a85cc944f289c29985351a7a34840ff84d50ba1289e513864512fd3ea669b83311f4f33dc3818d409f4b1b5c3668439087613542ab4fa38dce0fdc2d0852490b321643e44fa18442088c37040ab870a16940554f9f8dc6162438341b1831e06c27cec85d0f7f21ac3df4f9b8dd23e6a29cc6f3082e14e27cdc2fd06453e6637c8f8e9f2f3d4c01d485990da1ef2408c4f50a1d1b0642c86c08f131e2443088108f0f206c43687869f2b1b8c3844f9380c2091a7c8c86d10353e3e371870686e71c441b94a3f94661cd451f4f8d8f121f0643087c09f170bdc17880ea9f1300d401b85f28157083c05581d09f0f1b543638f229f0b0e143924f838b4219cc20084ac9f031b94302871f0a4925ee32a865712f53b4e01080370815382e705829f1da53dfe10e8f6a9efb153c2a4812a9ef701bc08580809ef31c8c10881f107653dde18e811d028d122e1e6848a9eeb026426783cd09253dce08c8146889f113c6db844b1b5d113e7b08db9089e36b27b8c147006a09227b7c2e51edb1e6443387b286eb1c441be83749ed71c441ba4f6981a6035c2e64f678a9e17223e5c8670f953d961c187249ec7035c07382109ec311842248db09ebf01d421c86fb086d3d76037810901053d6e3f38f5990a21dda7abc37b05fe0c827aac0dd01c600ea7a9c21d043e1b827a8c075099e10da7a7c099177e3d3626884929e970c7c0a34f498d561acc16a8f4789b203aa7a2c6cf0db6155a7a1c1f30b911c3637a870c9e8312ec2764f3f82123cf60f782109e77042479cc06f01013cde084806f1e6b11bc0414f3382320522387c6e30e1d3cc6037810b01093cbe2748f2d8fc23cae43388009e530b5434c448b8132133c2454f27976e165c5df45cb83e608422e3c5cb01ce171a792c241047200ea791c3851e431694392483390d620ca2cfc47d0b3d3c7e27f850100753c762d584f70b31139627084e5160d) (ReplayFast.packedGroup 6 0xf0c29b8422a01b185c20e4ffd80d63f2465f4feb9fde319266fc4c70996293e66d8f7519b1291e33283c30b2e1222126c0970499290e5218a470d02293a4d0cf751a35002e0398331001633047fe8341184205bc5d4810913412f6608881171e9a310a4d0c165010201545fd400b86621c5c00583ba913f31347ba8c4e8017337c061800b06623f0416b80730e261c440f88341113e2f645e58feb05322f443578be10d4a25fc5c9828113de0a244d0497f821225fa7f5c069059202447f58be120170404260901ca00b406c0664feb83c22f347ed81b702ca2f2244fc7130536227c8148a2f984e01cc8058275021225fc60e489f85360b24048807300d23fac0f0902b145e0a0413a889f0212407c7f8c4c11771227e14d8091200a03ac00f8099113e19947f8500583c205948108a378102015402b8bf6945f01a4079829b059202448028a2f01d612e406687650e7e1ecc17386a519d928be38980d70d5e33b42e686a519e2293c51785af146d401604c889f0cca33aa7f5c0730e2e1b643628feb188e3ecc7ed81b7004200d40d3820f06460204121900d190d3fae0398feb20560a048028b9d187e042402b9018a0571c4c814c989131e19f4356898a9fd71c5c36c86c51f663f6c0db8021006a069c10783230102090c7f5900d81e601247f380a305c61d6c804c8690f69337e061800b06622f5c7fe81f10682337c61180690592024466e80f509824024622900d022e03343b487450eea055c812c52f0b8d40268048cd499bf308c66a82c9012233842668cdf188a40267ed81b72011337e0f48069022e409466f502780aa020266fc1e900d2055c29b853302ca05bc66c8cdf17fa2eac2368f5d80aa3d72812c7750e8a1da406680f519b9002e19887170016408e0f883baa02f216c3ba4fcf8eea320e42d876880170b5c51f8c830436017404a807301861c5c07583bb06823fbc7e78297200e002c12f90172046335436a86cd0c52338c2158287010a2eaa811c4b900e61b543668629085602148058069203e0a041428cf4a04301a425c901f85863fcc5dc901d819a1a9480dc76d05ce1ee63a487b8a033311c622828101022e7280bd00d0102402c0f08c4705022e72805cc2705022e6a005c7130e22002c805900d202a1344357901703c230c461786a50cca2acc0c88b54a02f314462786a50cca27ba80ac7a518aa07a460a47a583c2079461a400b8016311465f87a51eea135466d900119c1404e004841c8f4b086c03986d50d9a4042005d00709721e9400550118c52097a3d2c07301023fca005c2c305c63f143d9800b00d201b439f8c21185a1e947ba8291201f19946175007811e02446214ff3820203e45dc4fcf8436017438b86d90d8a3f74191824299070b5c04a807301861c5c38986d90d8a0ac47f9833106820c8451f83bb01d63fbc6418fdd1f9e401c4bb9011061e33046138cd5188e0b24807501197fa2fac5f782c3201f078404784b900d23f140808c0902ca33b2806cc4503c2308a805cc4303c230827e7c7170e260ac41dd8fdd20163f3c803500b98463354804c16517f93f7604a81c11f4d3f3e04a8299184233047ee80b500b63f3a803c7170e260ac404a8c1d190e401c05a81c11fd5401e02d8feb82ca2fda641c3311fd6014c6415005988e09d4622500380a63ffa800c6650b2e272a7ffc07301013ff638b83ba9ff714dc0ab4ff383e21c5c19883ba8f0321443c04ff181022eda7f5c073066228fc0408c839fce320c643828117493f9e7f38bab04f633527f3c27704ea2eba7eec1c11f9f05945fd4a3f8e2e04141dd49878e220a244d2868113391cf64c4898f0d02261a061c7170e26030c51f82b1015a0e9c67b834118760eac39e40ad947e328c7ee80ad197a3f3c1328ff09f9f28fc6518cbd042a01ac06182971fd602fc0648fcf18f60eac7f38ce49fd728fc6518cbd042a01ac7ee8095015a3fac67282d319a602441628ff31ff60e9c128879d10b63f5c3b480eb097203327fdccd3058a024403581ff1a7a289c7fcc0cd1fef1da47fac7450f3a3f227f9cfdd1fd633941d58c7b015a03dc7f8cbc500a63ce27f5ca3f01861c5c38982df05613f5615f806b1f8928fe7ee80ad01860a5c153805d19a6339404882bd1faa037c0eb81ff03f607c469e8c3b18f6289c03480fd1fd632f47e2826b147d3fae7ea81fb187607c463d833102d633da44ec89d0f313fa616b834c9fab3f747ea8c7b1fde316c06182a719ca3fa45e280f900ce334c15e8091012a02b414b839f075233dc7eb82811fd603ac39f84b90f323f147e481e1197a0d0461d4fef83723f6a7f5c28101f23faa7f4cfdd00ba01bc7f44fed8f321cfc7f5c7b305c53fa605680809fcf0b8c7b682509fcb219c3cc4fd584063f7406182a700ba02b438b83bb1faa3ce45e24fdd81861c5c38982b701863f041d58c7b074e33dc0bb818118262f140308f7a9f8f21a43bf4fc18e2e1c4c15a40ad81861c5c38982f3056a030c1798ce501ae033c14b8717015a0414081848f1a6631ec1dd8bc51a563f3c1988067012632f415f826b1f81030e66980c31fba0eac672829b17ce04146698fdd07563394061829b17ce025414c8ca300ba3f1c7eb8cf7016a0704609805d02f628fa7f1c8670fc13f8625e806d03ca03343b287690e7e1d1440087e509d2)) (q (ReplayFast.packedGroup 6 0x14c02a805700b241fc7a6833303a214ac07e9005200e09847f8500597ee058460e4ff19a4a240c4be813117f53dbe03787130102035c5e8c6b30d2d29065c0873d075241b452080211e9a401c1998f6f1a4a09ac8428ba1173601840b08b9694830ccc5e88f4d200e1cf41d4906d17023dbc5208d249fab1a5434d869d097240127b7cba91c1742046314d2585b60afc0358fd509721a6c34b860f0d3a3dbc80f4c9b863e090a5e8c037005e00d439e82db075241b45c082bf049e01ac1ae8243210a26044c488831f8a12e423f869b0d2e124c307869d148a33225c0c3a9057e1c5c38a871103ae02fc3a2833306ba224404b8fb3034200d40148021023607541218fbb210a3fb47e5473d8e7e075c39e806f17a23ecc0108fb70e7e1cf45e881d71f66046c01080970e22068403787170e2a2e02647cc6f03b630ba5e8c3a9066622425c0cfbb03a91cf639e8989148309ac849473d8e7e075c06182bf049e01ac36a86cd07521d14332833311223ecc01a802106ba090c842873c912341ac60a81d918311d160eb8c6303b2076c621824d18411cf639e898f0c1e18cc33e8f7514891cfe16f808781862f4c03582c300161b54366889101fa3fc484e8a41012603343b2873f0eb21ecc40080870c661d1401e805300ae01647e08a430e7a09845e88c8f0936029a521d08320d22f523a2c00b0d9a1b544488ff101862f4c84e8a4100d603f41618093019a1d9439f87b31002021c31987690e8a1e7403787130102040c7e086af211a09b4839907517023342043c06f01fa2f4c06182c300161c4c36a86cd0d8a326c0408087020611ac7e086af0c56181483a835d14860ba409b908304c22f4264dc20317a6002c06187170e2a008402980551e9a075464d87130daa1b34356862b20ea31446988613208d326e0298fc100b2015c07e800b01861c4c36a86cd0d4a1abc692843f08da13bc275862b0bba125c5218e0b19353496012806f00161b54366808901ae18ac21c4a419fe201bc44880c317a601ac161800b14823dd48488d250112021c081805717be41c4046900a9a4b3dd436a86cd08da18ac6948d2504da184c2ee89d4948301bc5e9800b01861c5438986d50d9a18cc3578a41213e0264249848f004a0f1c7dd84b6a13f348c83286a513d209b46944a4180de1c5438980d701ba0204012805300ae01647e084b7092241cc8388a40a13b12e426084c7099a132c8488d1b213307fc2e650919eea348a7f8c89101862f4c19990911fe2030c5e983331122424407e8ba90122261c849c26d178542468499091098e132c84c909b82d230ba84ccf75212f05a4616509599923dd4663509381224202848c26b01fa261c840c1691841261e03582c3019a1da43a2879d0eca1cfc3d9901f1faa183c4c3909091232f4c03580c30586002c36a86cd21020ea48368ba104d6424c6378f750c6631b426586171122279c4f6867d18c6261c82f509380d60b0c04984c7019a1d943b4873f0e8a1ecc3ce8c6300d60b0c332901f212327cc33f82e8a11f086430b8258a11b01ac7e482570c2e331a845c85b0f39422607c80f3172541c68388c94a10f1b54366862b0e794216130826b1749420e14f829b190142061d4806f00d60b0c83f808102062f3c638808d20160a6c631507f8e2e1c54010805300ae01547a68fc1179e074462f8bf3187a06b414f8261120541ee0638bce996f216c3a84caf976e3dd45da4bd38666002c83d8bd3183e32bc0ed8cb6a0f702446524bd381da03e45d3806f17a532be0058c1f00d2030c83f82c3019a1da43a287e5195e32de1d48c60995f01a483f816902c205b45d38bf9196e01bc02a808708da11bc79c8cb1195e034c06b8cbb077e41ec3088422a0ff131c265907d99663dd46584fcf80d203347e7815697a703e40798ba7018e2f4a83dc52f0a6e174465c50798202033283bc86d0f9141d635286a11a6141ce30986171a3d2e065c08a40a0e30a64664506f9eea345a836c0fd01f22e82835c1db03c230f2804c7a720120b92834c29917a1419e36c86cd07520d32832ccb30c2e3452831c8690eb541863888b5915760a240c8905f9f860b9282ecc41189e185c7ba8c4ca0b7345c80d8d2c8e4f1c9c5ab505980ba02d282bc8690f4d320e641879ca0ab01ac80f501b89aa3d9a5c0c71120362e02829c67d16a529166598bb7203e03e47b74a419482291433e8a42a0a307640d580cd014a413e3b288670eb1413602f80b8a097025402980b4a0931c44558867d1555411e3888b51155a063c4b3504580e2020c821c7170e2a4106029805503a5407626384cb1a291d26820901f0f4240f43a48bb70fd24072820c711188232cc33283c315562d3c20e8191207f1fac3a5c0cd0e961dba81ec7990f421cfc3a4874d0fd2404a81dc74520731da406650379fe60b0c38890071886331c6658ba909961a945a88aad032240d606687650ed21cfc3a2874d0fca404e809807ca067033420e87692063216c3f2502b83f6093417487b30e7e1d943cc80cd04ae40aa817c7a110561fa2816c06b00da32c2814c09105861c4481484c10d4a2e045a88aad05120b943d9873f0eca1e64066901f205706446205029996a345c80f84cb0f421d243f4841d08420f0c2978d23204313442e8501f8432094a80ec3c30839406e1448aaca033) (q (ReplayFast.packedGroup 6 0x23e62d58b608b5b024414741a18342021c2d6824d0e2e1b64366871303da3fbc81188f906951e4e34787130d550686043824d0f26257c60e85ad012e1c440f681a1036e058c5fb495f810e025c388894312be090c2d681ed034206dc843495f849a1b64366803504363d341a84943812e1c5c38a87110042018402e81a3034a07b40ea48f987620ad23c9c087012e275c38b86c50db21c4411387930b5a07b40d08fef036e0c9c4a18a790456292a3c9c73113ae089c043824d012e01dc38b86c50db21c442d681ed03423fbc0db83270f2623e4115894306c229224a1c7170e260ada47cc36114ed1e4e36c86cd06960eac7f345ad80ce021c126809713ae1b64366871112860d844af81d703ee07e41a8807917de2d5c47c8c7302ea05a45f5902b186a308408d82c703460e5c0d387d310561db43c980cd0b5a082a639c06718d631d463182c7072e1f4c415876d019a30ce25f84c5099241bc6374bef849a01dc6398c3303ee07e407380e50d9a1b5c8258c1918d631d40b1872d17e62fbc63d504b849a01dc6398c3303ee07e407380e50d9a1b5c0ba816917d640ac61a872d18762fbe34d86250ab6163c2c9852108e9257e04385b98e2e025c38881a10e2a3ecc08d81d5013609342dc4943810e093404b87170e2a1b643668711069611fc0fb81a103aa026c2dcc5b917d620360ba8c18810f275c38b895f188a412c0438b9d050209ac6238c41040b0cc41db4087a09630f44af8c4512862fbc38b87150e2601bc02a80811f7603540e8880d18a2316c35786a512d608141dd8087076d412e4a18bef20962e74834c06f00aa3eda825c95f188a41fc4eb495f92862fbc4af8f2780de3c9a4afc9d7173a257c1d3904a92bf1b64366895f182a0d2c1d881691879257e4eb895f13ae0cd4825505990161f543b1504b988e0a1c62c47618f5a20ac3b04a6f812a041c153905894bb0eac622474b8e96202a4afcc4104e631624a1c12d13ae421c848836112be29dc4a18a6f18b1257e52e8b9d212204b44eb812f128630fc117906900de1c5c38a83b10216073c040897b12bd250e52e8b9d212204b4843904b0e2e250c79d8f7b076d297684889d702c605d460a8c3d066a0ec4620826b1889250e09687170e2a1b1436b806500ba14ac0e9894314ba04c44904943825e04cc4a15091825a421c4eb8c4706aa311c4eb86c50d9a0d6c3848a76a10f1c5c36286d906ba0c8a842cc350e5a30ea841c1d5034531ce6398c1903062e6a639c17102da2e82619cc3318e605a45de507f850a316283ac0d301be409a839c1f107561c5c36286d908fe3d347f78323006a00847e08242a0e3025c38881a503421c5c38a80350042046c12182a703a941ae5e98ca6a0d3311413c8c5894d31cd4534481d90d62072537c6c50daa1c4c328860714dd412e5f783a9187a05841998c1493af275c4f9485f90c2217a823c76d019940ae624824d1851408e1d58fc0a00b305423f8bea9fe3309c1268c46901f21ac40749d78e6a275a7d3c2fb06250dae17d836a9e4f042c8134bd9892633f2517c6a5156528ae30782e90d3a1a4a514c7371719287e17d8310942b33f42638d069313240c1dd424d83ea09324bec0970e22046c0de81a2920704147ee45b982d2058c5f98fef179108a616f85b90186002c1149086910b310c3328c4e84530b7c2dc800b045209a41418cba84530b7c2dc800b045232ac1368cf490df042450a45b984520b7c16d886f0b72240c655826104d6321c4428bae92070b7c1348275050231fc5d3888580ae3dba43fcf27173921c66788269197116e643886cd0db20b6c388822910de0d341269007109a1c5c16f83bb1fae263c4bc8981110a21fc4be869b0d2e03ac307869d01da083c81589030b9a16e40c78c5492fb12e426984d90b763f140808d2d1a46165c62845bb832216ec62a486f85b608a416f8713068221bc4bbc6b30d2921be38b82df07761b1436686d70c4a1c24441855b143e28bc4378977145614dc68f828319d125de16f888310de1b5c366855b0d8a1c243988a310b6e28a2441c71309b22f42438c22905be1c5c811486f99e20a0c69d484d857a0afc652481b89b2173239ec069199e331c5ec81e91ff51ad60b48ba884530b7c39e8bd305b608a435a8331101a2e9c1428cba901b01547b747c98992131483e46b586660ea41988c1f18c205845fc422985be1cf45e982db075208a435a81f71e9a093401083311ede307c6308169174d1ad64c0871112f20ea438b8715039e240c0c786b48e5f040c82542298e7a0b7c5e9872f13021c444bc83a90e2e1c5423f822900b61ad40e8818f12051cbe4c0898f09b20cc44c185af197108a64c0871112f21cf416f8bd305b611fc35a818f120608a434b46b58662310223fc11b1e9908a616f873d17a60b6c1d48f6f20da04b443f8883131226043888979131e19e41a9838d0d9a1a7435a897702860ccc4be889109ea1f242878815101a20bc436886f04521cbc35c847e8f9315742bc8f8f131911fe3e4881b06d2166415e847f20bd1ad617d83130f8e1ef43eb886d109a21c43e4836906d60af40c8905f0b7211fc39786b50ccd2e0606980d91f4d29065208b81179206a45e64b81835e06ac5f74a4197e630f40d68bce8e7b29045c0873d05b60ea416f87170e2a1b1436b8f6f0042) (ReplayFast.packedGroup 6 0x1a6c30790ab03de075c033808f220a442486d8c3307b5442610c8c62a20b023c4fd90f701ce0394806869b0c1e075c03386d50d9a03dc31784151eea441410c9095098a42d685a80cca20f08242e0510587b612fc881c4c51a4527ee4fd900d215607bc406827318f2316407380e50d361b5436687110c5e34c47ba85d91a5233442cb910186ce2a524fdd0f701ce0394806869b0c1e42ac0f781fb0f5227ec0eb8067205631ac8098d03011e03dc87f90ad07b543fe26284c919fa3dd467d50f7a15607ec87b82cb21fb0b1466150f7a15607ec65682c71949403685581fb201a438687082cd059e32b2870ccbd0596341a806d0e1215607bc0fd87a9201a32f463d8d071a7a334c4068c5b011e075c0338a27019a1d9c43487a70efe039c06980d906ce086414782971f72064c0cb80170b2e34ac7ba848f0926348424a83c71a26111c7f08d32a01b438485581fb0f5220348068cb91a063154667836721ee131c26589a19342349a87bcccf0432203462a808f03ae039c06c8067019a1d9c3b4886910b61e9c3f282950cca349c7ba84931a360ef41e3861721834304688500d899a438440681d701ce0364033900d0342401c6218885019a19947ba84930ed2417462683bd078e216c62587e52181403685581ef201a318c26690e103ae019c04780cd0ed2216c3f2900d21ee1dac4288827215607ec661872d21fa165c66450fd83ae43ee2e085d9199543e66618cc90e5a165c5a950f781ce0364033847b09260ef41e38cc5194a43dc84a500da1c2403287bc6172181403606c80e7215607ec0f784cd03ae019c04780cd0ed621443e890f909260ef47ba876910b61f9487b8c6118e231b4226900ca1ef42ac06c80e703f613340eb8067011e03343b588510fa243e424784951eea1d94433880121ee33fc67d85d9089a13a287cc1d721ee43cc67e50f78e5a43be1b38394a1cf199454d50e1a15607bc86e50ab93f642ac61043db87b6094a855c9fb0f5230d48558c1f21c2203460a808f03ae039c0728067058a43bc61d869b0c1e439c12987a110561db406690f581f630c2877c9fb183e0b143d48c352156203460a90ef185e43ce2cb87278cca1c9a877d0e1101a305404781d701ce03640338f75091e124c6168495006e00941de83c70c2e30ac0228447083a1f843f187e510ce21a442d87d90e821da41f2801b019a142408a80f701de2fac60c8bcb038205223d4c9fb03fa307c3d490e784e630e23d4c9fb03fa307c870880d182a023c0ff8c29059607cc60c80f703ae039c07280670f52094c307869b1876185c6168f75185e131c066876710d21e9c61083670cca0a52870c21918411ea60fe89fb03e6306407b880d182a023c60f81ff18520b2c0eb80670f4220ac3b680cd0f3a216c3e787a901ce039436a86cd184208641b38395052a1a0c61d869b0c5e30c47ba84bb185d27ee36c86cd02a627ec1c68350a167131c26590b293f727ec0a990de93f7054c0b490f121de438483390e713f60b1463149fb901a27ec61e50f183e607fc63549fb80ce045c4fd8c6f098a023c0eb90bb0f4220ac3b690db019927ee0eb8f7518da14dc0ab8c630eee0b144fd8fc8a1df340c8338c74a1db09cc69d50eb84320d9c874c297051d439e1398c78a1cb31540f98c3ca1c305a4630815320ce437e36c86cd06a1436613590d184e6338a7a5c0611e95432e2d889d0a17f0d9c1c950138432330a5f9c69b19c920360f690bf2026434480981ed03f2093407380e521b2234c40684cd097e132451389438d36189468b48d38d9a1b5c048809318c6332484a8f750a6e156c66585d911a52036406901303da432a406d01303da07dc12681d701b2019c38890df02de20340b48c6918d643845f982c7007e046c06681a30eca069c433875901460a5c14e894318bd438e16382bd19ad43865e7897d17e5437e0f690dd81ee436e07d8c709287086c4a18c9aa1b307e480981ed2171435e07380e50986131c68d8d3d21ab189434d50d38cca349a868c16918c1433e1678cd2a19b05a463750cb82d2318a864c16918f54306223841ca02709340fc8c35215607dc61490bf183e308416381ed183203dc0eb8067012203343b588510fa21da442d87e50eca219c3a690c1202642c461d50c78c1e097a809c0e701ca019c34d86250c1e30b461c84532025430612681f9186a42ac0fb8c29217e307c61082c703da306407b81d700ce0244066876b10a21f443b288671002039c07280df2182307410d825f218630ec34b862518721a746168c3108a643162ec84eea187075c85850c1849a09fc61c50bf83ee093436c86cd049e0d4285ec717076d42ee7e48c62a17305a463a50b7899a289a85acc8304ad42ce6378f7518d942c63968396a15f21443e850ad84e63412855c4c5099230bc7ba8c2ca15305a46354747803603343a387408f5b20ac3d650a785aa1a6a851d0a318b5429603881fd0a82057a851c36719a542862498cdaa13f078c047909e8fbb216c3ee47eb8faa1faa84fc39303261f4c41587829f3b3e7450f504fa09e033284ec76701991fce1b380cd0fe6064a795c0cd09de3cac3b2509385aa1aaa848ccbf06ce335a406c163101941fe030904b8436090a639c36703252fbe0b18c0094ef32dc3ae49d786ce0a3a4afc73915bd166e27b85ab0b35)))) (q (q (ReplayFast.packedGroup 6 0x291e60e8bd90d6a203480381d700ce054c0fd90ab1986341c16480cd0ece21a43f790ed148e33f2876c80d0f52401c5ec81d700ce307435a8d0719860b2406680e701ca037c06c901189263f441e38cf8831b307435a8415101a401c36686d7031e0634808820303de07c40f990a11852156c6618d070a6e0b24595866521fd43061648c21199e14dc5958685165d404680881fb144e0e9c613d0f302d2309a808c1a7183a2f6435a8a27101a401c0eb80671986341c63582c9035206ac0668c0317b61d9c5378b8110d2322c14b87410f4e43da60ecbd90d6a105440687a9200e075c07280df00ce3fec06687670ed21dac434885b10a21dfc3d387e5104e44bc88581ef03e6421489190c1032643b400a8115022e0a3c5f582972022240c60e829d179543060f981ef101a039c06c806721460d9c8608ccb1842333c664844d0a6e124c1de841aa10b401c38891371542066408b9084a26f428c1b38c21199e1cb429b85c4a24720348038bd903ae019c35a8ffb019a448c897513581ce034c06c87150e2602d405d802500be124c25651338e5a0e62876c6d70d9a10542ad871119a630848768ccea25f2f6435a87a9101a039c07280df01b2446c2498fd1078e312a885c80d200e2f640eb80670d6a3fec066876b10a2209c8858cd31996318c8979081199e1cb42ec85c0a26314842ca512f901a401c5ec81d700ce1ad47fd80cd0eca219c40080e701b2332c631844d2102333c2cb85d9199213a4896c495091d44ae1b39120a253318c0d48bfaa2170d9c8855127892a13a2892cc21179630745c090e9842e43a2891c18f2215404636a86cd04364042885c80d200e2f640eb80670d6a3fec885512180ce442a88fcc35181a2f8c08b81ad03252a4e36b85a90d9a10542ad871115422a4c2cb911d8a6e30ba88dc80d2233068488bc88518b544563328488a19f1cb42cb8958a183075c0f781f31842333c29b872d0b2e17127fdc2c7219d3f463b4885b0fca0ef401c8067088e431c20e4bd98d6a132c2648d3d03e607f47e88c7a8d6b1ad426484bd1a5a07cc0fe877798e205a461846b581ce039434b869d0d36183c406900703ae03640338bd90d6a334469882c7089a0334889876909d6216c24a87e5091e10741e18d288d6b2f6407380e50d36183c40680d900ce114c35a90c10eee108420e8537077a0f0c2498c2f03de31ba3bbd00703ae1f943f3885b10a21da43bb80cd058e318c62181ef1842045c7fd50c180ce039c0eb880d200e039434d860f17b2114c88a81f32182333a88ac6b500ce039c0eb880d200e039434d860f17b2114c63190c1858e03343b787eb21811ad603380e703ae203480380e50d36183c5ec8453222a43043f2885b0ed2033416386b4a10307f484050c180ce108420e852f0786171c86051158406019c06c80e703ae1ea4406900701ca1a6c3078bd908a6444c1c686970d3a16a410090c519960b1c81a8287066a33b2889c8051016216c3ea87e50ede107406683bd07860b1c888c493199144362ec8f2a97b32f6468281f103f631e40b48c3897b3289c5ec910d18d607bc614816f0762339a886ca27074e07c40fd90f398d205bc60c50a1a1e2340c0f88c7497b32f642d481ff19bf05a48554bd9944e2f6468183a7030233c25ecc45301ce039434b869d0d36183c0338bd903f605a466f4bd981ce036467f85d909de201442d87e5083a0ef41e18bd899bf080c513880d040231961d38c278302309a5f9ccb71009289e5138bf319ae07c40fd8c6502d2308a5f9ca2701ce03943898bf319be2f446724bf38f52289c65f880d188a0d9c07380e50e222fcc66c8f7519b643546728ce38cca1ca455b4481858e0d9c00b80190332120414a4bf3901a401c5138cbf058e075c03380cd0ed2216c3f280e701b2338c2298bf3083a0ef41e190a097e7039c072860f0c222fca876c5370e5a2a4a513c0e701ca1c4c5e88a26a1cb0a14229903580ce40d2513d0ed101a1ea4803800b0f92289c8788c6b1892341c6618d0303de30a408b90f321fd289e3d4800b0f9243b438b8a27216643941db50b3898e42ca872c1f321da1ea400587c9144e203480381d700ce03343b588510fa2443439690e5221f42fc667510d901a1ea4803800b0f92075c03380cd0ed621443e88396944f203480381d700ce31ec85181f31a7a289c885c0cd0ed621443e88392a183039c06c80671a4e3dd42498d1b077a0f1c86050b3a166133426581f3134144267ba8d26a1ff075c87f8cfd1eea33ec882c5371f9d43de661880d200e039c06c80670086085c00d8291077a19945ec50ed8e2e080c3d480e701ca27ec34b800b076d407680e8d21098634aa855cd0303fa30a2806c76501991ad603b8ccf03fa1ad461049fb8e261aca3e4d0e30582330a3d4d0ab03de27ec63080f7101a310404790f703ae019c3d48cb90f9203343b288671002039c072900d0d2e1a7465d8cb51867176423284ee93f743dc07380e5201a1a6c30790ab03de1ea4406806713f6315463a808f01ee43b461980e701ca1a6c36a86cd0c5e34b47ba84bb1a4d43b64fd87a921d930ce0eb80cd0ed2216c3ce901f199d27ee87b80e701ca403434d860f215607bc40681d700ce27ec6198c3d01ee227c86dd007188608641ed489f898a132444f4c3393f643dc07380e5201a) (q (ReplayFast.packedGroup 6 0x11347f047a985760b040758107197d1a0e3b48cb700f90636406818d01f631440c680fb0f52039c07287110d0607c40f98a8120de30ac4a1900f148e340c6938d3d06ce439a523d00f1856063407d8a8120de1a0c0f8871121022a6c55090a90e5a291a858ca8f0b622a52854c7a901ca039c0c680fb1502250c69950818d0607c40c680fb201e0d9c67f500f831a319607d8cca98572a040c680fb20de348c3418597031a03ec0f98d2c95031b5c34181f30d9a07bc20a855b03e2063407d90f519962a043888cff1a5a0d9c5e5c537151d2a060c680fb19961a0c0f88cff06ce1a0c0f7818d01ce43d436b81f30d9a10542ad80fb01de036403b87111a5a2f8469885970a6e114c6918a81091e129423a4683a1ba06363d4880d01ce03940c68683189a3dd486a911a8d07063440687a9200e075c07380e500ce2f2c34181ef03e207cc6398c65019a1d9c3b5886910a21dfc3d387ef0fa22e0486a8b811eea30ac51390d3022e06641b38fd19a06337e3938cfc944f30ec5138d069857330c6678bd9a162334a5c0cc2d198e33ec513c11706ce0662341cbcb031a20343d4900703ae039c07280670e222f640ff81fd18e63f445138c2b1eea42045c0877f10d21d9c34180cc970306540cb811706ce30a2513cfd117b207f40ff8bcb031a1c448078a2717023dd4341ccdf142a0d9c5508a9b0d0643225c0cd21203a13048374a27a01e3f4407280e70f5206345ec81ff18e607f45e58a27101a401c0eb80d300ce03343b388690efe1e9c3f7909717023dd4869811703320d9c85450d3985230bc2409114970333ec1b38b80a01f42045ec4fd181ca039c3d48bd921aa30aa5ecc18d0f52039c0728bd9201e31cc0fd8fd0a01f2f643d48a27031a31945e5880d200e075c03380cd201e0e9c0fd8c26a01f1dac42888270ece21a43f787a70efe401c0eb900f032e065400b90c106ce33ec6838f75222a33f2860c76b10a2209c6618c63199e334c39690faa01f075c06980d9034e403c84b90c119f631ac7ba81a9035633f46018bdb0cca016c2438495016d4306388836717022a8454d8f7521731cb4869509798f6341c7dc8367052e066400a828ea01f330c6318ccf19a61cb48834bd98f520634632880d200e075c07380e500ce2f6484b880b03f61f546398c1d8ede03325e5c18d101a1ea480381d701ce03940338bcb03e207cc35a8c7304023194066876b10a21f4460e900f1eea426c1b38ce32266349a671c3670e22338a859cc350b2e30ba84dcd3d0b2e2882807c20106ce34848998d1a983b20343d4900701ca039c0c68bcb03e231cc0eb806703e63194066876510ce200406c869721aa1a7468f8d1b1a2e11942cb84eb225a34525e5c18d0f52039c0728c1d03fe07f46398bcb18563dd486a8cdf02d242ca66fcc3b098e30ba615c1fd185531ce63982c7059233ec86a8d0698e7330c66390d51ff52f2e5e58c1d03fa07fc0c6880d0f52401c0eb80e701ca019c066876710d21dfc3d38c731eea43548408cdf0326005408b8295201e30ea66fcc1d210207fc2d4836719be31aa840d08118c531ce6168cc719f6045c6394bcb983a07f45e59097213642ce8598c7aa137063485c84c1098e41bc84d50b9944212ec6994bcb983a07f40ff909717962fae7fd90f6979730740fe9097031e069c0c68a27101a401c0eb80d301b2019c066876710d21dfc3d387ef1c162e047ba8bcb18f643c463784810cca1214149849501420a5c05d8bce9797063c0d381fd144e203480381a9035605a45f58bcb14de44925c0c1a718da06a40d58c0517ba29bc5c090e91925307660e90c1217230d2860cc1d0b2e30ac7ba90a1a13631ba615c18d1855425e3d4818d01ce039486a8c2ba12e31b260ec7a9031a3194100880d200e075c03381fb0d6a0d9c16380cd18561d943b3886710d220043bf87a717b2064c00a8295183a346c69e8f7521a53076406900703ae019c066876b10a21f440c68c1c98cb039c0728c33216e346c86b91089867435468d84bf1a2d30ae0d3818d040207ec35a82c706ce203480381d700ce03343b287670ed6219c434885110021e9c3e88bd91856346c69e8c751eea06a40d58d27181a2f8c3328b81052e0a4a615c6b5058e0d9c60ec597226628825ecc18d0f52039c072869721aa1a7468d8c6d1a3e30cc68b46b599f6340c7ba859719f9080684a8597199d0636406900703ae019c35a8bd9031a316c621912f059203320c6cc1d0d6a1c44632818d18562a6c10081ff1986341c8768a478cca33f2100cc65031a1c446158a9b1542291c35a8415101a1b54366820101861a043148a989857291c60e8c2b03fe43c40b48c28985731945238bd90d6a203480381d700ce30ac87980cc985730ac632ca47183a1ad420a86cd0dae080c0f881f32142330c68390ed1852156c29b8cfd0cca165c595418d831a291c60e8bd90d6a203480381d700ce442c63280cd21fe105436686d70ab6080486080c298cb291c60e8a27101a401c0eb876710d21dfc0ca81171852319460c510b948e30745ec86b5101a401c0eb80671856033487990ff83fe43de66182c91a0d43ce40682011fa3030c1648e0a9857307461585a903fe337c8784c2b948e289c4068201074e43cc0b48a4717b21ea407380e501be036461a8597185e124c7e883c71855) (ReplayFast.packedGroup 6 0x79404780671a4603ec07082bb019a1dac42887d11992344467e82d705a632cc66d8c2b84d6261a45dc63320ca2ac2070c5971a4603ec0138d2b216e0794047818d00ce30ac66482c9019a1da43b5885b10a21e743e880e100e622ec67e800b06820eac86690b29177348c69587130e220d9c39688bb01d643dc08686af19b61a9455d50f79a461c4463790f58bb22a92070c2c9196603848408cfc9857165c69180fb004e34ac85b81e5011e019c26d841519920b2406687690ed6216c428879d0fa2344435a908119660d041988c2b216542060338fc904de09ac67583a719b534462cb8d2b01c30d9c0f282c92265009e070802701323dd4269848f0926346c24a83bd078e344402284471a5a023c03380fb097a420415d82d505b20b6c6708cb91a0609ac0f18682a10312f407d86970d361a7430784eb1e5a43b2545c0f909864392013c0e11a4e023c0338d2d01f612ec01380e905760b5416c82db19c232e46818ccf04d608640f18a8a8f531ea43b2402781c234b407d8067004e1a5c34e8ccf210203240f187a503b2340c63a83ab0682338465c90f384d60ba47b68fc8a1031a6c30780e11a4e12ec07d808f00ce43a468190811a1a346c86a8cb91a760b1410c90f184e60f6a686c4bb00ce0f0c68650e98d36183c25d80fb011e019c16380cd0ece1da4434885b0efe1e9c3f2879d090243b468d90d5197243a469d50ed80ce3436226841c804f03846938d2d097603ec03380dd01ae135c68d844d1a1a340c667802701921e940ec8333068231d46788cb9075609bc670904d9f921e6481e900f90ce183c3d98293a01e1a52013c44d01c2349c1e184bb01f6009c04780672102107430786950d3a413425d80cd0eca1d9c433886910021e9c14950819a4e12ec07d808f00ce1f9442d8769019a413615e82c519c232e41d5834118ea05a48594d0d81c2135c68d844d0786035c06e84bb01f6009c047806703c6333c16380cd0eca1d9c3b4886710d2216c40087a70fca107430786950d3a0a4e275849508fa125c24c82931a222f8c548c2972099291e07c80ef17ad28fe07c84c90c2a4392070ca3f05b60aec07480db0b2e038435a8cfd19fe123c2498495077a291a070ca3f05b20b5415d80e901b6165c0f2808f00ce03845488f75091e124c24a83bd078e420430786930d3a43b465a8cdd1a2e343413580f90992011422386838d060332876c1e5011e019c07d84bf148e0334684876508b2219c869c80109d542060f2808f210232d466e8d171a1a09ac07c84c9088e40d2840c1e5011e019c07d84bf148e32c466c821904d60f6a548c0671a46336c65980fb097e08641358a8b819a0f6c3b2860f0f53219c34987b3201d038651f80e10f5128fe0c687150e262a4434b8a3f0132123c5458492947f2a4434b8027147e165c0c6871119fa348c4fd83ab152631bc459c5d911652a4e7c583a71fad2a460138a3f21a6165c0f2808f0d9a1c4436b84d709a63454840855b21662a4c29b85af1521434e2cb818d0e26434c34b8cc90132124c0168f8b0d65434e2698cc8947f063438a8713147e0264269848f09261a5c545c02d078e43c40754a3fa1e60b1c869859703ca009c04780672166348c08b80fb097e03343b287670ed2219c434885b10021dfc3d387e50f3a064c8768d23097e03ec06e80e301ae135c68a844d151628fc14750f38b2e33243d4809909a600b424950d380e2009c0c687150e261ea416390d30132134c247849301d61a5c1e390f1a15212da869c59703ca023c0338d2301f612fc06687650ed2219c42d88010fca1e7486990ed8d2e1a6c34e860f21ba345486a8cb31a5243a6139901ea1bb12fc07d8067089a13bc2d58420a1a7023c2cb8d2301f6079403384bf019a1da442d87e50ece21a43d3877f0eca219c4008071031a037406b84d71a2a1134545828f147e064c08880172193106c863c52f02bd2a2e03382130032086420e90c7196528fe0d387150e260a5c51f80b50176017c2564a3f9a4612fc38a87130e2212cc5ef80a1151616bc27447a98b2e1ea484a4027947e009c61a90d31a0605a463a83a902de33c2807c69d05d1203601680ea804f009c047900f0132134c2478493092a0ef486482bb05b633fc40686b4a1931c4c807809909a6123c38a8493078e12dc01690c8a1af0a64114500f804e165c51f90b319fa05a463783a9185705bc67540278b2e0d9c6158027005a038c8884a3f832201c480790d31a060ccc1a08cb919e209bc0c682db00ce1c543898d2d01f6435c51f8d26a1af34b404784bb199e0b147fc50d386ce333a807c0711856434c35a82db031a0ccc2cb8191011e1c54389900f210228fe04c84d3091e124c0758697078e0bdc51f84b6a103348c25f9080a01f01c46158597201d434e0c8859700e230ac264900f011e420404c84d3091e124c24a83bd21a60aec16d8a4719fd434e389808f0322165c26490810132134c247871509260f1c25b80712193063434b80eb2153041c359508180ce33f4691833301f633ac1a08cb3058a1dc610c826f0ee20332807c071031a1c543898cc90132134c247849319860f1c16d8333096e03ac7f0c107147d30ae1b3820106ce1ea2540c62f0d351ea62cb818d0e2a1c4c664809909a6123c2498495077a0f1c25b87a91996291e047880d81f6))) (q (ReplayFast.packedGroup 6 0xb2422684d109aa12e4047818900ce01dc36a86cd0c66448c8468cb320ca33f43a4826f074e33aa846c02709b21b3426a86d50c66319468387110cca2aac30b908ca247319401384d91a0e439416484b9011e019c0c880cd0ed2216c3ce908f2245439601384d918ca43948a7800b1985453e01384d90e264394357844d18ca341c26a81890daa1b343199036a0931c448248aaca1f70b0c1668ca6a06f019c03b8cbf194a09ac30b9036a1cb319487290fb19854396632802709b2341c26884b9011e019c6648cc3194a0eac16690e50e8a40fa8a6c3ab074e318c0c08cc0a29713446645107807e0f0c24c80a50eba216c3f29106a293135468b4c65804e063463285cca28f01cc16880ea98cb009c2688c64934b348c699866513492a0636a86cd1501319663280fb004e44ec6918ce31995269620a86d50d9a1c444d28cb4a28b0b645e8513f88b213a2632c027031a44fc63250d585b243528a1c6d50d9a0b5434d8fab0c5d45060c6913f8972173268fc2d11286435434b869d09de119468f513da0b630c286cc0670c1e43641ed40e183c6023c07050f180ce1a6c30790f11a61448626a84d91a41319663282c706ce023c0f1912095030b54540513b89b234ca883c067220d31960138c65227306343a14c65804e063455d8c651f564072632cc65059e078c013808f031a019c066876910b61f946649111198e406c26a8c210ba214fc893c1711999444603383c3222144960c685cca223332c883c44d21eb409420d4c2b859e023c0f18067019a1da442d87e5031a332465290e5198e406c26a8c2b1841439630b8d0d199531960138abb19a530ae2e881170a5e3f3a55dc18d103521c64388d15133b12ec68b4871898612f469145bb85820b2c65340e1822e3f3a013c6d50d9a1c4401380e11a7a16ec7ba8d1b220e30ac1ca8d03133e07640c88c7507560ea4670800b10e232e431986171339267e69e899f0592132c047806704321dc430b90f507b50e56615808f03c60d9c69e82c91eea346c265839519c2319469687130e221a943578abb0d022aca632d0e51a750e567ba8c651a7a346c26582c900ce03343b288670ed2216c3f2879d222201cc3b588510fa21d9c43487a710020b44696839521da183c12f8213052a1a041cc4395859202641de801909220a5424a83950cfa13aa888cd3d0592346c033908f1971441e0708ccea1eb09ac6704c659eea346c2268d2c8b7703842dd8c2b81f634b24f9ccb91a7a1b5436687111a36269631986a38c2e2aaa2ddc02701c234f469384c70d46340c66786650b76267e65c800b074e0eac4c3ccf1030231d22ddc02701c234f466782c9011e0624388877119c209ac4f989870b76267a3b8c08f00ce0eac63a83a703b21dc467846a3804e038469e8ce3199d038601380e118ca30ac4d286a301ee03ec67f906100151a8e632802701c230ac4d28d07059242dc0f2808f00ce03343b287690eda219c42d882b10021f9442986a30016335c35a8cff1ff73fec35290ff0d151a8e01390b7011e079463280e1134a341c1648067019a1da442d87e50eca219c40086a30f1e3dd43889139156e43d487fc09900ce1134883867b21fd441e226809900ce4442351c08f03ca0b240c786a30f1f33fc1d39061030233b2351c067019a1d94433878f1eea441c03380cd0eca219c400876910b61f9404c844d0d4643fe27784eb0b56125420d83bd092126960f2808f06ce43fc07d8d330e5a1c4403c89a4a1ff0b1c85b8067019a1dac42887d1226643fa888d0ed08420ef42d59127092142363088cba9857423461590cd81ee03e407d8cff19ba41861d58c7098573194013908d1a0e0b240708f75216e07940478067019a1d943b4886710b620043ce90cd1856449488890b7011e079468382c900ce03343b4885b0fca1d94433880120c2185c35190dca0c31c4c3578d070592023c0338ca7195a41ac3528cab171a0a0483051258f3a1f947fd91109857341c6588c2b19b1433601390b7011e0794632908d1a0e0b2403380cd0ed2216c3ce87e50eca219c40086cd01c23dd436a86330e22449489c90cd15622adc33d913b21eb33ec1d590f518d944ee2268617218a32b41d58c60a19b023c0f282c900ce03340c790cd224544e67ba8ffb226f33ec1d583a718da44be0c08ce8a24b444468b50cd8eca219c3c790cd220f33ec88383ab0bb231b2891ccad07560e9c88dcc61030232aa866c76d1056214c1648617219944461648067211e32d2883ccfb0756082c636508d804e1b340708f750daa18cc63281e5011e1c441b382c7220e1cb4558911101f64232888c72d216e019c688510b878e041c25b5107a1fe03ec69950ff858e42dc03380cd0eca1da43b5886710b6214440087e50fa23dd469090b707323fec699480d901a124a7fdc067089a02642db85af083613a41de8495092131960138ffb18ca330c00590fb86820eac705508d996a185c68b503b8cfa19fc824818f12c9341e0618d0698cb3fec0708f75004e42dc0f2808f00ce334c6528cc3059a319481d879d0eea0b34846873d04de30841998cc09ff7009c6328bd8872b3fec1ca4bd9a16e023c0f280671ff603343b588510fa22f62866c6a30d1942ce01f80a69a2303343b588510fa20e5245dcd2b0daa1b3438888ba81c3009c2cb8d2b216e) (q (ReplayFast.packedGroup 6 0x209c3b388690fde078c013808f22be334a684c43f00ea023c0f18067077a006467bc4390c1e01ec1ed4cbb9eea1d9c43487ef0efe1d94433874d03c6009c04780670e2232ec684836715420664002807d04de33dc891d11522c133de88083b119ed34263b58851104e1d9c43487ef03c6009c0478cd3199e1cb42e08ad70ba64254666848308d2125c6624cbb8ece21a43bf876510ce20043a681e322452f960f18027011e019c3888a8105aa1a5c34d80751eea1a743078d0917ca32e465d8ca508ca0b1c1b380cd15422a0c3b2842d10ce2a3c40085b109dd2f960f18027011e06340338711059603343b388690fde45642328d2919a2120c24c836717ca22bc08380eaa2b3019c066876510ce20048ab827304de34ec67a90c5076231e28abc067019a1d94433874d00fa001c1ed4d0983c6023c03380171a1232e465d8465194a455c16380cca2af009c047818d0eca1d9c433886910021dfc862819518c2069c89bc10d0421342600c81e3011e019c16580cd07b61d9c13988691a521dfc3d3848119a11c9e20c80271a12340c67d8f7509ae33f46838727198543ae88a8cc2a15b019c00490ad00f9342625c8419004e023c033871103c6342487080cd0ece1dac43488510fde209c8758f7522b244dc689915722be0d9c88a8aa122c31cb4693515f999e1cb42e084df090642528abc41900ce009c68484b9011e078c87080cd1a2643ac3b388690efe1dac428882722b244dc21f876910b61e7407183bd002e00640cc836722ae14bc21d860f04b1455e0f184b922ae333a689c76710d21e9c3bf81e3011e288466984811a2545660f184b91972457465e51379eea1dac42888270ece21a43f781e30972009c89b8d1322b24576396915b8bae17028acc4b9004e023c8ac4d138ece21a43f7877f03c612e406b80dd004e023c5108cd309060d9c24a84970932065c6898be7034e017c05b51599a4e445466751578e5a171289bc76710d21dfc3b2886710021d340f184b92247009c04780670012005c03e8199032a09bc1b38cc119a60ec4631820916922d0c33e84eea1d7009c842c7111a3634843968aa106ce331a684c1e30972023c26984d71a2a32c416580cd0ece21a43bf87a70fde2f74842848297bb0b2c06b80dd011e125424b84991a122f7402f8cc721d602e287ec1e3011e42162408cc68833009c04780670daa1b3420a84bd089a43f454090e10c6610646818cad1a0e079430b80cd16a62d3c3b287690cfa219c42d88010fca13bc2d891228833105487e8a8121c2113425e8027011e06240c6806703c603343b387690ed621a442d88510efe1f9441391230a5e106404c8493005a00dc0af908488331da442d87e50ece21a43f786cd082a1b5431984bd004e023c20c90ed226e419430b9115194944de3b4885b0fca12f401386cd082a1b54319841921da350665e86151a8110661e184191a4e34ac3968b52a203009c3888d3d18f6334c2ec9100a247105420d8421077a0f0c4f790651a5543f622684bd082a009c04780670daa1b348918d03195a079487e8d0721c218cc30b80cd16a62d3c3b287690cfa219c42d88010fca13bc2d88420a1fb12f4047806709a633f487e8d0d0c2a341287ec7e510b61da487e80cca24712f420a808f00ce078c89b90e109b603343b388690efe455c297915922aa038c013818d2245456604781e300ce03343b58851104e1d9c434877f004e062484251578ed2216c3f2876710d21dfc3b288671002078c06b80dd089a12f4013808f031a019c20d8421077a005c2488199032a12541b381a709d2334c10486170422318289bd13722ab1b6436683b10691454e03387670ed221a442d877f0fca433420d513783c612f40478067226e03348a8c2c7229f0b2c6524aff89322bfa89bc4d301c6113425e8027031a019c3b3876910d2216c3bf87e5219a106c876852f224630e661c8615197214dc60f4c399a7614dc61c512981c6448e0af81e3011e044408c8199032a0d9c89450cd83c6009c047801707860664632c3671991009e63290cd004d279e38986af0daa1b346588cd90c6609ac35289e697a31c4c3a4c2db17a1009e013818d0e921732872c3bd078627bc69150a183120764448834118d52e361d58cfe93df0264249478f8d3a1c4455b867f20911d2663280270daa1b3438984d509b2341c3a48cfb22921e3c66c86af00161a94658863304d6279e4f489ef0d0227da3c7cc65004e135489b874998ca009c26c8d0709aa1b5436687130e9233fc3c78cdd0d5e002c65a86330c2e09ac4f389e90cfa27b23c7cc650f1e1d26632802709b2341c26884b9011e019c3898711089a439416487490d5e42840058cfd19ae19943528ab3171a0644066876510ce200487ac73509dd428601384d90e261d243578c651a0e4394164844d09a2135425c808f0312019c36a86cd0e2218cc8148665211a03340c89049156e19fc5595029831a019c66d8cb320ca09ac814508d8ed2216c3f28ceb889a019c675474998ca009c268874921424234632802709b2341c87284d50e261c443328ab721ea2aac33f86ab156543d636a86cd0c5142363a4802709a2319484690a199fa0eac1a090a0a11b12e40478c65004e136468390e50592019c0c880cd0ed2216c3f2844d19d70f0c87a474998ca009c26c8d0721ca) (ReplayFast.packedGroup 6 0x1f9446b8d07168a0cd46738b530c1e097c10d8c8b008609ec03e4b5380ce03343b4885b0fca1134039903521da09ec1de83bf191633e410d806502f600ec08c8c02968b16a420a86cd0dae156c6148537165610843408b2e91af023c8958bd88ea3009c38884d909ae1df43a8882599f6331c3958d1a8efb078c0f28d028ea31364047806716a603345a2808f00ce2d4c06688d7089a134c20c8073004e063446c8c2b0ea20b1c67e8ce707863414143882510ce1f843be87ed083612242978537051630a40cc811102bd2096033874d00fa05ec01f8c0317b607047b147518832023c0338b53019a009c46c8c2b11ae113426982d11986332466083c3199a1a5434e8cd1050e1d44412874d10ce1f8467b482580ce01f40bd803f1ec62fec0e08bd48ea3023c03384ef100a202c400885b0faa219c3a88785104a01f42e08005071e066246cc5d911b1333622680670c1e343466887e1050e219c3a6807d030205bc0c3817b007a00fc0228c2b184233345fd8bd5198a07042908f3296a7235c22684d309b210641688027011e019c3b287670e4e219c434860f0e9a20043bf86950d3a13bc5a98d03199e33c469d8367050e0664002807c96a7134c3b4885b0fca1134013806716a631a467e8d0519ce0f0c1438cf7a196106a634c0270e22454c1b385b115412d4e269844d004e330c6608cd122a60a1c86548d789a61364047806711ae2d4c06683b1185731ac1638c6296a7235c20c844d066a0ec46358c75183214dc8a948d7804e023c03388d7019a23642ec8b459a060b1c66748d98e222a545a48b4305160e3c66148d788321134168876510ce2004393860f0d2a1a7419a90c502d230d2393c76910b61f943b388690efe343487690cd19f910660c686d90d9a10641d3834d0e4e12e43b888d71502406c67b48d7818642dc265905a8ee312e425e85cd17c91c9e3b88cb50ee210641d58b530832009c393877111b2030c1d3808f11ad2366169818d074e1a5c5498ced04de222246bc8d919d91dc6393841905a606341d580270b9a1dc46308cb90bb22d245a188d515261a5c5a2867d01851dc61d5898705a606341d3838d004e1b1436687711a0e1a5c549870911c21cc446f472788320eac46b872716a70764638472791ae106439380c3074e023c6768cb511b3019c16680cd0ed2216c3ce818116a5235e20c818d0756235c46c81d9130e3eac63648d991ae106439380c3074e0eac88d818d074e023c03382cd019a1da442d879d16a61dc47d5912e8ee30b340478067019a1da442d879d16a623643b88cce96a70e9c1d5806718d209bc85d48d9811e019c16680cd0eca219c40080270bb22d245a186810cfa42d403d90c491af106439380c3074e0eac033844d11ae03240ec8c6118d2185c137903d04ad235e393841901860e9c1d5911b08320e9c0478067059a185c85a827304de33d2393c419074e0eac047806709b2135c4c388d719da32d468b826f0e4e42d41628cca91af10641d584d9130e135c1d3802711ae346c6588c6d11b233a24c3c1e503b231d246bc41907560e9c88d84d908320e9c1d588d7130d28b61628fc891af106404788d7058a453246cc5d904de271a46bc44d00ce03343b2876910ce216c40087e50f3a235c876801904b1235e1d582d30c1e185434a8c790d3a431220cc419185633fa177cd07195a1b543668711082a185c31988d711b22d3c54c8b5301d619f45a88cc305de0a245164c2b8832009c0c68c2b0972173467b90b71a7a132c2639109210933de25c8a811eea440c6964c2b99ee106489280270daa1b3426a84d909a244ec8a48cb51a4618cc30b8b4f0cca30aa67bc419196a078c047841919ee34dc01387111a123dd46998ccb06ce2a6c85c8aa0a19f06ac86750ad8c5610f2684c0270daa1b343888633210a342430b8a9916a60d9c3968cce9a6f0b5465a8ccb059608648784cf78832009c3888cf71a5a34cc3968aa106ce332a684c0270e2234f4669872b86ce1cac5504cf783c61064047806709a6135c6918cb51a2e0f0c16580cd0ed2216c3f28727083a114c69847278c2a34c220cc41922821c9c6568419031a1734013808f09aa13642688cfb1a0e33f430b83c31a1a43ac675c7e317bb21a43f747278832063439384b9097a130425d914314411c9e20c818d0e4e1732513c099091d1c9e0f18419011e019c26a84d909a24384066876910b61f943938cb119d632ca393c08f03c6019c066876710d21fbc3d384d109aa009c393844d224234545ee84870cca331a393c08f03c6019c066876710d21fbc3d3877f0d9a136436a84d50c66134407180270e4e34545ee90fd09051c9e04781e300ce03343b4885b0fca1d9c434877f004e0634388872706ce066454c8111002e045c30b841b218e30ea393cc2b19a51066013808f00ce10643938be5144e340c6568cfb03ca01d47ba8cfd1a12438468380cd0eca1d9c43388690e9a1fbc87583bd003242b421f8cf69a130b5434b869b0d3a183c6828cc308ca0b148ac4be5897e12ec4d04a278e4e1064013871117ca43848428a27197232f43968aa106ce329265dc10d01d5289e7ba808f03c6019c066876710d21fbc01387111976118c684915f06ce2a8489181e3011e009c3b388690efe0d9c0cc811100ea06345138d370a8a057a8afc76b10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4626980e90316023c0338713198632fc1608727819a1c9c3078976872b113420a818b004e062436a86cd0e260e5435786330ea2078c0f28d07109a1a946538ce1197e185c2688b4f0cca40a2426cb5916aa1a045a8475183160e543b887130d5e009c0478067019a1d443b4885b0f3a2134056908f194e2f4c3528cab05022732426c18b072a1dc43a8808f00ce033420a86cd0daa18cc38986af089a009c426894311c232e46568cbd09a20d9c84690652091250e20a86cd0daa18cc3888ca72122339430b8a98909b062c3b88027109a23846568685197923860478067019a1d9c434877f0eca219c3a68027031209ac8ab807d0c2e001468390a30331213666b868519c91dc687090fb01591d460c58189089a0e5420a86cd0daa18cc38986af206e334a1cac0e9089a062c03384d9072a03240f28cb919c209ac8268cce872b13640c5808f00ce0e5465c8ce104d60afc0668ff70ee10e560c58751072a1dde42682c5194d0e563a880e9072a134c226818b011e019c066876910b61f943ce8777091242046594489811e019c066876910b61f943b388690fde113401383c31a1a122420d860f0a5e3f541448bd88eef019c6538cdb1ffa0f0c137841b19aa14dc1998c228ea303a4226818b011e1d423b8c0e9089a1d460338cbf194a0afc13580cd22ae403c3b2439589b2062c0138711072a32e46708d0304d6333c20cc36713350e5622684190729175e2eb84ee8833134c06b80e901ba11340c5808f00ce438c06687650e4e219c30788010d2a1a7427784eb18d212546568cfd19ae126424b826b20be2f6c5488cf8872b134c06b80e90316009c047818d00ce32fc6618ca5058209ac06691570eca1d9c8a9860f10ce21a429785370d2a1d343d9877f18421a7403e82e5225200fc020829717aa3f745fd418b831a1064168818b09721dc43a88943216e0e523a8c771097213241cac5cd1a59062e20c818b072a078c5c690a0872b062c20c839507560d043bb4395872a062c20c82d1004e22244a18cff19be332c3888750911345241f58ccb0b8233fc63986858e220d9c3968aa08b8334cc1f5c4d71a2d0e560c5841905a2009c0c68395074e0d041f58685018623842e085cd133d1a160c68697152633b44448d3087d70e5420c83410316009c047806707d6030c47085c1133e13446658d2305921a122e0c4150d9a1b5c2d4855b0b8123861ca84190682062c6184685819a339c5ee87668b83023c08b853716562cbc3428fce87d7105404786cd0dae13642ed855b199630c45ec81170a6e2cac1458fce872b062c20c82d1011e019c1ca83eb17d6033467f8d13011e019c20c82d103160e541f58beb019a009c38885c10ea30d9c550872d1a650fae033869b1996183c67f90e51a620b1c2299032872b062c047806707d6176c5f580cd19fe1d9c43487ef0316176c013808f168a0e54268913b19ce348a2edc4d91a590fae0c5802707d517063b58851104e009c36286cd19a61cb42e085db0e72318c5ad83b10e110fae3888cff0e56332a0c5c41905a201cc013808f031a1c443a883eb03c6078485083ab021a1df461480eb0ba2153c04a8099115e33ec5ed8cfd0316441a444c28711110fae1f58c2708310fae3a88419031a0fac4708a8319be340c7d58cfa99bf009c0c685cd18e532ee663854f0a7e449c6104c738e22346c6678d3d1eea0d9c8738d26950743548928d1a91c3023c033875108320b441f58c73019a1d944338801004e2a0c4708cc31a0e33ec7ba8cde95071d4420c82d100e6009c0c6871121aa347c67d8cc70bb20d9c63688af19750fae3a8808f031a019c54183eb17d6033468985cd1a05344e3b388690fde06342e68395804e023c69e8ccf072a339c69343eb889a105420c82d1224a340c01380770e22333c874836707d6349a541c75108320b440398027011e019c5418beb019a1d9c43487ef11c2330c6838ce719fa026480848e18ea210641688073004e06240c687111a26043407588af11c21cb48514d138ed6214441385a9004e1c44880872d15421704684c3670bb2318a541c44d0ea210641688073004e023c0c680670e2a1c4c34b869d150633dc635810d01d6025404c8bdb096633f4463c499118d33de46c910c9507106416887510d36183c34b869d00e6009c047818d00ce1c44541810d01d6026445788e10e4e0e3c0664a83889a1054013808f00ce01dc3888cf71856318c06683670e4e0fae4578a83091e124c1f5847499ef176486288d522251d4620c8751184f0eac1d38341184d33a626b8c2d02de33a2673c3c32229333620d80170786055c617499f933e333a5ecc71121622a8246bc2f501711d4646b875103c61df426a8cfa8ea3235c3a8802717b2330c67d8d071eea13547e84bd98ea22fac0478067019a1dac428882711ae009c38987111a2645745a9836715362a8433e86ab15392d4e66784d5198d235e3a88419004e023c38888d703c60784850877d1986341c61484d119fa199454d818b220e254c5ed81c1066a300c0bd8ce691af1d445f58027011e019c06688d70ece21a43f78b531a06341c2688cfd078643aa5a9c75117d6023c03380cd0ed621443e888d7217e2d1666784d10ed2216c3f291111991235e226875101ba10641688073004e023c03380cd0eca1da4433885b0e9a) (ReplayFast.packedGroup 6 0xb1c16a818d0e22279c4e48c51049a0694618811b1457058c60449e7804e27460c68711139b313412681a5185a046c4e5c16318092726013818d0e22121c627824d034a30bc08d899f82c6301a4a1c02709b2106426984b901ba06343888487189e349c470c24d034a30bc088910491bb041c08681d4909b009c6218825849a30843888097031a069408d877182c62fea393cfe30e99121e01381a108fa0faa20cc1e703d630d41268c5487d7024c22680670316033430787650d2a219c34e90d28317019c049903f1a19009e0c580f901f63374013818b01f603dc8304395995a341c36a86cd0c6633ec30b8b4e804f062c07d80270e2233fc6658367133601e40c5c18b07d50a4e03390f28317062c14983950832332c25c80cb004e023c3888cdd115a32d41358d2513360a244e5441987d60e5425c82930316063436c86cd115a106468b8f751a46131482d835088330e5414984c30992348c89c8d2c87d70e5485b8293228234b21cac18b004e10641ca83eb0186002c3b884870e4e019c03b86d50d9a1c444cd89d113961a0414486650cfa2724522873d9eea18ca1f5c39508320a4c0c58487057a1cf40478cb5068222b461883eb0bb6045c0f091048e7b106424382bd072a0b6c149808f00ce09ac7e487a10f3220ac433876d0f66033417481e50d3a176c34b4395852633fc24383950526062c01383670e791e9629785d08e7b1c445508a9b0e261abc39e8d32872b0a4c3d2808f00ce10640c583950f9203343b388690f4e1dfc6658cff0526062c013808f0e220d9c4578199032e005408a81a7051e0a5c14d829918122f8464b88ad00c2035c05a47a583c633fa1cac48708320a4c0138711196a0e5467f44878526332a20cc29303163372149c293097a130425d8be5157628821cac26b08310a4e0c580270e260a4c3578487001602b41ca86a5139a1c9e140826b20d632aa1cac39503160a4c243800b015a279c6538cbf1eea336c013866521a2272a243c18b0e260a4c3578395004e063438884870f4a209439386a509122a74639836719761742393c29317d6023c0338027072a062c38986af090e20940f180cd0ece21a43f787a70efe1d94433874d03121c4439347a5890e062c38982930d5e0e540138beb104a078c3d248259a0e33ec66186a51eea23823d2c08f00ce03343b58851104e1d9c43487ef0f4e1dfc3b288670e9a062c38982930d5e0e5401381890e221e9426a8c7322ba1c9a3d2c7111a42331c352836715391dd63328cc28e4f288466990a30902250c54e84e109051226352872d16b1121e0c5871305261abc013877485270e540c58293090e22b4198834119d1121e0c5848717a2023c03384d909ae32c468d826b057e07940668ff7198d121e66c84d717a10a4e1ca818b004e1c4414988ad09b2135c4124293872a12240c68293090e078c0f0877d19f63d9c6144487872a1224149818b004e023c033872719f632b47ba826b057e33f466180cd04321d9c86c88690d361a4c3bf87ef01b6035434e905f052e0a6c14c8bdb1916017405c80b5092a069c2438289032d1c9e0c587130d66023c033839509120b04066876710d21fbc3d3877f0eca219c3a682930316009c38886930e4e0d9c3d28199153a005c00a84e121b2120c83e4727872a1224149872708ca3342149c08f00ce03a426c84d70efa32c467d82cb04d603343b2876910ce216c3d9879d109a183c149484d9962019c80f8cc68913062c047871319ae33640f184d721aa32fc65385bb043243643598692872b062c01386d50d9a1c4c20a84890d5e0e5400580ad0c661d244268ca70c2e414c5a74395872a06344cf848917d6009c0c587130d5e1dd41ca844d011e019c06687650ece219c43488010fde28ac6838cc30d4a339c46e84eb225a33f2515c48917d6023c03380cd0ece21a43d3877f0eca219c3a6802703161c4c3578775072a11340c68a2b06ce1e92515ccd30d4a2d6439685cd199d1d26352884c89130e540c587130e92062c1ca88ad031a12244cfc5cd0ef922b63899144891311340c5808f00ce122487180cd0eca1d9c3b4886710d2216c3a6877f0f4e1e74456894306ce32b44bbc26b1f91250e0c587130d661e92456c08f00ce062c87180cd0ed2216c3f2876710d21dfc013818d0e22424445681990222005c08b841b218e308a244c18b0912250c2dd82bf1959250e2448395089a1c9e0478067019a1d9443387b3194a09ac51591568913062c65f43958316009c38983950912002c35787750e4e078c3be8d071986134435288e199fa19945aa4727804e062c1ca848900161c4c357877517d611340478067019a1d943b3876910ce21a442d874d10021dfc3d387e50e4e1e941b38d070d4a43d45ac47a5804e023c033871103322a74002801500fa0b8414747758e2242446728a9b15421cf633e8a9c8e4f1c4c3578cc3197e334c3528b5916aa1cb43408ccf1a1a452a244c39509b212243be83410f49122626984d9072a03a422684150316009c03386cd0e221b5c39383310682156c39e8489057a1d44595828b151d1226226818b011e019c066876910b61f943ba8ccd0ea21224678816f18691226244911c8ea3338429b8c228e7b10546678cc918420f0c39e85370ef61fac20d472789a603a40c5808f00ce1c4c3a890e30e4d)) (q (ReplayFast.packedGroup 6 0x22b23ccc391004e1e6420c84d112851e661c88f750132009c0c68711139a0e3c1c886d90d9a2a442dd877108f6009c0338c5b188a310482e84cb01f209ac86d47719eea009c0c6806709a627bc01b83c71f66312c6228c4d1882310c022844701f209ac03e874d10ce1e64522901e8ea3308c0b18bfc87230e4454143eb99b632fc3328ce487230e3c1c888ad0722250c1c8818d0b9a0e3c1c883eb0ea2025c126818d0e22069408d8885071e0e441f58751012e09340c688cd0e22069408d85bb0ee2235c3d4899e91af27ec34947a98432024486c84c511ad1d462dd8027031a313c6268c410ea217442a7853f182a05c46294751804e310c10c8093188a09ac07c80670832315444f80cd21b21ea21f5c391071e22b41c883eb049a250c1c788cd0e22025c0c681a502361d444cf4943804e06342e68418919b063407b80f91fd6291a3a8c3c30986024c2dd8711012e06340d2811b049a019c06687670ed221a442d87410f3a20943a88885983e058c5fc47518e22025c0c681a5023604440338219003601044bb8bfc87d70e441c78027189e22b41c78027188a06342e680271882024c160841918aa28fc62c4391871e063438880dd09ae0e4412681a50236272c1c7871101d203740c68391034a00d43e4811b049a009c26c841901c60fac12f860f0ea11f2687187c9197d1d464e48d311996348c66e809115150fae38880dd031a0e3c1c881a50236093424783eb133d123e5158c3087d70f0c25c838f0b76009c26c841913ce019c38880e901ba06341c881a5049a046c3b88091019a1da442d87e50d9a1b5c26b855b03421c5c22689c912860fac20d860f09321d447ea83b705123fbc5ec8be28723009c26c841913ce135c25c80d701d203740338c45189e314462682c101260fac0c58495092e12643078c4b179a017c05c82971fa90e3e013818d0e220e3c624902b012e23321c7c38f031a1c543898391110a0b4424385c10132123c249910b228d22161c88027031a1c444428a9301323dd42498c4d006e0692549c38f150717043888097031a069408d824d1506267c3888097031a069408d824d004e0684332877095071c4404b818d034a046c12689d0910b0e440c685cd0d9a0e3c36a84150c6643841c88027031a019c20c888508f602642498037077a0f1c7d98c4b18b6315482e844709961cb420e88f50fca216c3b489e70199221636686d9110a2a445414885871e009c20c90e10db21b344428a91849a0d42442c0fb082a40740138c5b1882313c30b818a890f1c5c38a8711090d170601391188723009c0d08391110a2a442e08ccb0cca41bc6914a9181d2038c1c78a830e2203740c681a5006a097c36a86cd082a18a2541c02718a122160138391152203741c7818d0e222214628824d034a046c8378a829523009c0d0913b09a2348c3328cca910b1b341c786d5082a18cc1c880270dae34cc6288cb51a5a185c126872d1862156c29b8b3887230e441c780dd031a1c44442824d034a046c5418f751397272c6164a83804e06843b889d10cca267a442c0270342313462d8f7511090e4636c86cd071e0e44126818d06960ec42dc49d19876058c60949c981f612e40c5899f933e30ba470c24d21bd235e61a816318192136669861719490e4607d84b9004e06840338c5b059e401c44284d108323154066872d0eca1da43b5886710b6214440087e5104e43fc8ad438f93920b54013818d0e2e1c54388838f109a0e3c1c88027118e238416a88d70d2d238616a838f0d2e063454080751f15231e38a8713012e025404c8bcd0966231c62748d780e606347c5438f8722279c013818d0d9a1c4436b80dd0972134c26c84d70832238446b8c510bb6348c12681a5012630c42ad81110a6e2cbc547838f1f9d238601384d701ba274246bc02709b2106426984b901ba279c0c6871111ae33246278d2701220b1c47048d79506009c26c84190972038c06e89e705aa063438888d7049a069401a811b04be183c0c582c70ee31dc461048d7804e136420c84b901ae03744f382d518860b1c1f5818b092a125c24c860f18962f3434a805f11ad2a0e01384d90832134c25c80dd13ce06343888a83196633246278d27059602444704a83804e136420c84b9150609348a883c3012611344f38067031603343b4885b0fca30e420d4a83804e136420c84b913ce3104165818b148b185462c43918722272601388dda05631243888097031a23360d2811b02c6300a1c8c9e705aa009c0c687170e2a1c444e48391109b3144243c0971fb60694014811b11ba03aa1c8c9e71392009c0c687170e2a1c44243839121aa313404b8fdb034a451c08d88dc87230b544f389c90d36183c42682c7004e068403387150e261c445408f75148a025c04a8c41189e316425984bb08fa09cc45588cd0722436a522c9e713922a047ba8075090e0b5434b869d0d36183c42682c70122009c0c68067228603ac20c8be5021a03343b28867100229146598d2908ca4562522c69d13ce009c0d0847d1e8213ac2328d3b0bb231e2243c2d513ce272434b869d0d36183c42682c70122009c03384bd089a449420c80cd090e1d943b4886710b620043f290dd09d631546938495012e123a4f3c027031a03dc07780fb18e22f847f78c509393009c26c841909ae134c25c80dd109a) (q (ReplayFast.packedGroup 6 0x401c041848f09b6406c319902d0b5212e406b818d0e2217146568cfb0926341c1e18617019a19943b483951556216c0c787e512ca107421f90448b8b40b425c80d702a61c441b386a30b8a2a6c3328c7b01fe03343b388690efe1e9c84b81968d47269489e45c586ce40b467184b901ae01c465e8c7b043203fc066876710d21dfc3d3828f052a0a5c23e8fb90326001408a905118262f9c02d8fba89b7136c20a85c519fa349c69583670bb71cb487b45c58b8a340c6718d3c8b8b165c44485c118d6341c2ec86651685170638883670d0a2a542ec8c7a8b7f1c441b386851a822a62247c0270daa1b343888ba717622edc5e283670cca2a6c43f901b0c661a8c5da40c9a2aa0b54038818d004e1c54389848f010e313c5ce8c51187a042c07f80c9150203ac80d8095118e3154259847d0bb22322247c2d5010601c4013848f1502406c2df8bbf021603ac00f8027177e01c404045bfa036105416a8071004e1c442df887f0d6a165c08583671a4631bc45980ea8b7f0b5403880270b7e0d9c5d88cff18d6042c2ec88d501d516fe16a8071004e1c444578a9517b203ac2a2810b177a174c5dc448f8106063426c80c9092616e42478c7501fe176a2dccd2301fe31ba249ccff01fe31aa247c5970e221caa244c027174203fc5dc40838106009c5d481a180e23edc8218f3e817f334c36a86cd198e18cc42690f8810733240418cd3098e329403580271752042c6218071031a401c63180bf034203340788487818e2f520d0ccd3098e3294035876910b61f940d0901b0ba2331c29783c3109a108a0d0ccd3098e333c2cb90c0817f318c6648cd3098e3294035818d017e033407f8cca817f334c2638ca500d6009c5d4810b0ed2216c3f280bf16a60f0c4268ccb083a10fc2208cc50117016404540bf8ed62144413876710d21dfc2638cc30e5a165c05f85c48107009c5d4810b00e20b540d08a810d3603ac00f802f010610b40af41a19992332c25d8ca500d6009c5d4818d200e136426b81a1019a03d45ea838f80a63eea0d0ccc9198e0f0c6218ccf0b2e12ec0138ba9200e1d9c43487ef0906125c24c8cc517aa01647dd418d831a0b1c1628cac831b453c66140c989ae40b426c84b9200e03343b287690ed6219c42d885110021e743e880c909ae40b426c84b901ae01c40d090bf1882314462a818d1899068626b902d09b212e406b8071195a33fc6818cfb031b0b54013821904b2183c30a86950d3a31e48628bc3087e0222064c76b10a2209c3b388690efe12e46618cc91886332c6678c630b2e17642df80bf8a5e44a2013c18d071e16e401382d7068202fc06483ab11221ddc2688486819302fc0138771071d02fe1c78027031a0cc438b80bf01920eec7f78fc1034208a48398a428343009c1c780c90016063405f809705ae01cc7ed871706620eec10780eb09b20d042dc8c2303d23382064c0bf071e009c0c682d706820eac24387450eee136406140bf871e009c1a085b9112240542e083ab0911009e1c7818d0e22068404c8027049a069401b849309a2419c3bb4027804e310c2478027188a310413581a11eea313423d85b9019602fc064838f00ce1db4061905d203e40f42268c508edb16e405f80c9071e0b6c26986970d3a0a4a0d0c76d031a0934247838f004e06843d080c307d61d147f78fc104522094332829b17bd1d162dc802703421d143328c8e8f430e3c126906715761dde12685b90eee05a40f48c748eef30640ef8c348edb123c0138c41188a09ac0138c4f0b7202fc064838f0b82310c16d82931f961a743d086970d2a20ac26b860f0fd231446868c4c8ea3136454045b9871e1d444f3876d0b721dc63d4800a8b7316e41c789e70eee1db63b68751091e3dd41c7802700ce31046268c4504d60afc3b880c30996185c86d4751871e1d44456847f071e0cc4466816f17dd23361c783410662009c802817b1fe116e60c6838f075616e2456c38f0ea21dde1a08331004e311c0b78c148ea30e3c36c86cd0ea21ddc12688cd0f330e9c1a6477781f203dc1c7802714ba30f23a8c38f0db21b343a88799049a419c1a683a70eee382a3ccc38f004e310415f8c4507560e9c61e8181188d1d463a8876d831a09341c790670b711d462478027188a313c6208751097213148928c548ea309ac0138c4f0126019c06687691fea310a247c38f004e1b6436683ab074e0d340a9824d1fe2060461e438f804e0e3c46e448989b222b21c8c4b90986435467d438f871e009c0c683910f3201cc3e487a909121d0c20c44899eea026423d8027031a019c36687130e221b5c2478a21149e313484a80f9049a069404880370926124425c84d1092a033468b86af1342156c3b286a509121cb44338b3d100216ac276448f81320634033871111ae1db40d288cd006e046c24984910972134424a875113a2123c0668091011a30846678bd51fde234a247c76510ce2004247844d110b1a94275476d804e06340338c45182a401c62d80f9099603343b287690eda219c42d882b10021f94429888513de0ef41e38c4b088e106c29785370ba2315246bc027031a019c1268c45200e316c07c84cb019a1d943b4876d10ce216c41588010fca214c44289ef006e0ef41e38c4b088e4322442c02718b6132c62280f90e26134462886af18aa3fec24447a989a6) (ReplayFast.packedGroup 6 0x1c4c30380cd0ed621443e8876710d21e9c3b2886710021c441f5910f0b2e10644cd8d09138d1066388859708320d9c10b828f045a2a5a20ccc6319a21764862865316810fae3888c81193e317c1b385970b7d064638b868502160b44039871305f202fe06382b68107009c5d483670d45003604180bf001a1dfc26d400d817e020c6278093001a312462085bb18921064622806b18aa227c0138b9d00de063461f8261091e0e3c5e64083801a1c4c047808319fa32b466b80bf0f42341c50a83eb03e633fc35781010d4a1ea46838cad0daa1b340f08c29203618cc67d87490c2e064482447a9804e2ec40c68c8b04c20afc035905f0532330a3d0c3eb0eff07cc40d43eb995a340c2cb8cd7004e2ec40c68c8b04c2335c64587170e26330c15882991301080603780570109020e047800d03c616ec04180bf040232cc66d8d2b1a4601ac26081010d4a03343b288670f66336c0138bb705d206341308c948403003404180bf0402023c0f185bb0e2e1dfc38986af0e220fac3c7818d05621e846528c7f196a0d9c14c86a514191e863c7818d00de131c0f1808f071e01ac521900b17c2325c130848e8f1f009c3888ba917720d9c3328a2e87d70b7438986af03e6009c36a86cd0e222eac1f5909100de042445b8ab301d61e3c26a86328eff009c5e28ce51a66063425d810119461dfc14c8cd2840302fc041800d0b76078c047802704022edc6598cdb1a4e01bc0c6806b216e3254130848f071e2f7a247c29f01e63f12100c201017e1b6436681ef06a1080636c86cd06a202fc041800d0f42080424747a1804e08045d4477f997a328c03582611f891dde3328d3c8eeb409c520474586ce023c3d38ce3051e0a6c5f340838106039c0728697001a27ea041c00d0b76078c047802701062edc6598cc900d608641b390bd0e8a13766648cdb004e2edc38b87150e261c4415a8bdf053603cc14787a710d21d9c0668d23096612f45048d1509ba1274503846b1a151dc63b580cc8107003404180bf103608023b6c4bb20f10806100874580a63cea35ac05300de3eea100c7170e2a1c4c38882b509661ad41b382010e8a3374696829b0b2e282a100c7170e260ad43888bd717c6165c1008a0a8e8b1c4424c8a09150e0a6c2cb8ce08d6b1c5c38982b5197e2f546678ccb0b2e126450d82019486063602b8f3a817f003485e40838b76078c0478027174e2ee45d48bab00d6040425d8367043203343b388690efe1e9c147829705360a645c98ba5012a01740418903020a2e5c05a8115034e064a041c36710361a8a006c083001a312426d8c4f18a212ec07280e70d36183c62c8c41004e2e740eb80bf01ea1cac5e640bf859601ac0138b9d21b6099c3428c3e801b08046618083040202fc67e800d1a0e199486f81ef03fa0322006c20119fa33fc25d808301ca039c34d860f1a0a32b4809806b004e2ec404781d7031a00340f9849307b6099c645868580ae3dea006c18d04021a14614811701060394073869b0c1e341467f8cad19fa009c5d880bf082a1ad40068bdb0e57014c7bd400d8976404c03580271762023c0eb80d301be03d424c83db001a099c0d68a368d0b080467e8cff0976020c07380e50d2e1a7468280bf082a023c0a981ef03fa42ac63584930d6a32b403580271762075c06980df19ee10fc22b88a119f1080636c86cd04020d422e2c7110e560d9c3a28c730d0a249c2e28c7a8e8b1c442cb909b18ea2f8c33281ab12551cae6698bd518c6433c6674395804e2f1443f8bbf0d0a2ea2100c08303fa07bc10080bf0e56039c06980df02ba0e52395c027178a21fc5df8bb917421cb42ec8b48872b1b543668081004a42b2100c08303ae039c072869b0c1e0804659806b05960e5466442018db21b3410083508e53039c0728697041a0bd489a46a3804e1c4443f8bbf17722e842dfc5d9152908060c6808303fa1c540f780e501ce1a6c30780bf082a075c06980df0e26057435180c7096616fc1008cb906ce165c5ec46a3804e21fc5df8ba906ce2f622dfc06b0e2a1c4c2598201072b086412c879d10b61f3c85f42019996318c5ea8201199e176457f40bf8106039c54080bf19fa341c3ba86cd195a039c5408d0719f6185c0138bb10daa18cc38b87150e220e545558597031e340c4b281f320ea073a05fc6cd01061b6405f835101ce2a0469581fd1a4e1cb463288ba817f1b3436c83510106039c54081fd0b7e02fc66745c180560bbe01180808343413c05340838daa1b3438880830342136c0f181e10efa33f46568cc31a0e30a480d86650c6633ec1ca861703222aaa0d0c2ef1892079c20c81a118290bbe0f181e10efa30a40d0d01b0ea1020e36c86cd01060d42064c4150d6a1a8a041d1550106032426d81a105de406c20a85c119fa1ad468386650d47340c6358cff0bb717645a145c1a036105426d83670b82338c2ed89a08b83406c20a909b0b8117160d58be68b83170469e42ef8d9a1b54319848f021601c438885c519fa32b467d8d0705de185c3328aab031e259482180808b8b0d9c2e28d2b11761cb42e68d268b8b17342dfc3670e2216fc3328ab70e5a27ca2dfc6cd0daa18cc6908d3d0b2e16fa2e0c5c11a65136e88b80868343032404184db0342123a26dc0830192136c80d85c519fa34ac1b387291175171636680c90daa)))) (q (q (ReplayFast.packedGroup 6 0x1c4c0e88b9303562ee42598499127901360138b9d17420764026428f8d2e06ac17a887510e506961d3800c817f1a1415b404d804e2e9c5d482c50cca020c5e2400d809a003404b80270e2202fc0f681a5005200847db8bb71762024c0f68fdb036e069c7f7824d004e2eac5cd908917262e5c160806903ce011c06380a30eb621a43b3876d1771031e013829b175102fe38b83b7009b003412686d90d9a01341d8834a809b031c039800d004e013405f8bb0809b1c5c1da80c700e6003402680bf821602fa0d0c777199d032601b8410809b031c0068027176e2ea40648bc5098e0b1c013824d173601a45d081dd01260134066816101e22e5c4be8b92809b1dac42887d10ece21a43a082c7004e09345cd80691742077404980970e220d741cb872d177e07e47d581a520e22ed4088811b174a0f0c5cb8217009a006a064c0271742077404982d100e6025c38883eb0192183c34d825f01ce00d40d240c791c2003205fc0970e2e1c543888081018e008402a90828107024c03580271772122425d80cd0ed2216c3ce808304b208645d4408385aa009c307869b09ae2f0c30a8bb4801b00340418c4f09b60fac626806d098602fc85e8c4518921c5c1d98027173a042462182c7200e01cc0c68081187e00f4029805905320cd45e68c4b182a03cc24d81e7034102fe0418c4f001a136c1f58c4d0786130c16c8c4918860b1c0138b9d200e01cc0858c5118b2112c05f85bf187902fe03681dd01fe03343b2876910ce216c40087e5083a183c34a869b0d3a13648628c54810702fc0068083072a335c0138bb10212330c67e80730e2e1c54389818d0102322c158805500a6410c02c829918062f6c1478cf8872b009c5d8810900e616fa05fc083090e04241ca8367001a02fc3e481e300e61c5c3898711031a0204158805500a6410c20c90bf0f9a21a42408cdb180e2f7c52181ad122912066718ce51946085c3a24419890e00340398083021202fc38b83b3010225ec02980550046022421f8713031a0ac41ca83670f92078c80382d907d6097c20c860f066a220c85f87cf0fa61f4442d882b10a21f943c187ab223e120464a821709b912060f18481098a165c20e8b80890f0e541b380bf091e003438b84870765123e0138bab176e1c4c5e286af0f1d121e01383eb176a0b6436687110dae0cd44418b9b10fe2efc2ad8bca872b02fc00680730106009c5d48109199232fc38b87150e26063404082b100aa014c821805917f62f545218cc5051f12d40d6849b122d02fe041800d00e61c5c389810d072a121c2e2848f017e043416880730db21b3417c828f076216e22e2c027176e338c5e24487810604340068073004e2ea4063800d17aa009c5d48cc901061c5c38a86c50db21c4c1d88cc1091e3204190828f00aa410c02c8bfb198a12d40d6830f0936247a1cac083021a00340398027072a16fc5db4395801a020c0868073072a121c2dfc0c70762043416880730e2e1b643668713091e0adc17c828f0b73008c00f825f06961e4c249c1ef01d5123e039897e890f0d9c2438367012a009c08686c50d9a1c441d88729175e1c248a384d910fe266c1ad8a9e890f009c5dc810d0e2a1c4c3888b93096612644558a8710fe07cc26c9146872b003404180270e2a1c4c5d48ccb072a015402b8053208625ec02c8bfb190212cc5ea8cc5093206b466885f712710e560138ba9051f04347ff40838e2e020c1db41918436091a041c28f001a020c013819117610a3e1478027176e00340418190851f00340418191051d0e46216855883231c4c3558190851f009c5e28ce31751020e041800d05a201cc01384d907d61a5c34d869d0c1e0a3c5d88cfd18d60e4467f849319f63414085806d0786112c20e87e110ce200427784eb0bba125c680839519f10a3e00682d10106136434d860f07d6401c0f1828f1992348c2dc8d151a520b1c03684bd089603343b4885b0fca4094210439580b23cd2147c00d07d6121c80382d10106136434b869b0c1e078c064869d00e61b1436a871305ea1a14303828f06ce10641ca848f0b7716ec63880f5179d16ee07f80f117c1123e08580c6890f130c4ce44198e2201b444388b5113208b46494395858e078c177c0cd0ed621443e890be851f042c1f5807318c6332c4388cd1198e03fc225806d078610743f08867100213ac24c84868193009c5d4848917722ed45e182c7097601b41e1844b2065020e006900700e6009c3be8083176233f46618c6b1a06042c2628597051e341c5f5866511b6032467d8ce70fde21a43b380cd01e2031c5ed428f9a0613140138bb1021631ac03983eb19fe124c67d88d900da0f0c066876710d21fbc241849719f201640404083801a020c6648367004e2edc0858d2718de01cc3888d230bb2020402a8053208629044944083801a020c1ca810b05a201cc38b87150daa1b3414781d10b8a105431482ef04bd0a3e08590028107003404185bf0b760fac20c848f051d16fe1638c2b199e332c2cb88d88b770b4425c84c31865123e0858073091e31c407880c717c1123e085807301fe03d483d44198e2201b46638d1b1a2e31b41b385d911610fae26b90d4851f1a143be90070d8a1b543898711019a1d9c43487a703221a7430383eb1a5a332c64b859706ce085c54b899b045a0a3a1f5c6d50d8a) (q (ReplayFast.packedGroup 6 0x1274053492788c21c0c33042918532085c14846218c36188437049218be61b8248fc3af0762043448181c100b60aac15380b7116a168437388e09237168c39249178b4a02e248ac3d1079e1b82487c7eb08351fce04882c70fe5241e0a488fb87120c8244ec89d04a523861d7872491bb05342d181d091b71b0440f859891b3227412848d785fa0c8246ac4d5017d234e25f87c8919b1cec47d48c9806a051a1d6c3ad0e49231e3ab877709dd22ee0108f38892701c4249488783fe221a45ac14902a2047419048b38b0613f47d148b18bba13a2457c3bf083522b6297815e914319bc392489f82be00dc21b4899908e103a448c253003210721a1c343067a1b82444c2bf0c261a84344488785b63d1a441c4d5086d21fe24e80a490f71a74331487980721032439c7c9183a1d343f5887290eb3d4c123487380fa002420d48718dc61c92436c53702ad21ae3e490d290d30f1405f48678a5e183c05f48618b421c9242dc89d0ed1215e65b807c90ab1a9417448538c2a21461df841c8567135c07542af85661c841574291857a4024148484fa1162012426c3f90ce63e1c302484b878a103a171c7550f720b8a423c3cb07921b82422c05d055a12ac05c484383ca1f22420c0551e7120f61a7815e906f015c79c483582323d2a417d08b0ed10d3e37f8348868f0d1c369834e87b701ac1ed482b80d642d20c5c4c303150a4e15f8292904f01b481e408780d6021a412c09113ad206607d913e902b12fc862480b85820ba2070c2cb01c11ffe036908e8ffb131480c47f980ea3e923fac5a51ef11fbe0308f708fdb12f487647e5811a42ca3f0c02710fd1f7e0308c9a8fb7118c7b0407d80ce01f20c9c08f032509460358250814f0234053429181220a420cac08f032906660478198883f01b420f441d80da1072051c08d014512160498484883701b420d442380da108a210c06d0841065e047819684ab01ac12a425980d60962129c06b04a5095e035825682af01a40ab44838126120a052c08d01490a560488294834b1b8c0d247d780e2409a360c8610d811f5643088188fa7218441a47d190d61fe23e7c85b10811e5e42d87968f93219c80647c790ce213a3d8c8670fd91ebe3eb87c68f571f5c3d8478d8fae1e323d4c82f10291e9e41787fe8f1720bc3c547a190ae212a3cec8570ff91e6642b88368f2321b4423478f90da20f23bfc7d510a91df63ea88448eef1f5440547758faa1f7a3b7c82b10a51db641588428ed721443c8401b90d2006a3a0c8690fb5006e3a0801a8ed301ac516470d8dc61c323b3c0611eed02f604a80bc8173025405c46078dca181a192c6e906490c9e3748326891b026424644918132124212fc07304bd0dc638883708a4f1b9c293443980ea10e2044c06f011102de04a80b6816b025405a40bb812a02ea0afc07102bd181637286048c1b1b9430646098dca1822305c6e50c1514b6373852c8a531b9c29445258dce1492295c6e70a550216037808486471ba419143298dd20ca2190c6e906411c2e371870a86ef1c441bb436f8e220dba0cfc097033d067604b819c8347025c0d1443b80ea10ea21bc075086d013623d804c8ecb009c657475b8dd23d5a3a8c3cd1ea11d2602b8f308e8b016479b4729804e2f12384c027177d1c1e0138bbc8d47009c5dc45db804e2eda2e2c027176916fe0138bb28b77009c5d745b9804e2eaa2dac027175113760138ba689b7009c5d2448f804e2e82243c027173512060138b96887b009c5c94419804e2e721f5c02717610e660138bc285470a8c1cac7c310ae1eba1c7c38305610a3e0d38210839b0e140e641a58b0e1bdc38341a18cee12b2066c5b70b6a344205fc075087902b641587d281030b2c03581e3217e02047e440878596078c1b38fc9073202063ce885b0f9d013600686d90d9a01341268798809b0134085800d0d9a1b640d2834d03f63f5c1d587170e2a1b5405681d1010202fc80d87510c66030c8138a4110f6021c38b871503a2042c38990271482254c4b7903b1e9225aa05fc3ab010e1c5c38a81d102163f5c36286d9204e0c8c520892112a6243c2cb835519e102b67eb838e8103003436686d9034a0d340fd83ab0e2e1c5436a871303a2020480d87510c66030c26d8665194a318c5ea8cc70356185c4a8847d096624ea040c7170e2a00341d581d1009a042c0d28fd70e26020461e8c55179a12cc62885d909321dd449b40818e2e1c5400683ab03a2013408582d3034a3f5c04080ad017e31d2056c7170e2a074408580ad017f165c3ba8878815b037466781a1051e2f8a040c00d0756261c026810b0d9a1b640d2834d03f63f5c169809301d612e40408c6118ea318c5e7806b058a165c33280ad09ae16ec6388c6d019a12641e1876f0906020e3ea87f48103003402686cd0db206941a681fb1fae020400681a51fae013408587170e2a0eac0e887130e22020c8138a41124e0a2405f891a810732946608bd50356241c1388cd081030b4c08580eb0972024c2cb847d1972333c5f1806b058a03c4828803d010101360138ba700d62e7400683ab1742076416986cd0db206941a681fb1fae024c5d482c5009a0e5404a8107010603ac06184b907d63eac2448bb5019a320c84743eb801a009c1d5887f004e2efc5d085db17710e5600683ab004e2e845ce87170e2a) (ReplayFast.packedGroup 6 0x233e2258ca28b5316a407180df00ea01c4037802d00521b5c366848713de3ecc2ad85370fc2233a664c2c51b15331e14f80a6995b32b477b474b8cda307a276c74b09d90dfe1bf819e902f205c3d78318998b1b7c369855a998711347774cc188c63b82477c8ef1df2119c77d48ef88ba23ba65fc44708a611447814cbd84320f6a65dc45108a6113478a4cb9858a4152653cca71b5d31661308c58996701bc65985b8996b435c2da4cb381c601cc037802d13de32c602685da995f36cc24d8d4c995b119477d4ca79b5211146df48ef88be3c32474cc6d11d21cc44774ca5994a118c2328f0c994b3c242338f0a994711146d34c9f8bd2181a64dc6db0d9e1562635cc6b1b0d31963748c648c631cd447e43a387461c92316c6310d9e18b264bc1db1b85325627e85a1147d324e1e18482991f323c6a381ad1ad9323e0d781a91a89254600c800712a1322e336860499070e0c17a83ba99030d5471d4c7f8e9a3f8c20d496592ca0292636c6f918d931ee33a8724948b29145454c799ac605cc6b74c7582d6353a639c1611acd31c6638818102d205d47094c7198e238740b78e1098e3058c0bd8e4a98df09644ff815698db0d847ca4c6b84c2364a538c38b14e131a61368d7698cb0e247904bbf82663e9c3e287a9177d318e13582651d25318633a860c98bf17a43174c5b842a1fa4122825498b30afc1ed4827904e094a1bec37d06e131560fa854502bd314e1df84430835314610a8c4f859a094a626c14d028e312e2d1852490af215c4024c3580a630d2624c0591fa51fc63ee87f0988f3d5421c47ad89ae10e23c1c0d701aa1a6a2d6c3c70919064e1b3829b0f06064c00280150b591e0e3c187810f5a1d7c41280070145311614182e88333165c0cc4c4383d60b3c89945ad857a16b2620c1e1022e055a61fc3d50dc130f616282589877018c20684110a4211da61cc1e702ad30d608180849867134c1ea848c98631e844104c2f82be0d42548c379152130b6038815f005e03aa615c07304be00c40754c298e220de43924c2789fa308e37f86e09773015450c46b98b123e8a35bc6b70d722ee2061c0c305b61a52610c7210e3e07440e7805b0171307e2f486049833127c3d38838948f181c3028065148d305637f855498270c0c09e8326981b0e2c33b80b3056930261f783ff0075032601080c8980f017c05e4c059b063aa42238eaa980717942fd8a45948a20ea5fec0950cea08f415b489d913a01f25fdcec71c120a6c7684bf98b0e2eaa5f9cbf31bd2125c6f24bf38932126c72f4bef8dea3e525f5c2f907752f9e37b8f9497cb19b43924be38b4a12ca5f0c5fb17bf1e643e14bdb8706025417a8bb287231bec1c84bd98d1a1dbc823488d8e7222325ebcbd117692f561168bd38bca17ea5e8c7390e6223ca5e7c67504912f3623e8666979711f42cc4bc58b0a2f0e37b8f8e977f13cc2b2850e977b13d42b981331773143c1898bb78f5e205a46ec095005e007c04b88dd03992ed6476873512012ece33882b4976308b454549538986254a5d7c031048d239639c873711c928563748a1497571bdc3854ba9835e06a46f74ba7835a37d228cd03f08350ebe08689bf04361bf4168824705f2090c33685e90c0a0eac1d782fd11c21b84191834b0a32070c79949bf85a22e924dbc05f017126a64df89b707be26a25d2c21b04bd2e8630b8420973b0a145c38eb497370b2c0f590388b87174c2e14b97821a07c40754b93821a07cc0754b8d806e2a8478f8148970f2e1c6c9826f1d492e1e14182690502361a5acc73116b12e06327864915d52d6639b8b8696ab18f4321863715c52d4e39b873115ed2d46212803a969f17942fe4b458932125c6ea4b439bba05c46e14b3d820a376a393c4bd089a1c9c21042918cca0a4259cc597090516b614d85ac965701840a645ad81461d842d64aff97e613aa55dc6650d152ace08981171b892aae032803a954317bc54dc6fd0dc12a66265861108392a5e07480d704be008c0424a9585fa0e2419142ab85562a4e08380b895230e6c182836e94e3169405981d4932b265453889970c9a29ca538c6570c92264a4caca7b132a19445384a8b8bc617ea543c4f30abe143a3c7c78f1061054637c8f9482970544010814a95070fdc29648f58db61812471c8f50e6a238a52ec66d0d65104e2f682370c0d102620480250825293e02f84a5148f0f1c2054a458f5e0c42521c6dd0c15290617f8f6a947f10042954a378dfe156a517c6ff069528b61fd8a2b89fa14a2510c6db0c0e181403283c90815286e27e8526942b0e043924a0d85fa0c92505c38106452826200860a90b321647d34a0787f63e024fdc5ed007527ce1f389e78e82200a4ebc1410a5527462f685eb007527360a1832693970bd41db49c98f3a20824e3c2f50d5d269617d836c9343217c424499f8bca19a24cec06b0fd240c412290390022094a4cdc093098e1f224c3c095020a03aa4c0c021048525fe3908723095925ee1e28469086d25de02f80b692d70c7c030824892cb418c3f149538786114c4a8c41d0e4f1c9c03e47fd80d214dc3fe8f5b02ad250e02280f9050a117c03e493d83ea04840ce493b8cee12d249cc065048e04dc01c8143082124de06b80d50d2d228616988a105f124ae08d81ed036e0672441c3c50a9e220a494c0f50096))) (q (ReplayFast.packedGroup 6 0xace03a82b2a093211c20650458d661a1423a5043922a02fa7d5c5571f56156281fc1cf03a240f602d814ca07718140328242958f15f456350378a063c9281ac4d90b9140ce2688a26a05b140c370502b827e09041934d319f2a34c438750299592017c0e9465f8eda197a813cc090c0940961ff8608a03f1344246501d8bd2384280dcfef0e621ce45a4479d8df61e7280cc42d08ed404e2f486089c2310b470850118cda327a590c66d0c191e76216862e8a1b13d423e856f07ba137c286849f0f3a204a564c1cf03a6041405c4a9b8dca17a454d4ac59eea15522bbc5730aee2b722bdcb210af62b222b4c57f1641158e5a384f5163d158604a80990965157e2b0855f0afe313c58b45618ad2158c2b04569962a2c7c2b48ac48ac7158c2ba8acc8ac32b742b08b32a01f39646ce81631c7140360af8346a01715b42c08acca013035c2e45005812e02540e9500381d2035c17c4be58dca2f92617c39b060a30ba623c5ed0bd2311a7ffc62f0c563ff626b84369a9f19cc6a74ffb9ea6090a7fbc3c709211bde27e86f69feb35842464b298b5e2ca27a7c2311e9d3e3e1188f8e8def161437b4ff185a21ab27f7cb470e6a2d6a7f5c037004a051a7eec6fd0be21b827edc5b70b5e2cca057c5a1015e100c25b4fd78dce19bc2d08c28966316dc5984fd58df61b827c7cf8f169d2f865f083189fa70194030852a99c319b46704fd18cda1aaa4e3c66d144e124426989c719c13f2e1ce836e9f9319c43554fbb95f23ee639a8adc9cbf34a472f4fb78a6e377a7d9c76d0fd13e9639c8b60931f08bc4c749fb94b61cc452c44058c1a181c20289fa9f1f2f7c18c4f79a1261aca7bbd0a70d653dc637e834c9cd734ac7354f678456274a7b0c3531f293d5e02e80bc987f0f4c61f4f5194a21cd451c4f4f845e260a7a3c4d30d55338601c802519c13d062f386810ccd34a639c8d289a571ce46954f3f960e1cd45894f3789a603aa53ccb7f0e6a2d7a534ca6914f13cd61bc8f31860a3daa670c3d5078e3382795c05d016d3c8633c86aa9a5b34b4786c7350e722c9a77dc3d50be53bbe7778b8f0e6a2daa777c7390e622db2735c9750e6a256a72fca7f0e6a29aa545c22f1515384637d86289c1711c402c847693970e0c4e54df581ae27ba6f8c65b0c86277a6f7c6fb0c652ca62d88b2893af168420189d69bd337a46f787330e622dba6f7cde916e21cdc5b94de98e6a1cec39c8b909bcb00dc012814c9b2700941244d8b8a0600ea6bbc3d513dd1bde37b85548cd7179c377866a9adb1ea441c4d6187aa0f1c3024d4f87f2307a407c1f50242067a189c85d0f7e203c18986bf0a1d353626986968f0f1e1c0da4aeb8cfa1a045754d478bb213b23edc5050dc1113e22787da902f205c2894d458a0a056c51b4d41820221aa578c2f50d651b0626986ae8cd71b042f386810cd52ba65748af09a7b0fe43054d3b847e182a514c3f908e9212642487330e622e2a424ca29171d1b0636088489a6f07b40754d3385e60ae2698c6f70b19157e2b785710abe2b3a696cb1f0e622c82695c73112b934a63988a6c83270b040c94b9d80ee2e723f9c1e30fe5349626989ee988b0b046224855820221525cdc06b1735170e25f85c28e4f03ec39347fd83d21ff266bc2c721dd062e07d818a852703e41494cc78092331a631c26f18c532fe0358cd6919f114c46748ef997e23ba0ccc1e50331309e3738c269743132c5d04b818c6e2e0243fc0f510fd2e5e1698b9699ef19bc3594825858e209240ac0ff1029202e07e880a8fff0b243ff4cd5897633da659c1f90e8531560238cd48fcb07bc0af45d1824231522d4c0ef0fc9038e0138f4e81bf1c440d180371fb2039c4f781f7001900b601480df1f66401c038806f090e106408b80750b8a00b407189ef0bb6130c659807309ba0afc2d487090ba214bc0f0800d20ce348e8368fce97fb0e1c5fe4d218c2e209a68fc4d50a7e25ea68dc3050691345e2c18524976318ec5d84d15806a008412449518f92004c20d425592a20952689c6dd0c5d344607c88269a17015c825482792a2209a681c4d9213130f610c8c3c829f01840a74cdd9dda3bd43328ec6974f33745d38e6a82ff05fc6a7464b8c96340a32ac6ff0dfa10ea31fc64b0c7e19545bb4d09889a32b265dcae915de19ec5794ae98cfe19f45744ca58dfa17a4314444f994a113a3edcca51b721f6c6df4ca599763292683cd731ad605846b04d059a062b9432b89ac9a07196432a89e2934f0f8c1f089a69a0318d4325864915d92d565728b5515c133fe02a8f3299fb01ec4fc4cfb8dc2211c67cc5f1007533de1e0849709051a5602884570bee0f9a349c69301d21a52678c2d104bd33b616081010d523caa674cd5f02de38522b2c455093a012c07a84bd077e159462987e320621d0440283e50ae613a22b2c455093a012c07a85650ace0f944f384e8989f15942b3856d163d245e01284368f2f185c627401d81a2007448b80b484671d743cb823299cf16842954ce58d921b0c2ad4ce3874e1aca62cc21518b13386121860a99bf111c78045078a0e1b8266ec1af035237c266dc6db0c5d32b6656845908be3c2a66cd063014533560d78cd499af024410c801a99ab03c40524cd38dfe0d42667c5a3143533363028ccb8db614aa664c5a109fa14aa651c2bf1991) (q (ReplayFast.packedGroup 6 0xf142278fb88aef08e42ca82410cda1cc45108a9b04be15dc3dac6050d9e17ac623834d1eaa057c335c5cd182915de3368241143216543008a471691158e39c835b13b914360fb8fa8837f073c2448b2b039e1224548801d039a3ea406981f5040216540df4489806a26020e7c385003a19b437280e3039e30a439286d50c1600b4107859501121c1c21e84db14260a742da402d805a07440ea809721de046c23f8063001a0b9e1e3803a839f19b41c281cf03860b9c19386dd0c0d0b9e0e781bb041e169400e838505cd0fae1ac835b13310b9e33680e30cda327c79a89c70ade0224173859507d5073e00e81ce87d72d2418741cf9522073c7e842e78e6a1cc45b58aa3147229ac2b18b0716ce2d1c14482fb05cd0c3e593830f16e5073e3368c9f0b4a181c30686b30bd63b4c178840b0d36039c03190b4837f06fc7108d5f02d23852071c2f5057100761c280e3003a19b437285a302861c9436b86d90a5640ac1938401047a42a405c401d81c60e1461a866d0dca073c00e81c1038e421c392401d847a01741c2866d0dca0074392848f0b2a1c1c1f581850b750fae372866d070a1c9418f8179090100761c280950b4a007405c80d301ae0d7484441cf81c60fac1c2866d0dca1c940e786d921290fae071838503960bf419341bf837e35a40ba8e4c837f05840b18d7081c7038c33686e5185206fc79a430f971e2be4589850d16b50b9e23e866a81c71b9433683850aee168c39286d501c628244e3800d186a136c17383a9075607042dd8fe709020c3c4cc8731132d0b9e372866d070a168c39286d50c16017c50482e719063f8405c42e78dca19b41c285a30e4a30d400684db074e16e41588cb481c71b9433683850aee168c3928c3505ce0d4c1f58fe101c60eac35940e38b6a024402e869d091e320c1dd8243017200e410d90ef092a1374658841900d60b144f780e303b21a8c24484b91a8d0fae372866d070a168c39286d7076a00340e08a3f138d0b9e372866d070a15dc2d18725186a16ec17383a714b90b9e372866d070a168c39285b501221a741f5800d058e11ec4e387650d461254059840100da12f467082e70b7e038c0e0844103d612244354577870a19b43da83530ff215dc2d281c719060eec08389b70c192d2639c8b48949f1b9439286d50c0d1fe63da8353070a01742bb85a5038e320c54983ba8aef1b9433683850e4a1ed461a85950e0e15dc38183988f6b19b43da81cf0b4a2c8402f840b0bd6181a2b7c56f0e6215da0e7c66d193e0e1461a86e50e4a1b542dd84db0c16293c00683a7075216e43fc81cf06661b3436b91310e0e157c7df85588ff3293c0068f4d1da602cc65a47b580ba30d433687b50ff21694205803915e2090a3fcca4f070a19b437287250b76338c00647b5870a30d433686e50e961ed40e587250dae1b342ca8b2b0e0e00dc08c855f0ff215623dac74b186a19b417385a515e219b487642e780ba0e14336869d0dca1c942df85bb0b6a1204027908d04860a5c05982f5138e16e400685db057a0cc41d483c109ba073c8368f4d05ce044465f87b4a11b12041c281a70436137416290ef039e10641d4908d07d543be01c80351f523d340738db593de00325a4c9dd15be2d2403d8db4a1db017405c8107218d43ae1a6834903f6057a81bc6e518461b948689036a013034c80450e9858e423285ec3892179439e16b825ea11b0d9c84650e585b61a6a871c4d50871435686a8a5098470bf4611483d907a0d1a870c7ad0d61437e3608a2693571cd44d550bd9e4a0c0c85e50dd8dfa433437050bd82720c8a577caef0c8a26d2631d0bd1af2318c745500b8afe402a86dc22b143d43661a690d7824a1b8286acb8f05122af2869c44b08ca365a868c6ff0fb5433e09c803a86070c04181803aa19b0c1c86650c78f061aba2a3c5470a7a1b82509ca130aed42f686390bca19b0c2401d50cb8d361ac258fc2d904bd2b1e2d88b2c8aef15dc5638b1ea193304c193830100752d265b68ab5961211f45a44aaf956a1a0455750c784ee09846c150c582860ca2860cd9f1da209ac75a457b8dfe141418486e08ae3168c78f803b0276149a2b7c56f0ae215ea669cd030b9a171c0fe8cd297c702cc5f150bf982a1bfc36f83488adf2be4593856f16e515c62ba857115bd42f67518c631b2142ee0ae8a36970f2e1c143828304e2360285bc6f9216d42e608e811f0dc142de1848348a16342c475182731b2124ee2d2893aa16b3ea40e650b381520742858c26d050a360a509c5790b02284a84bc02f212d42b6118822f131942ae1e2843aa14f179433350a389a62032850c6391709427e32786510c9226c284dc6fd0c55425e00f814d200942561a98320a1272f74401509189ea13dc58b508f8b46149a4e4c9c90621423608a909ea1133e2c1dd5085886618a282fc6a920bd420e1aa89daa1031bec3708cf98bde33e283ec66f07ee12b283dcfdd007541e632889dca0e70fc4295507180ca103401c8246a0df160c50d506b885a11c2833c66f096d41962818aa0a0c34164274505d8f621d6282dc1010d4a0b0c82f5055976e144a4c7c231131d2d3e2c48ad693932f7c5a7449f9392127a406c099101928162c28a1a931f263c50250538df241461af8f94a09f1eac41d504d82120752825c4d3187e27ba618cc310ccd) (ReplayFast.packedGroup 6 0x19cc2024a838b122a0a8a5c6730c0921c63388870999716842008ccb141134ee33a84071a75452615b8107016d450e2f682371411413e37286e922850a96152904f0bf9451634283ba9ecf04cc4e04f4f89ae124a533d1470c5528064c88a67045a2802519cf4f1ece28ca8a1c2a7026d45063718de8a27b0afc1294f799fc61f62797cf2f21793d2607a90bd09322592364c7190d563de489e86c30d923d2407584d70aa9212e37286e7109544fe07387191e91251e4a38133124944f636186c900e201d42ac50b58d221ab2027c04f21693f0e0808fc2a2771bf41a851398ab6155c2c187ac86db0bec144836c92371b9c1c5891aa26b14fc3a85133a17200ea88cc6e706920d340fd90d9184e057a1b4c38d06d121e60118878a1f3016c05e4fed8cea08f464f4f778cea181a789c10904213a962d084010a4939be737803a9d2b13647bb4c6b9d2a31ac6be4e959d4a09ac1328e949d4b3a3413b8ea49e0f03e414286a92231082e2ec820a9e0b086c4b54ebd8b4643e23f8c3c1090a1fc41f34e1580a6385275dcdb5078e00325e5c0630a490a7e27b8bca81e70a7c0798fec9d7319cc3064e938b4614aa68bc4fd1a2d388637483230e2e1b8270dc2cb04ad34862658d2098c71574381870f137509d6077807c84d309d463182691da2098475a4c6398c609e41338ea298c73a4c1368e8a84eb09d4141827d04e23a2213ac26904c609d47524a73970e318a134ce951d1a09a474b45f987be17e24efc9df1d763c1430b8f1293bf277c75c86111d79277e30a86131e0d18f66ee8e1b0356388231ac63d2266278c4fa863513d5195e4f1899704622632324c22b045a29ca31ec6570c92278431e89de8c9318dc32489e88caf1914328865716e93fee02b8ffaa26744cc5bd864116ed44ce31d864d170944be3298b7a8467012414f8233198d396616d86969ad339646b4816d02d636726b4ce591ace06146b44e59830606040b48e58a25b12240a3512b84be0cdc7d0512980661032893c03f0145449685c81469c2f05a470b512381ca0be2890c0df0831447e1b1870ea23b0f0c261841c98eb008488e417782ee080c6388c750fbd440e032803b07ea440a7e1c2c31f86215288ec0370819446e0b0816b1ba13f1604882bd05323f1288cc2bd05d11dd63ba8762a22f015c1248243126319d4302492f926a24c42d7892e837704840dd511580aa0532889c4cf079a02fa888c13703220bf41ae838100c20c8a887c61318a21e8c3be865c89631854258841ca217267420e9109802600641ed48b1889222c2883c3c7203d0e3e338838ea20b12ec275510380ca092a880c25b048543fe1bd8326943b288c39c8a1ca1fb17bc219862e952b050c54a48658dd2219287dc5a1096d43e678f85248b7b16f43b850f78e46149a878c38121e143d62828558a1e70d747cd50f186ba235a562c881158943be03282e69a230afc6884885820222120dec1bd033d1a0e0338682a1db125c34a50e9865a0cdc82150c3897a14d462950bd89860f0c20d43a5874a1c92436c1e910d942d61df84430a160f92854c0f900f9428e3ee83e68c6323a439c8630a12b0fec645463191d231b4318508d82c605846b950878dba1b3c1a650839996182a83ec66d20770fec60f502d8c4a2c7a42ac2c310a9335e0f18cd6927702cc49d502b8b4241f2504c6731411331e0798cc6882719d420947b586f61ed2807c1190fc92e3601c8b8c98b70b3c86144b184fa316a257c4b10e3e12ba622c2c1208e1ee46224fe785e60bb40754fe180aa02127e8c3870e493efe031840a9f7306c47c68fa68f1313d4098850f0f1206c27bbc2d5172534ce7bb86aa994f02a469944b5812a026425a48ef91de329a7a6c15b0ab2438c2ab4ed782b60d32737d0cd21a138e636886d30255385608180b89adf17ac1fa8604832703cc0c94d5f875600326a3c6dd0d9e0d2a674c6230dc1338637e862e997f14047d44cb5943216ea639c1ed1f5130a60ea81d102362caa5a3c06302992b1e1848fa8947f3f6c5638b46942717b401643d78a060f5a4f6c6ff205921fe12090bc90cb0bf4550433986721b82150c2890541203674b8e09053a3b1a3fcc06104851f7e6388d6f18e6356a063c5b9018e10f23edc417167d1b063d788650e0915de1fa84ff0a550c3e37d87da85e31e0c35842e781320b9a114c65b0c8627b20e7c059143106ee0fa815e805b19b4303401d870a007433681bb0aee1b9433683850b461c9436b802d041e0834044843d039e16e4063800d21be1b0420089ef0a56050c67040c7818e08a20e7c66d05e20eac00690a30d5506fe025887e805b1b941c287250daa30a401681bf0c1506ee1c2801d0cda1b940e781bb18521c942bb81bf041a1654187818d0e0e16e421e80c714250c3e36686d70e920bdc17883ab001a1c1c7ba880d0abe13442aa41bf870a07440ea90ef08fe1f7c1da41bb8cda1acc0df81bb038616940d383b107562a542b78595147e0c3c3fc87351693420c5354a4782f6403a51fc7f913331cc41f549818dba087481d47f99cde3b1471c90e91dad1ed617f832282f733a40bd81651ad106fe1c2801d0cda06fc2bbc2f5056906fe2b785a50e2a073c1c2866d037e08e4120859514320d741da83bb05e22a5418e8139074215dc5108a9b04be1ed418782410816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376a080c06f021207c45e882d701d6376c26b8de30d3e133c6ec84d51bbe12e41d58dcf0d620a0c08086631bba1d142368dd5095e2d1422b8ac08cc71c0c23085d309de20143e78663124e183c5d2915508d62b6a8e1c43f08be10e41e28dd498df06346e4401583ce01a400790391f9e422c00a8258801f003c0088c6e93ff09644ff8c409a831a946a051bd83b646f28e0d1bb1b8546fe3548ddaa1af048c86b51bd9b8607748ddc3411ba546e62e78ddea36f042c8dacd43236704348d8c1691b8d43465e48bc7024e434401a82d70c3a097a8d7c3410662370c8d6c16f1ba146ae2a78ddea21b12fc88651a9874e37428d3c109234b371c23691a382da37728d0c6131bc1467e8b48dcea33b01bc08580ea9fb71cc47ed519b81220b1c81c48858182032c25e84bb097e13046eb8dd91bbe378c04c91131d2a22146e75199850e3782555c8471555465e0c39190a32b0cc46e845c1883a2a6430786151bc6372c2e08b1ea327040422088051aea1aa46f05191a14a37728c2c3411b95460e0fe815ea2ff11046ea805922fd43b630a8de09f6f13046f149e7843637244c185c0930b37346e48dcf055e0a644c24983978e2f240118039044608844f382270212042c6e782af1305261613c89849307373414c8ddd1bb6371c2ee8de104f2260a4f3c46d0a8610dc06b80849327170412f4695877e462425e8bd1230612c42fb8dcf02021aa432f86151b960b6434a841b1326134c6ec8d7513ce43b24c9c10900de124c0758dc303e63eda34ac5f700a20efc3f1874121da1a546ec84950fd61d5c3f4876d23123ecc6a191830962134c6e786a9132619727d9c0fb00f9264e3088de30c2a372c16c80730fd61d5c8188bd1097a01b40808943230a350c08480eb03ae07c481c82c11ba5197e7d9841c8963460c8c68ddd0e8a37541df8109231212f43428dc922aa0ec46e8827d0962372c79c8a0d00462c7c3079013083a264c3f483590cbd460e8c68ddd0e8a37541df8de310aa1a7c6e786851b92460c13e918f876237428c6c109082a15748c684710111463602c8f3aa317040435484eea313113422484411a86461e6ee87451ba946160498dd910aa378c2698a26a30718446ea9155088a2a647d9cfb30cb9410e36f86d117922f1c30786112086375a65ec091197946061368de0a2ff10fc50c4d2182020b34135844d1a411a266e68cb90f461dfc34486651eea3762444c61304da32e43d1877f111219948bb8dd8911322248bec4c11bb545ee309826d22e60afc1ed9179843237326b1c613113a358a8bbcddb10aa3dd46eb4e1b9bb6183c15f889d17a201dc16f8bc9178e455c25e84c1097e375c6f18ddf00ea22146e3810f110e374c0b48dc303fa153c70d8750913b000c008889ca2eb024c25d91569c37109c2168bd104da186c30780751c363f943a6807d007a057c09290dca03f153c5a148859bc218946e5826d057e183c6e68091043232e41ed908b0f6e22146ed86a909760b946ec8299226a1d446e4854f031a2d0c6a1488583e6135421685ce90d7378442ac2c30d4a040425e806d0896221442a8285050609b413c8d431ba2372c6e4818d0662371c6e981dd22ea2a641de8013078633b44358dd90bb2125480f5175910a215413c8dc9050a350c1418dd1031a371c1368dcb0662374c0ee8101058612f40369031207245ce0488dcc910b184422582c30d4a040425e87b70f661eec81887c70eee2a64210868d110a13bc1de83c30b6212546ec901fa03e377a8b8c4bd1bb544e66f082670d0a3722273c2cf09821cb42e9868d0f8e20042738495091a361a42cc69f1bb50dae42c836a984319bc6105105a20a36a42268efea20b11042238db6a1830c847cd8e7b80c20522726c4fd2271392e6968d719cbe04d473545438a8614ec3704c7998f235c473d816f1c9931e663c8171030e392a746cf510e621ce451d49fda19a28ba48cc6ff0aad244e4fe89190266244a4fec12f026227f2744c4f70b31390e5a28e429b0f361c722849b1bb5361e24e84971bb1215e07d88571ae91fc624b87f09b031b94374821b049135fe25e85dd089213ba6bcc0250871274e39c89d297bb125c6ba8665090b200c5ee84849aeb125c8824d63859a09cc8ab4d51a0b213aa425c05f10952aee1648aba98e331c474b8eb504ca367a638cc7104e6099c6bc4c719d1609fc6c1427b84f63a341438d7484f709ec13e8d86970f2e1c85890c098d707e47ec4c6984ce09cc6bf47df98d61f7c7448c688fbf31ac13c827f04ce36020bbca15070a052a0b2cc710fbe05dc6a881651ac545be0b48e62a2db11342208daaa2d7042c0455169821602228b1c063023205325e6c5e71799454627e8fd4a00b050c1c485a3200937b63399162974f0a2445bc099012a025c0508dfd1bda11f40c788b68c7b2e9c31e4bd197a245428b3c73911e545968088bdb0485458e2d08401096945861fd8d169863007c0188248919b2334476459988fa30c42cc515f8da61b74314515d807e198c13a877d0ead32b62298cac9d1309cc142827f1d1123365ed88cca2b7436c1cac39505410dd604b830506e945661c182b49a271b4c68951559b9217dc6ea4c6998d235d28a9c0db01ba1a6a8a8cc6d1769453e290840ea29b40c420e4a41812e0dce1bc837286f7025c1bd8a40880b) (ReplayFast.packedGroup 6 0x108421f808890530404162cdcb058a37323e7c10121da372a3e5cddb0e8a371c25e80ff0202372c16590ed00291d166ed84bd0202372c25881ed03e607c46a18dc51bbe374c07d853701c11a9e6ed84bd0202372c29a816d1b8e12c40f681f11a8637146e980fb01c1197e06980888a870b2c2a18dd287b707f40f983da8a8707c40fd83db855e371a1cbc4650e8903f638f86b281f303f407c82219b8e02b46a141018202034c072822103de371c1cb8d4302ba0cd46e88f390046097c30780d31e7201646ea8089087e015c0c28ddd0cc6376c6eb8de1097a0efc8aa86a70cbd0e5e1ed82218a8608846f1810101a637841cb8dd70c221f3a1cbcde1015a371c1108de31b8603944f3825f0b821bf430f8dcf0d42446c6f182c3015a371c08081d717922f1c198832d1ba61b8440587b30f960e5c3968ddf0a92171a2a1c2211bc6150c6a145c388ce3782110cdc30202034c072822104be40b43078dd70f9e350c0b4816f1b8e37440f681f303e237145598ddf1ba6170c43647cf9bc23ce42e0808900ae01646e7843f1baa45541df8ddb0d5212f432f422181a6008c79c8dc31a8608846a182af82d2370a110c21b1b9a08840808dc703da07c40b78dc506ee374c6e8836707620aba3a2c4bf0d050abe6e68dc91b9e0abc14c89788b871dcc3bd90570fd61d14109821b1b92373441282990b851d1612f902d0c1e375c6f084c908a61f3a331c0e701a611b40a9c917010904060a98dc301a6198c6a18f3900ae372419a81011ba1198e0a98dc307b707bc6e381810cc5054e07281531a86150c0b4807b1bc6371c1ed81ed03e6086c5d28ab31bbe40b43078dd710da14dc264877b0fd610820a9c0d302a637842e08dcf04f220dc6e445d58762371a1edcdc904fe3782103cddd0e8a350c0568dc702da06146e18dd1040e0cd46e542079bba1d146a180ad1b8e05b46e181f51b8a023c0e680d31e72015c6e4805903ae0b2c10a8de122aa099c2ea83db040e242c809890c8bab1d146a180d31bba02b46e3816d1b8607d46e282cb1bc201ac0478089087e17540eb80e70c1e376c07f8ced221a373c34e8f2889cf034c0fe8ddf03de371c0fd8dd31bc2060c6a180e701ca022479c843f0046009402c8dd51bb61a7c273860f0c26097c6e547459bba2d0c0c181ef1b8d150e6f087451b8e07bc6e1816f0a851d160c085439ba245f43a28dcb0a860cd46e147458c2609cc16681d71052370c0f78dc701ee1d146b14829859a05a46e381f303e2377c6e982570f3e42bc62d454382d2371c0b78dd102a62d0c034854301f6376a3e7c5370841150e0f88dd3059e07cc6ef84cd03da371404781d7183a1dfc6f081f11ba60b3c0f98ddf0e5a13342a1868d0d42170a2a1c0e701ca2f245e3860f0c22097c196912b1bae088c2a190428f8f01d45e880eb05ae0b4c6e68dcb1112373a3a2c4651bb516ce166827309721354267868d1bbe376c6ec846501f645d42d984ee8e8303ec34147039e72350a015cdcd0a5e00e4018802b0592378c38188871bbe14dc6eb86250e17135c05f4703857a46dc6e7425588a609cc30a82548d2b13446ef45c182163ce46e18de1004a00f402b805922aa37546f08ddb08ae02b408580890d2a11b46eb84bd077e17043f1874107ce12542488d868d2b468c6e3468b82160b444c946879f660a1c331c3351ba1197608684928baf12f402184651f661d5c3bb87550eda1d343e38fe301f6175c6f1869f0c222a6427784eb0cba1c9c68683bf1bb2128c26887f71bbe1e442d886870d1a0b244cf45d7897a010c2328fb30eae1ddc07d84d91bbe1a9c2eb427d8d3e3782080c27d1bc102b608080ad0d2a375a080cde10202374413e8c6e8203198c6f040ad9bc202b40808663831a372413c85c38762373a080c0ad0b8612c40808de117a204240378dd104fa0a0c6e48dcf00ae26fc10086270696109c86645c3896237840c683351b9209f46e840ad896237845e88109015a07bc3a28dd50b86373c8a386630762133c6ee8dd1095e361c63145c385be02b425883351ba202b42588de10cc63cec6ee834500461c0c385902d1bb61ac46f1869f13e902b66f084b100de04240568ddf03e62f4426a80eb05b2378c8a38dcf0d4237340c68dc9055e0a64358898a815b370c49384b10202374c6f1872d03ce198c6ee85330f9e02b441485c2815b12c46e689271bc613340808dd30e5a37843b780ad099e376c6ec869f157502b63b780ad0962373404889271bc613340808dd30e5a0b3c0f380691bc22f4408491471b9e1a84621868b0512416c6ed49278962279c81645c38b86376a3e7c4b1021203944f3825f138a10b404447458e8a377402c8109010a11ac8c68dd68963372c6f081090962378c3e78dcf0d0a022479c8dc9087e0164133915510b2443a3e7c7cf1bae3784350826d021202240c6843f08d637248aa910e8963372c6f081090962373c13687cf1bae3734044818d08d637248aa82af1bb60a644c286a90c1a19b44c547cf9bc209b434ac663231a3772331cde1021202240c68ddb08da37243318dd68963378408486950112376c23684b11bad1a5616a8bd102120ec41d583471e9e01bc1a381ef1e76007c0108e95217e057a080c1011e75198e34a918d230d04066f080591baa015c6e483311ba2040413e8dd70d2a)) (q (ReplayFast.packedGroup 6 0x95c3e38dcf05a6374c6e6836705a2372c10c80e9058a00dc82b82950cca2aa23e3c25701d20494091803717922f1c3e38dcb0fda375c313815b017d1fb60908dc5071a023c3f68d4300ce132c4278fc31bb5213e1428de08fdb095c06a88ba8f8f45f41c680f922f637821c6c25701d203540908dc5005200bc0f281d903c6377c6e38dd3110e02b45cb82d71bc6350c6e78dcb071a375c263cd211bb50e3606283458f8e378212bc02f0fda095c6f1838d1bb20d146e3865d1b9e45dc6f0434584ae378c8be81211b8a07641a28dcb04ae378c8d083451b9604846e2808f058a00bc01480c50fda03ac07689c510550e360ad838d1bae095c6f184c7138a00bc01480c50fda03ac07683451b9604846e282c5006e02fc30789e723710e3612b8de3068a372c30b8ac084af27140178029018a1fb407580ed071a374c1a28dcb024a048c162803717922f1c87286970c1e188434e8dd71bc22b046ec848d092a376c25e844b09d6213c12b4ac1938a00bc01480c50fda03ac07683451b9604846e282c509862b040ec8dc7015a2cf48c488271a852b06047882a93cf023c0f2882a938b00bc3f683451b96262e54c8de08fdb0e346e983451b961fb48c08dcf2272350c13791a88fdb37340908dc50fda375c26a84cf09ae377c6ec90011bc51fb66ed83451b96249c6e684b900d604846e2808f058a1fb46f184d91bbe07947fc47ed843212e40908dc5058a00843cb86170f4632f43f581e50fda377c1e184d11bb11fb625c80d7083a1fb46a1843f01090e360908dc502220e344c5878113ce136426989c51bbd279e1c68927024237141a28dcb024a048c0178bc9178e279c30786211bae378454c8dcd1577078c1628037197a2ace2618aa993de376254cc0c504da09cc6e7919d1a85279e34d838c938b37640cc83671b99264e2a7870a93170e3449381211b8a078c1a28dcb00d6023c0928123058a2f245e38771130a377c6ed84bd0976375c6ec854f0c42444a4c2c4bf1bb50e364938de3071a04846e2808f058a078c1a28dcb00d625e4823824523420d146e58c3d1b9925e60918121099a132c2638ddf1bae37647be9112871b1bf43078de3024237140f1838d068a372c035812502460b1401b8021006a2f245e386e10bd237341bb821906ce25e44128295052e19946ec917d197a091c6e48881045a377c3968aa892f3023c162905722fa42721a2c1211b8a023c0928123058a2f245e383411ba6078c1a28dd700da242c4298de30996373417789278442376a1a2c123024a2f245e383450dc200d430f825e8c4f187c31386e0921700d412f42c5858a378c1648dcc8cbf197c0ab42c58222242c26b84d909a6376c6eb8ddf1bb2245c1628dc30a6e21b432fcf5b21790b1616283410cbe374a48bc44d22fe350a486c7fd1b85242e16282bb005e03146e682bd058e373c6e9919d235e350a444c25f10a7187467447cf818a057a242c4c11bb2361c1ed8665078212123bfc1df221916ce30982cd04e6094c3d187770efe16ca353d19d236a03aa331c06900d646146e1465f858e37322a1c4c1059e40e2258c26b215109f66eb827d0c22378213ecdd7077e12f421f841d2062201413e8814867337546eb83bf097a01b404c843f0442031426883391bc612c46e38475021646748a382d31b9637346e9861703ba45348cd44b19bae12f421f8221018a02b40868d43228e372c30b82cd104e09bc8c7433989a2031416a919d08e906163f58dd5044203145e48bc70962375c25e8d7f2186314c45886a51b8614bc24a8de3186606140af8dd10612049419c44e7a3163782258c43f0bba08846f086a909e2125424543db844237646c384bb09d1081e26b80c505aa2f448ce41f7818a0aec161919d1b9d03160fb8d43018a10fc32f41f7818a376c0a9c4651bc103166ed80c5097e377c0a983db1a85054e6ed80c50976376425f8ddf09ce375c0a98ddd08da44d20a9cddb018a12fc6ef81fd1b8607cc080c16d1b8d031635384b11b8e150c6a181531ba607ec6e180c51bb608842738dd70202372c0eb80d302da3774236820122d2372462c8dce82a71a9c2a18d430962371c2738dd701ce034c0fb8dc3040e11b42a28152840f37740fe82071bbd07de0808dcb1bb6088416584e71bae00542978663234503166ed822109ce375c0808dcb01ce024c04780c51bb237141e681f503ee07e46e18dd31bbe00542978533086e11b46ee45438962371c2a1808f1b8a07d415745439bb6088435381011b96075c6f082730a86455a258cddb04421a9c0808dcb03ae12c40f681f11a8637146e9808f05961f2c8ab422181f603fc11046a78c1e04046e580e701ca3784309869b1bc5139e0808dcb0d4e370c0fd8dd30596376c0f78dc701fe139c6a1844d097a1f3c41387cb84e63782273c4e70cbd1d1622088ae89cf376c25e86a71b8607d46e2808f03ae04046e5806b03de371c07f81fb1ba60b2c81c903103fa377c07380e5087e443434e88291bba14c42108ba10c1e1a646f14207840e139c6f146a79bb612f40808dcb00d6075c3538ddd0e8a371c07f87cb0a6e377c0ff81f91ba63714165808f207240c40b48d430cbe20a621f846f1bc2214c6ea47cb9bb61d146e380ff097a04046e5806b03ae034c0b48d430f96374c0fb8dc5011e1f3c41490392062) (q (ReplayFast.packedGroup 6 0x3e0078dd702ae371400a84c90986377c6598dd8802b376c00a80791b8d00560078dd7024e372c8c4802f005200546f1868d1bbe3a546e78155015a350c8768d1082ab00546f181271b961a346ef8029005e01e46e380ad1d2a350c1358dce80f300546f182ef124e049c6e5800f1bae01e46e18069058a00840ed81692072350c0b690310529005603c8dc3004206146e780151b8e05a47bd8d42802b06146e7815500f2370c0938dcb124e0b140078dd70c2e00541ed4185801e375c0938dcb0c2e249c0aa80791b860b148c0818503b6371c05684c71a850556493800f1bae01e46e1852f024e372c3468ddf02aa076c0f38dc71ba602b43a98d431bc6376c69083ab1b9d05560078dd70a5e049c6e5868d1bbe05540c58de305de136487682c5024e372c017898b1055062e0aa81271b96003c6eb80791b8601a41628617031640e441590312116095a0c5c68d1bbe00a401780c501263764268900901d505563468ddf018a03a42e441278d1a377c0938dcd01220b141688dcf01f201e46e182d71ba6079c0748111018a1e947e741278d1a377c0ab8dc500f2370c1628111018a249c09381551bc60bbc26c8fcf03ce374c86885ce82ab049c6ed800f1bae01e46e181110b82350c226890b0c1e10843f38f591872374c0b79194824f376c3468ddf001e375c03c8dc3058a00d42978155024e378c2e08d4302d2371c3538dd90a66062a093c1571b8a04a4093803517922f1c44445c1801e375c03c8de10b8221546e7475389b23d0a353c4d11e851a3603c8dc303d2003c6eb8537058a044449391731f9d14ce307825e87b70eac6e942ef806e024c6928dd8852b37744148a1884b343b40c2c99d2212108a0abc00f1bae45c404781571b9601e46e181e104b2373c07c81850c1e0b148c0882a84b309646f180791b8600a401780c505aa249c35382591bc601e46e181e1011e003c6eb8069058a12e426984d9183a37646ef8ddb0fd60a520c2c2591bc601e46e181e1011e003c6eb8069058a373c07c82ef183a1fac0c284d309b237646ef8ddb052b0f0c29b89170835061606282591bc6373c0c2802f00520a52177cdcf030a09646f18029005e031425c82958f0603aa0c2c0f904b2378c0078dd7018a0b6c6e98dcd030a132440d8dde84b3249c0078dd7099601e46e181e1058a023c0348c1d0fd6411c12281571b96185c415825784b2460400c82151b9e10746e4843f00f61d246a14157806a055c12b80f919e2373a12bc18904ae0a5416b8dcd030a374a14ac1571215095e0078dd700f200a401780c50972132c2648de31bbe0b64075830902561414804418580f2370c04781e1058a01a41774157801e375c8b88079001e06240ab89271b8607840478dd700d20b1408880c50ee23d644368c411bbe14bc81a41579c72457c31486db0255040609381290c4d03061d491b0801f01e46e18069058a044401b800f0972135426784d71bbe37646ed8de303d2024c1108c1d1f9e1ddc29785331bba030421d843f08d237546f0869f1ae9030600784d51bbe01e46e184b903d2376c1108111058a133c6ec80931f9e01a460e8777208e1dbc26b8de301ae0084307842b010a350c6f084650d3e13bc2d8868c801f376c01b80c1086e01e46e1800f1bbe14fc6ee81010f2e350a080c0ad0201003e1108037018210e430784370a0a14bc03c8dc3058a04445e48bc703d212fc7e7808f001e37146e581270c4d030603c81571eb21d4c0c28d430182372c12b8dcf168611a40ccc1991ba9095e01a825705a20a52060c1851a86055c7ac87530ef2091421f82c5071a1f1c6e780c104ad06160ab877b0eee10fc056846b08da371c6ed8dd51bba17741ed81851b9e095c1038fb68f8f10fc16287cb0f37001c03e438d84d612c4003c00704a1055e03c8dc302ae07a40ed8ddf1b8e02b46a1879707190d161a28de28f2f01e4381c53f16850e3606285ce82af1c0c6e9843f00f2370c1628111006e00a40ab852f071a02fc6a1860f02d205bc6e38dd11bb6378411088850cca0cc46e54703887e01e46e182c5022200dc01481e7187214bc05f860f071a350c5a1816912f6371c6ea8ddb1bc22214022822104ae19946e78dcb0d520a1431286830d622252332c273113a20aa1c6c0ad2349095e03c8dc300d20b140888037071a0b441698dcb1ba637340f3809104ae249c81c438d80f2370c014802f018a1a9a14ad17d1bc6189412f4257a02e422c0ab8867187906664a18de080f30b140888037024237140478257071a01e46f182d505b60b646e78dd31b9a372c07c836700d60a543328dd71326377c6928dd9033213147ef466584ae01e46f182d91b9619946e68219058a008406a82d51b9e1c0c87682528e0709ac381466584ae01e46f182d91b9601ac0908dc505aa373c07c838d01d2023c162803721162acc81c429584ae01e46f182d91b96373416a8dcf01f20b6c6e980e902423714092812317922f1c30786211bae37841368aba80f3095c3e38dcf05a237346e582950f3601e43078cb922721f2c6a14079852a1e6c12b87c71b9e0b446e5806b024237146e68219071a023c1628979213a19946eb8797227201e46a1466584ae1f1c6e782d11b9604846e282d31ba637341b3812306ee03a401b80bf1efa377c6f0872d0c262ac214ac1211b8a) (ReplayFast.packedGroup 6 0x17646ef826d0582340c6e9426d83b6112c25e806d04da3f8c3e48013083909b6354844b107e1ce4330422d80d6375c6f08ddb089612f40858dcf01da035c06a80810c1e2f440568dc715320afc13685ce810301ac6eb8de117a202b46e380811b96185411680d501ae03b40858a991b9e376c2e782bf097a112c136c4c7192e442a116c06b1bae37840408dcb0c2a00546f18bd1015a371c03780c5045a01e46e782d50b92376c0758dd9097a112c26c83c31bbe1074796881480f3372c0358de117a201bc062826d04fa03ac03c8dda84fb3784136806b1bae185400a8de3015a371c16d8dcd1ba632e47b6880a845b01ac6eb8de10102372c30a8207237e373a103c06b1bae00546f18de117a202b46e3806f018a0b542e48ddb01d6376411084bd089613641e18ddf083a1764818880509d22d14045c0591e71020600a8de3015a371c16c8b1f174a46f46e680231b923ce4048806b1bae01b46f080ed0216373c6ed82bd053209e425e905e80d700546f1806b010208b46e4808b1b96260c58f408b9bc200546f182071b9e376c354808a845b02046f080151bc6081c6e7806b1bb61aa406a8ba51b96022e15f826d011620243dc82e8811702046f080151bc6081c6e7806b1bb61aa407c84d7015a371c04584390e1610fc8d38815042746ac6e140819bc200546f182071b9e376c35480f917a201bc007860f0c4a372c15f826d01021edc3dd908b0eee094c10982151b92015c0fbc03b01170f141e68dd51bb2115c6ba4081802a378c1038dcf1bc218946e5826d057e376c35482e880d700546f184d717a201bc06280eb015a371c00a8de305b6374c6e682071b9e378416c8dcb04da376c354880b105e1eda00acde117a201bc00780150c1e184c3088dcb1bae37346ed822109821a7c0408dc900ae086c5d2803b01aa0ef41e283cd00d637546ec843f17b902066f080150c22375c3098dcb0c1e020406a898304bd02066f080150c1e18446eb8ddb0d3e130411086131b9637341648bd1015a371c062806b087e11ac2368dd51bba177427784851012133c3dc91471b9e09e414c82e480d7021454b8d78802b376c00a8dd71bc221546e7916900d6377400a8dd71bc221546e7844b0d3e08840568dc708de37541b2827d2062377c4028339010101ae03588e3002a375c6f0844b0d3e0884265806d17a202b46e38d7f100a1ddc818841d08420f0c29785311bb2377c29984d103ee3072035c0151bae378442a8dcf0216112c34f8221099619e45e880ad1b8e0314316914700d6022c6ea846f1bba35fc4029031083a10841e185310d2a3762045c0151bae19e4316806b1bc22f4406288551b9e042c8a3844b0d3e08840568dc706ca09f48188ddf100a1344040cd751bb101ae6f08855233d00566f0801501ae133c6ed8dd900d6373c040842b0e92022c6ea84af168a404c8aa8457157d020600a8de11bb61a7c0568dc709aa377c2ec8b65002a376c0358dcf010202b46e384d51bbe17642678f210ce219b43378a3516ba2c145b1822d0bca361c1524081815a371c26a8ddf1bb617644ea84cf1bb2376c06b8de108561d240459155095e2d1480989b880d700542678dd9012602b46e384d51bbe077c6ed85d91bc21a7c11084b901ae19e416f82c30d6201ac4f48893085613b40458b4480d70b7c6ed80d701d2378413682791b963724148842b040100566f08bd100de003c5e48bc7002a01ac6e7826d04f20a0c6e58dc91ba2015c10d803b078a0f3c1e891170636189c37086ff21d101ae00a8bd1018a042c8a391391b9500565e880c5002a372c0358dcf0216451a035c0151b9602b46e3806b1ba607746ed84c11bc21a8416f86791bb61ac444a88931f8501ae6f086a105be19e40568dc71bb61ac48de8663098222547e140159bc22f440fb80150196216434440159bc22f440fb80151b9e03e435082e900d62f44037800f0f6e1ecc845899b04a631446ec82131b920f3402b803a802b2f440fb80c5233a37341698dd319721e7c857800f018a020400a839285d303e417445cf857e12f4225861523162014818908b1121172626982d52339170600787ce8a67371c06281df2042377a263c0ad1b8e003c2ec85dd2322377a1edc05714310d9625e844110a10bbe0568dc7097a13646ef917f0bb2139a03ccdd71b960afc11084b910d6378c26984d91bb2377c48b807921da442a03cc1df03d2371c6e180ad00f2350c85e87e90fd609143ab879a858b077c6e342919b9e1aa407c84d7099e378c6ec825f043637246e6827905210abe0f481eb23810a5605f8ddf097e08845e48bc7137e3724021829509ae133c6f18dd91bc2119413f869f00fa215c3ab8dd50eee0f1427785d31bba11a421d85450a76370c89591ac852b062c0628c2a817f031426a80bf05a2062c61540bf852a13546e782af203e02fa157c2951bba118c1108039077a0f141e68dd51bb212ec58f8dcd1bc61a945ee429589aa347c0a9853f1baa02fc8898045006637646f082571b9e0a14354885684af03148a3818b821a371c0c2c1811ba20cd415741578aba061c6e883351685055602180ed030601f46e38277021a373a093c2bf196e422c1c6408784d60afc07c860f22ea376470d8de080f3003c06288ac8053003c062815f0a9e377c3968c43010e00561b28fa91b89)))) (q (q (ReplayFast.packedGroup 6 0x350c3e58005007a04346e38ddb0b8214bc00a8d43030637742a285411bae377c25e81df00ea06041658dd10666374a01ec5c1007a375c2a28ddd002a350c2e185c1007a375c2a78ddf0a8a377400a8d431b9e01c46e58127100a376c25f85d309cd00f66e780711b960afc00a8d4304d6170429780790e9a3f8c7f2803d21da094c00c841e807b01e43a68dcf00e2372c15f85c10a5e00546a184511bba43b42a0803d1bbd01e600a8d431b9e01c46e5826b0b8214bc00280ed01a2033c0078bc9178e1bfc0438ddf0a9615046ee845102aa01f46e4804500f23d4c5558dd4810f0afc00a8d4304d60014264807503be371c59e918900d60e34004890f0f4501d600280ed04b101c66e785c10a5e001407680151a86019c0078341066a374c6e882c1050201c46eb80750e9a465c0c28ddf1b8e13241578b3d231221cc001806a80eb01c46eb80151a86373c00783411ba60b042e0852f000a03b40338fe31bc2114c0ab8ddd214a377c26482af12a101c600a8d430b8215140ab8ddc807b13247f1800501da00546a180670842108c2268013167a0b143e440298c1e1082002c00f018a00f46eb8087000a13546ef81e91b86057c043803d1bae001426a8ddf03d201c46e14005810e376c01e8dd700ea00146e58029002a350c0568dc303ce07840f48dd31b8a377c04b88871b9a378c3528292815b17040568dd3010e00f46eb8075018a01c46e181e103d237146ef8097110e0d12038cddb00e200f46eb80051b9600a400a8d430a8a153c6ee8ddf08c6174c093880509cd02b6043803d1bae079c0f582128103011422c80810d061d340088fe504a1021e6e68ddb00e200f46eb8029000a372c15f80151a8609ac07c8067012232f481c860f196e02046ea83c5010e1eb47e18de2810f00546a18029000a372c21f81268103011422c8fb280f300546a18187065e3742038c0151a8601e45a18071007a375c68f853f1baa376c00a8d43019600f46eb8029000a372c25d84591bb2021c8894079807a375c00780c502be153c038c9851bbd00f66ed8029000a372c15f80151a8609ac07c844d097a43b4413400780ce40e4341908b000d001601e800505b2378c0148ddb0d4a0b7c00a8d431bc21ac41428465136100f600282d91bc600a46ed86a50982373404882d71ba60aec06d807301f200546a1843f00e2372410d807910d6375c6f0803d1bbe097405f403d802a350c033800f03d60e5c3e4803d100207da03cc0151a86213c0144071808609dc14c82e300f900166ed8073005203e416f80151a86019c0628de117a20a14354846501d612e403882911bae21546f184d909a6377c6ec82af012600146e18335068237446228dd2800b14dc32f90bd000a1fac3ab806a80e300546a18de108ca00a4354828505be01c46eb862508561ac44d840718c1e00546a1802910aa378c2698dd91a1a1fa43dc8f071b9900a66e780291bc101ae2268fb28057118c2e988c71f6500a600a8d4317a200a43078081048a00a45e880c50c2618546f18dd705aa0aca014c0151a8600a40398dcb04e6223c014807500e601c468986fd069a01c46e1801500f2350a014c0151a8600a413982871b9637440c285d4805300ac6f18bd1002a350c062806b040e372c31682cd015a03ac6e6892705a6024465c8dd30f3e422c85782210052370c0f3917d0cc9088600a8d4308be119c6ea8ddd1a3e45f45cd8dde840f01ac0158de317a203148a382211bae457c6ed80151a86114c5e8800f17922f1c1038dc904361bf45558dd506ca01143f587571f65088625c800f09aa10c421a842b1bbe088401e825b1ea9088600a8d431bb6119434f82211f661d543ab876d0eee198427787010ba6164c6ee406b97a200546a1806b048b372c12b82d1137e37241038dd7052a376a116cfa104bd081e00a8d430bae376a035c02b1bc62f4400a8d43018a0b3405680eb1b9a249c1698cb91ba61e7c7f290af0e9a081c6eb84cb00d5081e00a8d43238600546a1807d008a00a46ea8b43078a11a421c40ad859a00546a184b9124e01ac6eb8ddb0d3e45e42d9406b88a6209a015cbd1002a350c06282d51bb603ac11084b909ae134c6eb8dd91a1a1fa4122806b0102254c0218dc9137e00ac6e54081802a350c139827f1b9626fc6e4406b97a2376c00a8d4309a6376426b8dd71a1a1fac3ab87e9048a13646ef84b908ca08840158dcb0c4601ac03e86872332370c6e88079876246c2035c0151a86003c5e48bc7000a01140218dd51b92086c555833f121900ae00a82551a850056040860f005600541038dce802b376c01580810c1e01ac6eb80151bc637845e8806f018a12f422586a900f20b6407584d305de376440283c3229900ae040860f00d6375c00a8de31bc22f44037800f17922f1c0858dcf1bb612f4225822d1b96188c0158279050637246e8805704360cb401d885315560ef41e98dd5083a37648189192805708b46e58de10216373c6ed86a900d6375c22584bd015a371c0158dc3098e462c40487b9101646ea015c22d1b9637840858dcf1bb61aa40358dd7089612f407680810c1e01b40568dc700de003c0ed826d23162014404880120621ee420e83650842202c00983c31baa374c3e48dd900b200ac173426d810200546f18ddb0216373c076860f00d6375c6f080ad1b8e) (q (ReplayFast.packedGroup 6 0x110c6d3415782ae185c22e84551b59185e77b84631b45055e0ab8ef88bf3050409d8cf88bbf19c448d45d785ee29722eac67105ea09ec07145cf8b46345a2e1c38b10e1111e12e8446844b096c11245c1885a1bec27e85548b6710043a5415782ae3c220bdc38302f5145609a85148b37166c5c286811715166e33e867f170514e65c48b910cf62e3a079c26101e514ce37d85588a630fe464544ef8af22c62273c5a10a490d16290834489c3018c8a7414f8912053a268c5e91fa90b5e1a5834d05ae08b2263ce771ca605a46c144b185fa40da251c4bd09d5128602583e50eea029224fc0870c5509ee5d9813684c709ec13144858a8206ea223c4d90d2d10c64fa84238e6227da20fc73313f110763808de88807136487243d38dba0c241838c0919150e5e7f585f31f12008c0a3439387f23ae21c6c63714890dfe48c8c1502b62d42110c4d104410d866d384991b490bfe5f98e5c85d30ba417f89b8868b018c6f2840e867303d401f89651a190cde48a843685ff26a417483dd13590bbe18f8b2a85d3269c4d442e5820a02ea171c9ef095d0b6e2628b3885b301ac25e8c7e859b047c6c542c985fa219483d42a593a208f406842998236067a0aac11b03da067a05bc10500b602da04dc5a101360a6415282c902aa11f45ad8585165d05562d0809b054a0b240aa851d0a3e31b459f890111fa2dcc2c18af909be0b347b18a271c8a3bf409783df14fe2dfc07c83db19fa36ca166cb7304122be416c82cd144d0b665b982091d050b3607380d71eea124401b80251c3e39fc740819f016e02142238c8e85932c4c2c28afc854b026c0aa851f0b4214bc2e382c916062c4c58485ab0e460a9452d812f06c238ec1aa89bc859314bc2e382990136055428f872305920b3423e82d916e63c7441182090f1a43cc72f812f03622a4455e42d98b122b7c2d582a506c2295c4da812f19010b365a78b5a859314bc21f82b398da164a152c35f1f350a6604d81550b4215745b68b0f16ae2e3c2c4858515e62cec26f82090b56177c416881d0b3606240c78f35156d026e3808eef0b42026c39c8ab481371c040aa851d0a3e168438f809b0e7237a456f8299054a29b41ac812f05662d844ee82c5845e19445f042b3a076271c5b48e47055f19144ee42a58e4643ca14cc5e10bca322c5b0409b8b42026c14ac7391611026e28e851f0aba1ce438f809b09c22dc414a8b610bca193c1ef85f9106220e43c887a70cce128c33c80a10d5e0bd451d4295813613845b888f311d21d2c5b486eb0c86179c14c8a3b052a29b47e489dd0cf20d5c33389a10e090a6639189dd053243cc53642998dd60d5c382885d0f7e436c149ca911549026e3808de905262d843a58b6901361bac32185e71476028425087fb0fee217c3c887050cd20d4c1448aa513ba1ed41ab8a6c81370a4c5b088f311d20a5453682f50e962da4375864301362174382835713b9026e391871f0fa2128404d82b4852b08f407c415592de39ac2d0894112b211f44ae851d0aba16242c28935129a137c27b85ab1e3a055439d881f07be25cc3ea89630e9614e44b442938c9e0f7c2f28c190bf103e638f872301f2290c19342918dd20c0c6da86e0850f28fc5b9427b98e209c413d4005800a18fc143864f0c862dd2143c63f050e2dea131cc7104f609bc1318d7c850f17d431f90a0850b19c46104283806a0084123428193a2182213ec27d1d863a7c1328dc084fb31a46c4827f1d1d09e63388af084db100c67342598bd2409212bc38121e20184879425585fa0c84517823b02b600ea129c5ef21090946303872111ad093e1178c02848b10b462f4221878e27ba109c37f06dd081e10381310266248a103c945025e297a0f0cc4f03c215e42bf8b1480e7026403982d91e6d07de39083b283c3313c5998c4f0ae62c5a0dec1ed1e2506660fc8fa883170c145634083948e020c0c58e1302fa359a0c5c17102ce356a0c2c6d10dbe0d2a0bfc6e518f505ee17a83b282af441422c8dae82ab11f424f829e82a701cc00841279ad231e2087c4fd1d4903e61fa84070a464322070c6e91fa1034633a860a81970e244e640c5a0f22d82060c02102722b2205fc23b028a0c9a056c67717c5021e36e86cf0691020e0bd8173030e05fa040c10700ba02e47918a6e80f312947fb4075823606f2038c385076d00f625f80f50932165c0ca87850f02020c3af84830012029200ac0ff11a5003e1c090f2800b2d545c08d0115e9000e01e8dc3002a350c8d88005002a350c0868dcf00060b046e982bf235e372a001c03d1b86001400a8d432366000c6ed84bf1bbe45c46eb803d000a034400a8d43021e1c0c442400785fe43fa001c003002a350c01e8dc302de03046e840039ba6000c6e59173007a370c0f3800501da00546a180670f921d346ed8007001e06646e7400f807a370c0f380151a86001407680d1019e003c5e48bc7000e373c0b78dd1065a0cdc0088dc9008609dc0a986828023086c5554007800a00546a1803d2366370a001c03d1b86374c0f3800501da035c00a8d43168605a46e38b3d021a373c1358071010237544bd8dd7089a001c001801111b212c2038c0151a86001401e8dc302d2371c1278dd301da003c062852f0dfe03841a88dc5060a083c0ce403d800a00546a1803d00e2062c6e54071802a) (ReplayFast.packedGroup 6 0x381249acf5304910d861b08caf092e12746a548e59c0e3ba424d8edc853b0a740e948c591ca23123b0c38b0ec118c62c88d348177041c05d461d8c6218723d5c6310f551f4631887d0820318c408040c98c62032232fc6310cbd1e36318878c8ef718c43bd47858c621e123b8c6310ee117e631885f8849718c412542818c620a021e9c63107a50a9631882a484ab18c412a42cd8c620b32493c63119f1248e318908086ff18c41bf40f98c6203e2148c63105210b2631882c8922f18c4555490f8c6243ba486c63121b9242e31889d091fb18c489f48e98c62440a471c6311d7923663188fe691a718c474a42e78c620b9a43fc63110fd12c631884b08ae318c42b843038c620c0a463c631219122b631890cc913b18c484444058c62101244ac63119f5224e3188c088d1b18c434648918c622e4a447c631172d22263188986910f18c47c548258c623c92075c63101d500ee318803a8f4f18c478f46798cf2429a150c2a117a51d8633b80b3056d0a86150883a8c6f194431b89ae8c8b19144d645678ace1e9a0bbc72102ed0a7663981d481470fc4273404980920a7410b80a30ec22092442c631027e433a439c25b213521c608c815e90db435c0af436186c235221f2c3bf07c921ae33787b690a3214419340cb8286032c36f8e9290cf050c06586df0a4d21963378a1490c305a40b08b9484cb38ac6ac82651c4d217e0a4832690b3070c641485782863a4a42ac4bd08351446279851090a31b7c295484f82860e2474988438dbe0c8a070c67101c120fe10790b2905f24f409081f5185d20b6398809a8c7318e44168b770ca62bb2416c6470c762b9231cc9b313c618e44f5474d8e9a36e466f8f0a88471cdc211474d9a121d346d8482b8e762ae2414c67308021684666482782522b22411c6cf0da21624503481d8bda086c303480b893216a2404c7311f491fee5198a008fdb1fb40d681ab1c3d1fb600181a91be51fa64a7894b0b6e25723eac7190d551eae04b8d368cb71fa4742464b819e0212150c7ab0541145628a909f1a0a2b8c32d89e08a2b145457a912f13e914563258d050c9a26ca18bc515026a0c5a1b2c00b07b5084e24e804b08820efc1b28f7907cd062e0c582131f51108626584208fa31bfc2ac8c9b0dae1b7c06447cd897612642749059014d1ed660f87131535187678f852a819327b4737406f96fe1ccc5bd401183c6335c1b387cd1f8e065a005c00b067e0cd402b8f3901aa2e9437e80cf0d0a00446c0821b00de18743f681190faa00ec21680c920c9002e02b8f3901aa2e9437e80110436002c828861d80ae1872005c0571e7203545d280110436002c30ec2490bd2445a005c35d00150406213810100750bfe5f982ff0f6a379a005c0571e7203545d280cf0d0a00446c0821b00de002c3128f6f0c3a11c488b82fd10a63c7c3f682cd0b1d1ed624e8e6080171f4402b8f3901aa2e9437e80cf0d0a00446c0821b00de187c2139117219a0d2c00587b50fdb20241918721183d1f4602b8f3901aa2e9465281910d0a06343e8401180ae3ce406a8ba50dfa2f44037821b101611ac34280c900221fb42f487fa8fdb1a1402b8f3901aa01bc10d8bd110162e9437e846b0192004431487ed0c061a1435a9159001e342a3f6c0570fd9032679c80d50daa3dbc314401180ae3ce406a8ba50dfa1ad43428bd11b02086c0378011217217a40c88249070e04f406486770569202e18482fd18120922404c21b032209241c383228ff7003c12447ed8fda06423fbccd90fc51fb65d286fd00ae360410d806f04920bf41c38f390d6a3dbc06782b5108e214c33b8f1f08211fa60b08e488fab046483a815e8fa30e0c1dd43778a42052a109c21306ed1f3e04788428f972cc45b047c78b5e16ac56847bb9f3a1c123dbc6e710c10dbe1bc836e8f2f1e5c7a247b580de015489947b392ea1ccc4b847ad898235022b9cb270ae62dca2cdc1fb03de0ed20e6c6950399143628681cc8123024415e90388acf14bc805856715b914e62cd85388987130c67590bc8f1b19d43c6841318111e9e8058acf0afa2cca3d2cea50db628223c4c2090ae61e223cfc1a31fb2203c094803701ce10e42ad46c18d823e9a3cdc01f22511e363c686048257056c0954797a1c6326a3c6c9d1047e18323c2c413204d1dee06d90cd0dfe3fa44fe4131928e04c40978a608ef3388c8468e4e8eeb1b7416b424f85f6093a3b8c6dd0612409a163c2cb058e3a823b7c9f90edb1cd44ed4317976e0c5a3afc735167d1d4e51f8b5a8137168c04d474d889645b23a4c6e722a11d161c28ca68327078c0c9467d84d619f2261c4c319251cb625e874484a71bec12940bf870e02fa2e4c0990b911c0e2d09072818f3f0406346a78b422a0a1c7c2f5071d09d601f82748d4b1bec87e46a18b0628b2071c67101c502de0e080b682ab06dc0aa469583ea3f32346c03317191a2618490d88d0f19c415b467f89b2334a186c30d131d19f616f8b9c8cd31ba461140e38706038a332c5eb188d198e1838fdc8c9f193c6f843cf878a0f3c295466195962b5c2d88ad289671d44259465f80c23e5a321c2a7010118fe26284970bb2335484988188c470a6c893424b80c200ec0a38b2b04960fd475e461780be0f1c252840c83d707ac3968bd888871a3c2158ca482af055c88284510892))) (q (ReplayFast.packedGroup 6 0x2d406b89ef1f05249e5508927121900ae25f802a95831aec2894a97812a0ada463c7230e42420a428c57710a2101c463499b93360c8a068c23d07f603423a4c5e90e9121fe427900507ea21fa53cc089186a2ee482642a5828204ec48540d1870e304c15280d10dba02fa4cdc6df152d094e2f4825285a70b44169461f8d9e187a41fc6d3133518e61c1883e8c6f18dc31c462381de188a0bbc71702ed22c607f88b0841703fc105440587e6101247ec80914f1032e80280ca823f146c08f48738be221ca433c5a310cd1c0e06b88fc87e717ac1f9435789fe1c0a079c2bf01e509561c38254858b0d5c16242c98dd20b223d6c2fd218100ae07d802a87130b0c3d642d9889a0b6219cc499067100560ef801481830e24060403d83ca00f255fc2d1225522c625e88b08417077c10542a597fa0a9247ec0dd11f921fe43f813e95773b7c77284411de12ade0a18cce956702c403184b6956302dc1dd4411908e018c2084aab8dd202fc8244aa98dc2211c28d8fbe95330e248624221801a3dd4110855a952f0c0424f826d0605291e0c69144904f1c7c38986e12172209a516c5a3148d032e0a180cb1d2609045164a93854e2a4a2e0c5830b811e4e33987929507160c5154a6d87f62c82327cb290c9d0abe2c782ae8f2f0e0c3388797071d298623e89de94bf04bc7dc4a5b8aae11a42ad4a579126322a523c14320dd29167ba847485e30174178485f807200dc012824710bd290e33686e51f0904fe1c488fb065204fc18146fb87122214181832283d713340f5428386420c8c1418e7a848b1bec1224a35814237da519c14b1c5128b611c87a68f6f19dc3db49458dce2512467ccad119e368c22b8dac9443434c6cd84531dc1281e23e8a01851202846fe49ab935626d218bc2fb062d27f6398873913b927b608c918287e70fcc8a549eba17205224f4c05d00c207524e2c5e918be0f147ff49b18076242c4f649818a0a1ff247ac4012295047e08f8b4680e301c420e4609807218223c2c6750f0920be07280d305f1020636786dd0daa1b6c37282d70232057c07281fb0101182601b80251f7a19d42d3400b8016182240ec9a9001918f62c18fb08b4f2f44449890b0c090abe47a898a80e301c43988739055e2da2205c25f163e3fc2114c89308e903160ad8350810317b412f808680e303141148bd10cda307c80883ef00e208e40408885001d02060628229081601c483e85a7088619b460f85d7142a26c41d08eba80e30314114863d0cda307c1f783ff0886404483e8bd107a61b942eb838513620e841068db500e2272c1da808104861224177881d1522073489d463d818a08a43368c1f07fe110c80886fd20fa1c042058bd107a6175c4d883a104f2090c31e881d048a078231ec66d183e175c4bb907d02960ffc80886fd0486207462f913b085a11a44178f3d0c7a34aa298c46b06ca317a205c5310bd61b3c1c98d4f17a20f4c336898108162092178c0b514de0bc2205c35d001e046420549818a621b3c36a86db0726353c33686e504f21aac6998ffb09ae28a247ac70b0d551ff637f8f4c8f2f3cac15a45e78dba179a299c6dd0a651e4e20088f51d49179e367840a8b1720942f584b085c70b8c7a384ae8a672604303440b869a0d2c40e90e684a717ac3cb422984a61cc41148aee84a70314380874b202201942f486fd0c1e19b45e882530a66102c6b78fff04b60d944d0803b0b8e3fdc3c98ebb0bb604443848437068217143fe8486881714cc3a5901100ca1bf433686e517a2102c5108ed30b16157c1e28c5f06ca1c1c54d82c906760cb40bd89808a671d2c80880650bd21bf43728bd108020fcc2c5855f1ffe096c1b2803b0e0e42e400782790485094e3a5901100ca17a437e866d0dca2f444e285e704a635bc27e890d1d760e8444386b284a71bf42058a210b2a1a9412984330a6615522f3c74b202210042ca856f0bce0f6c38345e797a21d2c808806507e622b437285e90dfa19b454d857b02a615b41a68ce3227516662f3859893cf301c70a847893c33e242bd457187da15c24e8c039004a091a4e6c73916d11f2e27e855a8c9f1f2c5a04645841a0ed231bc64f0c6e193c32249c785fa0d7487891110691271634784350c5126e64c3834c93632f4444390b501d51fee39c87fa8bab0e0c2ea49af8dfa0d241a5825d02b230b2062c731018926b637386e10e2a149a4d4ccb1018d031639c80c4934f261401d49a18dce1e9c486400b801611d24cecc3b08e9266e36f833f0ab5264e1c182b6931f1c64359468d804a1a324c5c4771c163ce24c3c2fd0666057c08c8322893f051424f49478562251c15a461f8db6187c2ad481b8a8a0d32299c6250a66057440d49859796149a2b6c6db0a9a3382277c56d09dd15fe2b6857f1669260e1448ec492f30d7454a449f827a00ea169c6fd05a60b5424f497583760d424b9c25b19c125be08c834c8d131a248754969874203aa491c5031245258e4ae8fba92bf13d482a8fa692bb1cc44af49538cc216bc2db8acc92a30e2c4a7c0b30b4a07424a5c73515b1251e02e82488cf3203c1a8431186221f0c3d086791f911b0609786c08c8b1914570494589fa248a4a1c7a70a4d2506144899e8a030e1c29588510a0213fc11d82350075130e2cb84c291cb23944a08499092e38024a0cedb093a) (q (ReplayFast.packedGroup 6 0xd7412686d906420c8c293823d0b760acc56d843d0d4615f41d085cd0e12163406383ab091d163689081ab0bb2256c1ad89088afb1c54389800d1d762bda2b5c9fd0edd09361ae800717ce09346f4456789ce3bd2126c24d06ba2f9c003424d86ba001c1c086e9049a0bd4878800f04ae0bf437f85670b2a2b2c141825313d5159e37f82fd0dd213f409e8f531152091c06e866d0e9234ca126c38106ba0ecc1dd81f1000e1ba410880cf049a165427e90f1001e095c17e86ff184e3d4c09e851f0bde242c2f980e113a109361c0835d07660eec0f88211019e3d8c00386e921e2003c12b82fd0dfe0934799815b068213f488c865f07a219aa126c6ff069a086c3e882cd122a189c87041db83b2076c20c824d090d149e28a83988a472adc2b787068a1b14342ca840e8a1b13f442b445588aa341a22dcae313e111563bc81751c2d103e22a840f08ce116c2308da689c71cc43b6430f861e248c01d44639b0e390c72043af886a0eba22ecd5304c2355222ac40f08c6117422a8db888c736ac2318f00875f0b7407543639b7239240b18e6281f303e4428433793a6278a093cdb922de3a12003c337024e0e041ed8bb91432022461a80070042083c085850d076d0cde09383af06c6138c2c68337109d138e88f83ae810317a404043af875e37a20c0cdbf1de60604743444f86ba44444dc440f881e113c22b84591b7d113e6db845f1e29113657a8ac309c62b721d7c127089a164c1b183af10fe34c21d7c3af024e11342c9858d089e0d8c1c0900502862a642be832320e21b642e1444da23e1132227c5a30b4a1022226c3af024e0e04227801d0a46050c433844d0a4d148e093801d075e157c204870710c9113e1d781270b46169400e8408875f0ebc093859306c6213c2c643af824e447c00e835d04f243c41d7911113a226e421d43af824e0d7488f884f0abe0eba093c35d024d113636b84ff00ca21ac206412787022ba40934449889226d219bc3811f2a1c3c369852106450c0e2268d828603285c4df83b2856729bc4c44127a1e20acc1c0830120a6164c2b3870710d6049c181907117ca148c007430385660e0418090530b26159c383812710860c0c0a2874b0322091c4e8821f1ffe1b44292871f11de1aaa159c2b3060215ac2b38707066e049c1c0830300ca42ac37a82390f260fd4164844f06f621da37ac6370de90c0e1c088430606051418e823901023e0436887a72232036c5d2456b85661c3a19bc3011186049c1c0833700ca2aac11c83f508020b2406e837b086e113c43b45678ad6159a19bc8c3024e0c041c086e91086051409e831d156208e42f486051f021c4c36884ff0f4e0cdc7aa80db0d2e18a2558c3010702210c0a28aab832226e2461cbef0b25049e878812711860bd43388c8302f607c4467d0c70421230e093823d0566447c181863721561bd622785670d26140678d84e7919e2b1a181d11f0c6e2b642b386610b8e3c62164c30315c9049e13c812709ce14041808713047608f433b8c75046a1e6c3d382c88a0308f418088c30e1a14540078399046a08f418e85010dfa2aaa280c52307e2158424f44e7824e0c041c084e70e261c7c0fb83bb03e208ec11a86e90422033c2f785010f4e0c7429286e10dea164a273c127047608d418083811186210c57380950f4e139c5584ae787020ad2461c3810b26230c1d98ae195be3d8c0f888890569049e11d8235047a0bd417682f317de164c28a8399024d2b66577856ba01615aa421c8430a51049e18086e9001e0bf4346813d093e3d5406c8c2d0422049a0b9cd851b0605cc6b24187830e3ac40b88e52830f061c0b78e5481df1d0434180ef1c0d184630886130c2a3b9a308ceab0c223ada4dacee319863672211c423083d1136755844d1d5d187630e89ba91870e041b183ba86030c04878485f9d0e2bc46df440f9e063bfc2328da886df0e9c1b7431b80c6103a180c3db15c20e044618ae70b1a447c180831b07621ac452e885f11df3ff42278962875f23bc4b1430191862b9c2c6911f15c20e041d7866d05060c041238963004a26d422743af95b2230c573858d223e157c3838ae107021ba435986ab07562bf412083af068d2bf61418301048e258c0128ffd089d2b9e13c8ae0936b3d8c21b48c3801e0c7c56c858d024d22fe0b48e52915301847a986e10cbe17ac123489b936a1cc44d94877918622f4454889b10ee2e9c45f494b92962b9a57bc4b7144d2bce01b802502912bbe6df8aef1e052bc60b48e6695df116478a4adf81aa03941084ad987020bf4565441f883e27d24dcc38105fa1bf41a483a105fa1bf44dc4953a246084219bc9151eaa0cda3e3c38115d119864a986610f8e2b7a467ccbb15b11d36467874c95d7031c1d94ac98d4616fc22085c493372b244cd846508ae36524cdcd9f08b23b7a2bec52107e2266a2b5c57d0ad62cca224caeb1b3611246cb4aeb88a23302574cbb907b60ca256dc0e915d12b3e5678ada95d3035c7b18bea944328846cf8ef1089a3b922f7c6dd0bde17c4572c49f06452b8e4dd847d139d2b861ae8de90b1a1c3a56ccaeb15ed2b4e26f8b10959f1cd457b4acb86420c8c0308f329577288455d4ac99de2366c22f8edc958f2ba457949bd921622b4613461d8e6226f22bbcccb1bda10042d086730aee12dc02e861d2286) (ReplayFast.packedGroup 6 0xd341a490f10702291c007800704ae2b2c2c184fd11660b2413c86fb21f200e445c4283868e403c1da416f86a6244439990f10702291c007892d0ac60a0c54a81390c8a163c0f0815f0b8e03846de816f1cc90a0e1c0828319060bd40bd867115c10a0e8788381001e001c17e85f513a20a0c15983611cd63d4479f80a11dde3fbc2e380e1092211f47064911925a37a2326c64d122125264fc863b171124de512813512391cce3998936928b44dc1d94937925a397a399c92d0ac60d543b743218e660c82496c6f91ec1248e1d0815d068d210e42188e28e671cec39989dc9243397c0998d2c92130c2476b418582ba07cc0c28a36920f30fc24848f98e420eea477c5830ae205041fe8e9291c742dc80648cf8daa32c47ba8d4d1bdd19161c283a10c89231636d86df0d1110f621e8b6f15a62bd2126c24d171112de25b8b8891870bf44838a0c91732b144d4488d86b6264242ccf71023243aa286c35b111904ae282812a86ff025415a432190b227da164c58309fa0bf41908061059214341bf84251ed23ce423945638e62158a2bcc39b1a3515c62b888e28ad315e42b448a990f2197a44ccd4d015921fe3378f8690f300e46c948778bea219e09b829290b31cd44ec46518ca227f242bc5b1129121467e48136823f047c15b482b8b6e3a22289c3e30a25208e14990f11331202601b89808f9b07ec4c342258be208920bbc72302ed028e27f80a28f2f208c7cf477f9eea3eb4006463d861226ba167c4fd0c79040604b810083d70b3c0f5477981fe1dfa3b8c2f50f2d1db618387708c87413c32146c1957e0d422bac58f03c23bca2b6c58f19dd0c4e2ba8312861b1bb438242938e0237a413c86c10ada01c4398830d0e721db441d87af143e0a4a3b6c701061a2f4c77746c1a1e234a2103c737040d15b6043880887d7056c16b4371860a25d41b842a581ea1f3208fc05b056102e636a860a810f43c436083eb010e17a48098259193e3ddc548871f0e260fbc1fd86fd0bd20e143729097121a22b408f8827017240a2043c6c10eda021a0e6c6db054a3a4a043c7d107d60e1436090f1010e0e6c2b683a70756237420e866d0bae2c8450985e7136e224c08c81cc810f15b41f590f1083a19b401685d71642284c0438a9108161b7436789b707620d448b181cc87d71b0438083eb0d6f29b46f443eb8e0237a41f5856d074e43c403886b705ea266442b47758db61b543ba456d8e0229746f443eb8d821db4360870107d615742b6901110a207822b6c41d07d61c040f086ff0d8219b40168b211426102c36e83ff06a2056c39891670ad90fae3bc87011bd243c4038866d005a021c36e83eb06de20aa043c66d005a284c205808690af052c40689131c79214680e901904b224dc79c47fd89fa0fd43fe884e8d831b042c0895c909f101c1fa89bc8d831c04303877921e201c454883eb8e620fac36086eb13991b0638087310e72397c69586c11549210e0f78346844b0c1c11247db89fa286c4c287da90570de41cd8f35076e07b446747db9fd61ff40a34607803a37a22f3c5e70c0d1f4638087c784f237a23c9c3fb20251ade2eb897716410c4e09a86b706261c123c7c10b05711e2637f86e10ab219e6199800c86fb19e41be4779a02210723b6ca6d08391d4e423861e8e1f088c48580db04bd00ce01880330be51bee37488748c9b19344b846f58b1e262a335cb0b169611f45bc461f9ea6248230cc9c11646193459245ef80ba2a4a2e1c96116be2d2c3c48b228b1b268c55c864d154d0e1e4158aa2817f02fc1c38321046a0b222bfd069228915f611c856d9216295a291c145128912de3ed8af8859b21e442385f2816b00ec16681190aad01ae25b805b016a12b406b8d768087010c0354507908e141a231cf6b1f960a621b0c66f07ee43ea17fc46306c2058c17f450d87da127a05cc29d0172034c7d444e5955e2af21f0c5e30c321e3c2fd42b1a2920ac21eec4e516460f741f08b0a89cb0f7c1f08afa889b229414488b8887b139422642e991f22d3214ac7a713d50a1e79f87310529093639a8b668303122c23841578c3e0c3a070ca3f050e1d4c2d58b3e818f1cc42bf400786ba1f1c00380c706ba2a540708c6d04990386063815701c2414c00e40e186ba031c007815701c243c412b8baf0301038642c80e08303031c0078139000e1bfc17e825721e20d74374818117560644454826f8a7a0d320c0c0070dfe055c12b82fd018e0d7454a86e91132003c09c90f10ade16540c888a9069a15b431b81811d8236fc7798f03038609bc43282e882af43c400386ff018e0d7454a82fd04ae1ba421e823d1132055c636850d1189055e12b82fd000e1bfc063835d152a1ba4878843d047a226409f9065122a31b40ab443d818e003c09c800721e210f45e8858a8a0315341a6443d84ae43c45d7825705fa001c37f80c706ba2a543748899001e04e487888a903221b6c1a685470a9a3e6467081578d2615bc2ca800502ae1402126c5950a4504fe09f823504761bea063c35d049a1b347ca835d049a001c063843d05ea320c0bd8fc1020a0e84108443d87021b64190832305662bac38883810db20c842da8323056610f4890857d0756123c0d5839900e225b448e8289125915f61c086d906421b345178349138e00340ad821b137e243c3a540c78702))))) (q (q (q (ReplayFast.packedGroup 6 0x1b540c680df0e2219d41f98f7711ea1814113823d07b20fe42028a6f00f230d452e85b90d460e643548acf089611842e287071a3e1f8458d8a9d12aa0c5c53144058e2e10148b582b4880b1b543668399071611ec7ba89ef0eca1a8c269844b0d5618a42738728871700344d4833100de16ea0edc1db091d063620285a5071619d40c68a4e880b0264056418d87e60e2c202818d14e2046c4a7418d8b4a1b9433a820d031a303417a82ed11c20ec446c88990d9a1b541cc87291abe3e5426786290ad115fe2fe87a915810f066a78ff485b70f0424d82db20ba02922bcc521168d15ce01188c88ad301c429c45618d3e13aa28dc9371405145e09b8ca109ef13dc32b450d93d2090a27bc4f70c9242b450144f793c6192451e445b8526116a265c6e51361132627b85b711b512ee09782091f7112c62588ad089470b8425144b18e6a2b32251c22b22b5127e00f864a846f08fc11b803a88e31b3c36e86c11a8d11362b485728887125c6ba83c113e510463368d3284f7230c5a3426182160ee2079c21501e6098489e41c983aa074408d91148153194437e80a8815f019402f82b6815302a400780af00de17d40e4838b05260bd413d85df0d6a0e620e4c0af00de21da054c0af0bea072428d813b02861b9c05484108393050c057806f0b4617d40e485250dae0a4c2ef8136839302bc2fa81c90823050c037885105250726373813b0a2e050c05785f501531a44347806f052630c409b88a910f217546da80a912d102be43f80af13ae19bc20885a30cde158405789d70dce24341f8835720ce0724435441187323dec35940af8cde168c37385f50dae1b7c05785610f4e096c208904b0e79104633780af0b4615843d386d7015a0894632813685d30ba43278b3687a305b40b88d7286b70fe400e40cb87f6032a19bc6731a790c96192909319a90c9625d849710310c0622084a285d3193c17442c98d6a1e3c04442b39f96067c7b542af8f4e14a214acfeb028e22b44b74271810e100475c42559996021a103c207026105be36888c4827f3aac2648eb28187113447b40ab803e00c48b2406f80de31b42868bb480df1ccc03780ab01860d4c38b88d70eea08e400387131a9e10b480e8c1f1fee224c2f7800c818702ac037873306a6030c2f484b104a1030e055806f0dfe1ccc8788257000e10b406186fb2222336a061c733015601bc17e800f093e0d4c5f790f10dd2419411a813f04aa0e6c0b7833706b6170c55340ab86a61ccc03780ab018609c2064c86f1e71030e38b88d704720bf437f86d5019214bc00383010afe10fc2818843069213742da8c8b104a030c1de84250b8a132c20d902f0ffd09c61a98733015601bc878816b84ae08e42d784b081930bf43748325064608e412087170b5e0322055c06f0e660d4c055871711ae1b5c37f82fd0daa38840b7800717f20c042bf84dd0272070c038827113c504e631a839881571ccc037835302d6233437f82fd0dd243c412b8007070222e409c834d0af20acc13c80ab0df505ae03786ff0e660bf4374816f06a643c412b80070702003c5fc830110860d342bc81390f5a02ac3348f5310ea197c1e58efb07a21a4c49d866b0e620d6c4f240ab8a9a14f434a80ab082211c2055c0ab1e7211da09cc6ff0dd213f47a982c880df1ccc007800704ae43c415782fd06a6072c12e806f117215f42eb844312d218f2037c2af06a61ccc17e800f0396096c8788365000e05ac09c8885084e08a4037416b855e0d4c39982fd001e072c12d90f106ca001c1c086fd00de3fb40408d4f052a3d5c36b87130f6a40ec5758ff71596357c243816b091d01be1a982af17de05bc037835b066d01be0b78353055e2fbc037428585fa003c0e5825b17de0e0414242af9222248c49c873312121dd4120892d0cda175c2be8037055d248e3998775121223344968241127204f44914939800e1cca491c57d1bd124268788732919b1ccc17e8353141519ae5bb866b13bd1dd60b78c6d11f91d0e36787748a070ffc1f7888d11250f5e28183d70e86156a450cc831bd11fb61fd81cd0c090d663f68e690fda2ea470c435586aa0d6244ec9450769215e456803b0192037c09545af8dca1b6c36a85eb07d5104e2d78856880b104c01d823f08090fae37f88ad07d600ea446c15b10861dec12f48598cea08fc203860c8cb7196c731435986b22d221aac7350e720d52421c6ff121104ae184812a84971b9453684fd0d42160c7da84891ea6092a1aac9f906aa29fa1acc35911191a3637e874b2022271403291008bdf340c6a2452390860ed20b7c7330bea05bc018801f0ac624b487888cd048d12960428262852b1ba417e86e104ae0a54007449f827a148a142c8d705fa072c1b286e9093e171c07087090d19072e37e885882df1ccc17e86e90bea0d4c8788257000e0e040078911117205bc37f8923056615e41a68349148e09e409c8247043e3ea449c81c1039622741dd80d7085217bc4508285208a1294658493993a225c449c8491135225724b8c5a519ee0eac0e848b984f244420e1c6ff001e0bf43748349056622e464186710382070c81183a49173001c17e86ff06920d348788381148e003c12b824713a2087c45c89390922257465889a903820eea4aec2fd0dd219a42a3854d08e522e62d2866f07322852159c2fd0dfe) (ReplayFast.packedGroup 6 0x37ec24e82e0809f14fc2a7818680133abc00484bd1d56347c2a7804f020a042c08483b8809f3abc00484bd1d56153c68f8eb1009e04160c38d828013002475885411ca631240008d83080a058c716811d00c61484107814880130024000855d009e360c19e8186809f157400086d30dbe033c02c804f0ab20f14456404f867a0002004c00101ae03540678ea7002a37ec0048e77021222446c18ea30582013c758810503c639b40be8e2d060a24aa082cd83007e3a8c04682c301da19f4341404f9d4e033c06b80d5001239dc4488ea3058200546fd81091b0600fc033808d0a5e000416180ed0a7e15047558e5303ce307434181630fd629cc71690bd043a04744878eac8013080c00482611b05005608181051b0639dc004c4830aa5000613d8eb10012360c0008dfb020a060c73b40018012360c13d8eb100023abc06980151d52061c0be85651c5a3aac2a78870802b0a6406780d7000203540278e77112200246c1827b1d623abc0698ca91956061c0be8e2d10e204642a8854f0a96211c32f80151d550a660008eaf092a15a2027c0091b0609ec2a9400981a6040c0848dfb1cee00240d381af03560a647164009820637ec75780091d52127413d8eb1021239dc2ee810b1d460b0c07681bf0ec61ddc02184f080130024755810b1d4600041618eaf01ae32a465583c508d6438c21b85491d6a188435485a88013040c6fd827b1d620004757804f1d52002424a8499220e3ab2004ceaf097a042473b81031bf609ec75882c301a622c440288032062418c62a8e2d054a002420d852f0a6a123a152c1031bf604242208e76809f042473b81031bf60b0c75780ed093a012c4588805100640c43ee906321860f9402780a51ca6142471681a719fd09ee75780ed04f63aac2738dfb054a042c0848ea31cee1584754849d00963ad435483011006418c22045a98d622b3a2b0cc49054b139c6fd8eaf04f63aac25e800101ae03540678d830ac239dc4488ea30b8a0a92170c0cf01ae03544488ea31d5e03b42d482e1060220148188f430a5e1cb200acea31d16005453b8cc68b8b125400084e71bf63abc2b4c4991d5a12748838ea88ac3080c202444181da034c62a84410149139e0008103020a1012241c541117d101673b84051b0509ee000853f04f50f0e260856084f74024000ceaf01ae034c06a8eb3097e00042ec8e77021222240868d831bf63a8c13d82a585863abc0768eb508c21aa457f427b8002004c75580d301aa035c7578eb30bb239dc44484e71bf5004e06980d501ae3abc75985d91cee22246fd80131d5a15a406980d501ae3abc2ec8e77111237ec0868ea3072a034c06a80d71d5e176473b88891bf604246c1810d1d460b0c2d483690eb9004e75785d91cee043475180d301aa035c4448dfb0212360c25f82c3078612641ca880b0eba1d6481887b1217a16ac24140019d66000475580131bf609ec73b8109021a16dc1528eac8b6f04246c1810d1d463abc25f82c301da16dc274880320c6170e1ca85a88b6f3abc06b8569892a12742b44369996e118213dc08d00da3abc25f82c301da077c1b48779207209ec6c1810b00863a8a1b4c5b71b06042c1b445b79d5e12fc16180ed01ae09ec40284e9092a126424e8ead0ad316b4754427b80ee080c1618eaf01a6033c6548cab2062060c26381751d6238b408c88710a5e1bfc29e872d10aa3aa41de80630a42197c13d4457892a16b2009c0011d56004c75940438d523ad200acd8314e6010c7454013820e3a8c75784bf0586115c0828e77020601b475784bf058603b44028801206215a400a87cf0026131c736841b0a5e06ea2b4c10706d30af475140019d6600041b48f751d59154e0c18eb086d33abc25f80d306d2200c83182bd1d46041c086810b1bf639dc6c1849918aa38b40c184c71d62151443842bd857a3a82230c67d04e90da61618eaf01da13a424c8dfb020e115c75140019d5e3acc25f82c3000237ec0818107020a3a8c22b8d8300ce39dc75784bf01da20043e78183098e39b42e88eb080033abc75984bf058603b404680011ca601a40f4846080033abc75984bf058603b406b80d5019e000473b81090cba360c751803f06d201f43ab84ed8eee115e8c58eb486d30da46c142a59b0600fc7518eaf05860a92000c08d1d5e3acc25f82c308ae14bc276801500ce00046c1810b1d46154c75682a5872a0a922a9c0671b061d44889846d1d6a1c3403888e689db0b0c75780ed01ae2004274849d09323aa4756897b0ea23ac423581831b05115e75981df011a3abc25f82c301da115c230c7c91002139c27444578586033c6548cab00ce360c08588c108da11ac03f888b11a209a483584250aa615347a983ea85873abc1618eb108c23ad2220c4cf1c590b0e21f8eaf01ae033c6548cab08823ad423284571b063aa40858103021201641e2897b1a3e3a8c6fd8e770872151429d8eb30d5217640ef8e5300d213b41618eb70c362432276ceaf097e023407684ed09cf125424c848b1d59110621f8eaf06063aac22081cf1d51133e0d381ab05330a64736448f90e2394a202c4c702ea15044f68e2c872b0a6c75043698cfa3a8a1a7cc11181e1c92150c231054217ea18bc395143d0a865ef8a1e831b0bec1188bd305120a84601883105be0d4c83b83690765037e456834e80f3)) (q (ReplayFast.packedGroup 6 0x24a4831804b226e075c163909c8097002473b829712521d647538011041a0b1c75380f5011a012a024c0091cee0eac75380111b06019c24e80f5011a000402481a7037e1d643b1877709d61a7417c882f0576012e3e481e703c6394c7368121031501260048e770022127407a800100921ddc0048e7707563a9c6c18067011a44dc0eb82c718390126275869d12a500667538097013229047368ea1095e0d9c45540178026360c7518dfb06d212743ae85c2802737ec24e804b002a007c010805700aa3a2c7168eb50bee004c00b8ea304d2331c119875d0032428a00bc49d0096005c0248eab0fba11b41f4850b1d6101260048e770eba06fc0d381ad037a39b200bc49d0096002473b8415077e084c1f386110fb2234c7f18eb30e5a14dc29787e51ca5004626084bf1d6e234c7594009800200246c180111ca605844208e2c802b000479c40119d6a00440048d83002e005475740178012360c0008eb102f21f5c716401581fe06ec29781f50ba231242428eab1d523acc09f84450e5a17648188805231620542748ea30d3e125c75b85c91d5900460048d830002004471681791d6222ec6248ea91cda38b40d481d9011e42947598013087e11b47578eb51d5604fc07f85d917a201b400a8dfb00a6005c0af81fb1d4e33b475186851d160a042fb82e8802f06a4297872d0fce1dac105401380020222008c0091b0600043eb4009840601dc0ba8183098e38b47588119080a3acc00980090a8a057c0dd81cb01ce39b443491131d523ab42cb863f1d5d002600980770406060c758840502ea38b4263811901ee3aac03a8e6d0092002400885090a423aa460283bf002e051c02d8dfb0356128424e8eae802f0e042cd4011829605dc565400983f63acc0ef80f7034e00240a180170b1e1be41a44009823201dc2bc8ea9180a3aac0d381fb1d4e39b409f8eb303be03dc03380110011005e03b8ea71cda04fc033852f002d012603a80770406060c7588405027e3aac0098eb303be05d471684c7023203dc0338001195232ac0af86ff0a5e14f42a380491bf6025402d890b014e024481e85790b063aa46028045115e1fac3ab807d11521292048c0951d5632a465588fb1ea621d415389171d423a8c7548c05019e0242053c1751c5a080c03b84c703063ac4202801300ea01246fd805b012a04640af86ff052a05242c18006809332ac654811902be151c29e86ff1cda04fc7558eb301ee00fc0d58049014e39b447d8bd10199012608c815f0a5e0122066cca919563d4c32f891707aa3aa416d8eac814f046403b80a7019a095c0a440cd9d6614842c18c05125d029e75581190af203340a3814b1d52018428485830dee0efc2508933092a208a03ac0770406060c7588405027e004c0ba8e2d098e03dc0fa80751bf6029c0d3880e814f06ec29e852f03ea3aac08c8077007e029c75680ed0af2033475490bd09362592076c52f0dfe025c7558ca9195603b47a980610b16245c43a8ea9180a0a5c3fb88ae814f06ec29e86ff03ea025c08c8ca9195630fc32f80a701db23ec3ad819c814f06ec2978119009315e40668ea9115e1f8c83181bf1d5d004e03b820303063ac42028eb302ea38b4263811901ee1b7c36980131bf600fc19e830505fa3a9c2bc8ea9019a0124755813f014e1a5473640a79d66077c07b81ab014d033e81888ae814f06247538eb300ce029c008cea1058e0042024c119195232ac2a2815f0376036473681ab05b63ab41e6865f0091033608c85791d52116475740a79cda3a9c0048ea900c614840a6831d00933a2c0248ea080133a9c0338009115d004e03b820303063ac42028eb303be05d471684c701ee019c0538012802f3aac75087f32336005c81883030835029e0fa8e6d011e07ec753805b012a3acc0ef8119060a0bf4456815d028e05341de81a70a423a84163836700222a3c2cb8ead079a3aac09f8c050a3100461b3808f019a0d9c047819700221e042de401380b6025436e86d3080a131c08c8ca9195621b419e82fd01be14bc2a28ea7029a0ef4755813f0a42301420d8009a062466c7504001819e000436980131cee029c6fd81031b0600240d381751c5a0bf402d82948013029c6fd81071d46002475980131cee3abc2ec84bf058603b4276879481db002475980131cee082c75740a780123acc0098e771d5e176425f82c301da0a6427488070ed6082c0538e2d002639dc06984ce814f3abc0048eb3002639dc2ec84bf058603b402381af002a3aa405390610149029e75780d7092a12642d68eac8027035c06980d5111204346fd8ea3072a004c3ae80d301aa035c4448dfb0212360c01f8eaf01da24a440580a71d52115c756401382aa38b406980d501ae22246fd81091b0600247598001058640c40b1817d1ca63ac409187e504c214bc7558013217a04120aac109021a002475981551cda07945c380d301aa035c4448dfb011a04246c1803f021a3a8c75780091d6612fc16182bd01dd098609185450fc904162db8eac802b127483081be8013402400a81091cee0024755853f0a9e3ac40b68e528013002475481031bf6012c757849d0a5e1cb43f19063054900560048ea91d5e360c0278eab020a15047588565002a37ea082c52f00123aa47578d83009e3aac39687e320c601141df82d901ae034c06a84c71112) (q (ReplayFast.packedGroup 6 0x17a400a821b002e01bc2dd857b085a08a2009c0150436005c0d289bf142e2e9403780db01ca16ec0b5801300560cfc0ad84cb00ba018411f86a1008201c44cb898d00862702015c015174a036c10d8503142e26fc37287430055004e00a8ba501b6086c2818a17137e004c015c1f70c09004e00a801700de16ec5d280db02d6039410d8a17137e06942ff8d470b5e056c02e8061047e1a84015804100e20934320801314f62934021c133000638bc14d8e30808301bc7048ed91da23b1c71e8bfb1226069c0c9818b1ce100ae58f86ac802b005c0148b21005a404433683ff0056005413185e702b61c3a00ac02b005200b42f69011002e00543ef8b1f0d61005600a802b034a0e4c04380292022093401686d50db6005c3728abf0082036c06e88f70d361a0413e4041805200b459083ff121600a4808802d0db61b543728abf0dba1b3c0ad803d874e0d4200ac02916420ffc0168393010e0694480890b16262e3c808824d0bda1b3c36d815b007a03a4214825f0ab6441c26c8014807b00a48088410805706941c980870edd005e014801716420ffc2eb8f38805306946f44019840e38f200bc0571e7206942eb8de8802b29845ad4013964a19044e0401181aa0b545334009870605fa000ceaf00221ad40098eab001239dc0008015042207bc72981f31d6614dc0f68e6d011e07c475381d71ec62b7c25e806d002232ac6c1830301f6058c71680b71206247c24a817b1d460e241608eb720721a648188028802b004c75584bd00da00440048e77195232ac0d381c10372071c0e28e2d1cda045400a8d83060603ec0b1817d0082394c75881ef0056005c75483bf00323acc01e8ea70086106c297816f0a4614ac2c74043811e1f8c8188fc72072150c0ca82bb1d6e165c44484d31d5900f602083ab007a14bc5c382d8807b11d4330402b83ca3acc00cc5410b8d005e6c180fb011e32a46558017074a23847538ea305822e1c3a0401780be000442284ab1d160aac7518a731f8a3a8200ac6b50021004e00886b50022002473b80151c5a07040008f3d0022002473b80151c5a02dc48186771b06004c0008ca91956061c00b84a71ec9005e481805b038202dc4bf81a10a3e1fd453788b4802b360c0098ea908b203ec0048e7702c605f47298eb10a8a1f940dd80371cda3ad400a88d522261c2c7598ead1d6e165c24b8cd521260f0a00ac0091cee360c0b18e5303de05f4758854500263aa413087e5002a3ad40388ca9195605bc0088095000210ac31e8621111e3adc3588b870d3e05444fa4015837639b422c8751113e12c475684d51d66165c56b85b10649004e00880091cee32a465583c5002638b40b1817d1ca63ac42a284691a3e06ec3a886551d6639b475685971d6a01c42328f9515a9004e05b8903095212ac7b24011801239dc6548cab00263aa400a8e530022036407381f10032360c0c381631c5a018c2908017078a11a44bd831b1ebe10e429d85e9052242e42bc40179bf6002473b801103da39b40f98eb31d56006418180151ca614dc00b8ead00263aa46c1818702c638b429080e7041a2bcc4f7401980263aa4000808a802f12642614011802a394c01580131d5237ec0048e77002e3ac40c381671b0638b47ae8eb5087e11ac00883ab1d4d0046755853517a2004403480f5011a079c00c8eb311a63adc30885432062108200cceab01ea02342e980190b923ab424c8f2e80333adc308869f03d5005e01580091cee0054729800100263aa46248d8302c638b41d58ea700d237ec07a8211034e06dc736811700323acc25f8016803303d468f8eab097a005e3f98ea0802b00ac02180151b06006401e83031d56002473b900f1c5a37ec0dd8e6d035a07bc0af802f0022011c0008eb500e2005c756804f0c2218b40a88aec802b002473b81ef02be008400a4019887e00f475580091cee010c8078e2d1bf606ec73681ad005607bc0af802f0022011c0008eb500e2005c756804f0c2218b412683ab11c5005e24c8339002e190400c403d801239dc021900f1c5a37ec0dd8e6d035a07bc0af811100263aa401e846908d601d4758403d91061d44759803d1d59010e01580091cee0eac5e88dfb00263aa401580430096069c7168047108614bc0048e7703de20f41838053078a098406f8eb100b201d60be8d8280a73ad45e880011d56112c7a48ead05ce243c02c82631b061c9c308804f85aa134c249404b801239dc0f791368087004c7548063108600ac6fd80091cee32ac75a8bd100e2010c01c83c907960f1c1e286691d5a3aac0248f73168e12642258bab0ae20fc4561404380c60eac06f403f986222a2015c02b034e37ec00080131d52022c6c1803f1d463ad45c384651f661d3c83186231d4100ae75180430055012608c857880573ad400080131d52022c6c18ea31bf603d40048e77216200ac2328461120a1d543ab87b90eee172c75984bf09d60284175402b887e3a8c0098ea91bf602340048e770002360c858803f0056172c234813f0422075c0f880ef05823a9a015cd83001239dc758818708ee05f40158e2d1d66013c807401981ea35440524017807e3ecc3a7906301ea0a3c05240138002004c21f84590112360a009cdfb093a0f640048e770026005c02483ab003101260048e770022360c03380f5011a0eac7538049052e) (ReplayFast.packedGroup 6 0x6941e781150b9a33120dec671037606dc5e28bd10db20e0c3db830700de027c0de82a90526067628a819c837b2f44183871f041e027c04286d9070608340dd8bc5061200ec18286dd0dfe01bc27e86e707660d0c19d839f01d631cc7d5842f07ae14840e982ad0fbe288444d41bb85fa2f140db830706122f4401d86d907061edc037832d07623cec43c8293037219c43ef841e83730c1c17e8383128d06de33a8bd106120c1c6b7803a83671c7c1248a96835f1b9c392851f081d06b65a9819483330c24182819921763ea20d3cc350f1e02120d2c15d067a0cbc44e415182a224fa0d0c3ed1505067621e8ef0832f0a4c17a9169087a36e47248ef1076205d4742419595aa29545428add097624ca0b9c5f7129504e6017812b03f202d65488fd8805f02d40ad86ff02e643d42358021006a14141c88309005e04e40a583fb049104e603786e9063e0652017d0f1016a056c37f817321ea11ac282839114b6052c37383fb02b61bfc87a8bc3005e278438986b3027106562dd82d6805f14140ad8037004200bc01a877f0af60fac1d3847082e702d42c1814b21e202d42c1814b0dd2161c23786ff0a0a056c52d8309006e0084037831f0ef6210c51785bb00262e9442981ff10ea05cc3588de882e744dc45040b582b600dc010802f006a1bfc0ca831b18ea138487a80b50efe008450c86e702b61bfc87a813d0b421f6c0cb85050612189c1a883a902b61bfc18486e721ea14142d087db0c4e0d4431080211432065c1d386b102e62f0c28a417390be0f440b941978a0a0c2403788430b76189a0cac021143214140ad8309006e1bfc03786e5032a1dec42185bb00ee08b20cac6e50042056c1848037005e00d437f819502960ddc20090f5016a094c3bf8aa8832b0084282815b061200dc01780350dfe065487a80b510121dfc54d419586be44c20c9c9cf1382268c4af89968317026404a88e5157622f20c4c3ff07de22b4372842d0bd204441874187840a0eea0c2cbff18021c920bec52d00b2250a09dc52f0fd216c409d417b8d260b720bbc5a5177205e40bb8fa282f3052c35a9069039105de35a906920ea32fc0e841739ad6060c727416f8ae6018c05a416b845e0f8c18a87c30f8a1e642bf4167875e18ca06ac0d501ae0bdc86541559a2a0bba0a8ca591602297c544413b8b56256208ec13b023a118a0a4c26508ba09dc1358e248287019443a413f8062007c12141238e72037a090c73501bd04560f88184822317c44b9408d8dd60232084c721104d04161fd87fc820731ac3cf40ff848215f207bc18702e503d6137887481df0c4c02040ed9a5231b453540e18cda1fb400e409f89fa23ba04ec47d031e3ee41b58fa703ba1f0c3de87c50f423e4483b878b0b3e16744d281b30d7613e427d828b051a027c04e8667099a1d1a051c39b0145037e0668c6d154503363988aa4809716247f785891bd2160c2c4804b0b420d8407680cd14d61ad407085c70e122192066c5830b12012c076902b16d60334599847b01bd03b61b085a10b1203b40378e5f10ca0d7435a85ba81db1cd4815847b06c2160c2c48b3f00de3c74548881f157a27e435a8f750f8228a450f822f16fd012e2c4804b1ddd036e097895a8097160c2c4804b160e033406d8a6b08fa2ccc06fcb730de2132417d8a911545036e4768b3316e620ac1ae89790d020a1412640cd8b1217842f2909516bd012e2c185890e6a2cfc2c18589019a16ac39a89011cbe3cfc14f881f0fa643c41ae89790096089c1428b7f12922f4a066c5ab0e6a162406d89011e7e39ac23e829f019a2a444108b7f157a1e844cf82fb21aa01bc1c782270621036e2d58735041204bc2c480db1e7e29440508787053d036e2c185890dce19c417a838321be3cfc2e3809b08fa349c39240d9827a05142be8a6c819f282404340cd8cda1fb2053c96d12ae11f449f40a580c244b2051c30506f90246534868114fd023e37687ba811b1bbc3798b3e80ff17ac305407d849a270c20b89b280ef1b94268407589ee3212029c0a3134d013e36d86010a55012e003800f06ba020484a4047922a1552021c3db059101066368d2c805319344b0401994f20724820807f0f55005e3fd84f68027004c1228015002e0694372806f108616ec0008bd102d600a400c80710c12093430a8047132e01047018043007601843508f670005011e00c801300de00040d2824500e2093430a861317a2005c2dd86ff002a1b945c382731b2e368421480430a063ca41e9881b08f101060098843002a2f4400b806f0b7609140b580190c1208dc03881a5131a000412686150c2617d421f80411b2e36346d084290ed20a6c3d18d910efa21ec79440418032004c0378001034a0914038824d0c2617d421f915d00821a743498ec880871bfc10e85011ea50066014801300de000400b843f1b3e006470480411d8d00a600b806f0b76004c122801517a205ac42186ff0dca017448587851f7a090c4568f53069a151c2a68476803300640ae8013002e2e1c0378d9f0b76091400a8bd102d6210c37f802907a61e3441e824b07562cac73e81751c790066009806f002e2e1c2dd8245002a2f440b588430dfe0694843834d068e1e141e983070eda090c1d5871f0e42018428691610031010642d827480272f44009402b83c6466a009c6e50026)))) (q (q (ReplayFast.packedGroup 6 0x14412d81cf0706001400d832700122f1427e86e70b4219dc1368357152e00ec0ad805f00b20cc430b80b3001a04e40ab405f80de0e0c2dd87b680a301340e7860f00122f141c1800500361bfc03784fd0dce1a9402885a10cee09b454b805f0b76210c44a405f870619dc54b86ff04f2149c1d180c5112901662ea82b90a4e0eb2028c293081a017c0718515087a065c75f8e9d1daa03cc707404d870601343db801b00122f14028404d80362f1427e80590a561c54026896280b3006c0048bc5000a0164028c63700a1016637f86e7059a309a028c38309fa1c4c38a83990a5601640d3404d8036002400286ff070613f43738c27059a3a4c295804d0e3e245401f404d800a309c00d80090dfe0e0c27e86e71d2614ac3a6871f034e009401f402f85261a4c126853913be09f422d401b80362f143388de88037006c02d89928037006c0268383034e00bc5e28963070606ba00dc04d0706069c0178009178a13f4297871509b616fc243852500a201a404a83bd056e25f480384191882045c3b9801b042e16d204ac06f0b7613f404a809911020034198840319621abc2934099890e01bc2dd86ff09fa156c72687091eea07a4006873f066232c42dc4095890e01bc2dd86ff0a5e183c04a855b1eea0034198847f09ba32c420c82150b720afc4ff40958daa1bfc29f8881001a0cc46818632805f0e0c54b80050dfe13f4290855912320f1426a90e3005e42646da402f89fa1b9c61389270bf200ba026c3830012001437f806f09fa1b9c026852100c6069c03c8847081a1d84003805280f301dc1e38ac4809b00245e2838309fa013403c87150a4a151404a8ab3023d025636a806f034e16ec1cc833519c218da03cc04d07061edc08f404d870601bc0a081a7009a246c03bc6790b7501361c181a709fa312c2a28009000a1bfc37389930166241c56484db0b7e05cc1cc4009809a002433a8383152e01dc0ad884f0c1901de1c18005009a309c03c825300ee14740bf407798c20026002804d184e180411f823d00f200242f584fd00ee2f14037838307b6026404a80a7046e19941ba8bdb0e9a06b2053c6ff1522040c09540998c0219d437385a3039a0eb41bf4095801201e4002804d184e0e0c41a82530a3e05fa03cc009000a013461384fd00ee1bfc1c186e70d420fec2c185cf00f220d47d582cf123207cc23883b680f30fec2e786a1116619d41c1811e8013004c1c18005009a309c2f684fd00ee17ac373806f0dfe0b5c0ad80090b4201e442c83ea80f319d400f849f152e1994300818a80130024026c06f0daa1c5469d9161196a013438a91610daa34ec002852f01320034198833300f228642ed8095090e207426e8cb1012611fc05b85b90832076c83682bf022e3f3c39f84b921c9026603c86751ac21242026c71522c21b5469d8079000a1bfc03784fd0a5e183c50c85bb009a026424883cd1fee40cc513874b2176156c07480d709a60cd419988cf02cd013603785bb001a176c1998331009a121c26e85b9057e025423f841913fe08642da409580de16ec006833109ba176c02685b9057e0ccc24380930902044c1d481db20da3f3c39f84c50cfe1c22029c02f028d00fe2f9861f00460ac2002c03f000a1b74498403f80a6001418482fd012a00fc2c18a830b9e06940a3409580a6001418482fd09fa16140d28c4d145500fe029800506120bf436c86ff00de13f437380a71d2600fc149809500a6029c27e80051d260bf418486e70db21bfc01f83830b4629e408a81b3065e0e3c28a843d024d025602980a705fa04541c188dd060e0c2427e80051d26050401d86e70db21bfc01f806f086618dc149838f087a14e43498f1680a70014184830705fa025402940a7860e0bf427e80a7049206947e9882d014e0bf418283db0fde001408a806f032a266c197832b1396145421e865a814f0c14184800505fa068c08a838309fa208c057852b028e3fac08f805b092219c428a843d1d0a3c3c7398e0f0356029a057c06f07061c7c08f82b7015e041c3b88515032d02be38f81b8812b168433b84b50162332401d8147079a24ea029c005022a0c2417e84fd016233240a3819912a1001608a8309060e1b640578053012a00ec42783f1078a0fb461a8bc505fa01bc43c838f0526001421e8515065e049a0d9c5df000b01bc510806f03760012029c6ff036e13f405783070612014c01d83c50ab20cbc19f82fd07da06f403781b310f228645398449135506ce37f81b709fa02bc183830900a600ec1e28559065e0cfc17e83ed037a01bc43c91690892098c4d54053837a0bf41838309036e014c057811507061e6c46e8147036641ba0dec3090db22f444274053870613f42d0867700a637b461882b6836f1b9c36c83830a3a02bc2c18585022a14840ea8309060a068c0db8725060e0bf45e741b7856e1a1c33b8823036d02be08a8309060a0e0c058806300ca0ff402f80af034a1a1c38f858503aa208c0d181b7887a0d643d94115836e045436e8d3b0ce20bd40dc41b7822a06dc058c38309fa19dc058826d00c20ada0ddcd1322be111c41f41b7822a06942c28de8834b0e0c27e89850e3e168c0578a2b0ece047a002c0050d26159a08ac6d907061edc18382fd036e045448d8249056104565e881bb060e0c2401d82fd07061c7c0de81471ec6) (q (ReplayFast.packedGroup 6 0x33745f78b0c808b17a467a86e50e1a11e41ff8045121a224c02cc1252172020a022ccdd11ed00ae015901d011d00ae02285e900b201bc6708ee50016003603783651b3e180c778800d1dda134c1e0400d81f612f4009806d087e183c037911d206200343b6833b012e3b1c76c802b1ce100361fd806f19ea17a437286fd1536141c0378cf5024a42e40064045802601bc6a7842b084e3bc4063843f0bea01bc779846908da3b7c6cf848d008a03ec77687370885023e2f480591a9e10fc2fa86fd00de3bd43158ca506ca10ac2138d9f1de213040638ef308d23b7c246804519ba1fc4776408b8dfe0bf4374819101e901e687b832680ef037c39c838680d30f8c117806f02d61af435f85fd1ada144a032ca65165a2a7c5df8b1c80bf40fc0a5401f80e204c2001c383148e01dc02f843f0d6a31b413c8383052e01a4179806501163ce4011801f00aa0ca403c871f0cee0754149808f0262000a047c04b02f9000e71e8e1d1c5238cc0018e370c6a099c2fb892901e21274307800104261d8c71a8777205a0f0c71f40798d6a264a034c38300d101de35a838322d20f6c034c8f90571019617986850116318202fc2790641016619b808680a315ec4278594809b0e740cd8372808f0344065804706f637b4452887d11be232c06188b6808f011c1fd804d0472090402582ae809b231c07c404781b237a2021c63b151500fe52c89250142280a01cca6914b224945328a53140e280a013c0270e62009c39c88f08067052c3739124806308ac151402798da23fc39a88ea8037009c3808e6b00de00c4398801b0e021ce46f480a916d100c600d89791a5208c41c6873905f62a4406f401b8e622a4400d84ef006201c403787010e72397c0668b350462023a018c06f00361c041ae8a910e6213bc39c80cd16da163c4c1401b852e17d43808071006643c412b82470062006c6f44033804e1c047358a91070a01c43808d290e7203340c68eee804f1ce4398807100de0a5c2fa870113ba23cc6f48b6d17aa1e644318027003600be063830d1669009e39c873113ba01c45b68bd510761ebc2f287011bd201bc14b85f501da04dc86d82c51046037c09a8fd71a59006e878835d2222070a006ce3d02c6396a004cb090e622c1a002c4fd000a002400d80271166160c01783ed0066124400686ff00723ebc52d403980ca1bfc037807906660322019c01b0dce00140048027005e1bfc27e8f530b061d4c1c8815b00ca0fb47aa85c102ba1732017c5830dfe13f43738d1715061c540308f53005e187c21280471ed220dc239402f8b0613f437383910b822a840ad815d1eaa1732013c01b00122f1437f84fd0dce009c01785a31fa6001c0198934805f009c00d8009178a001c01780338c6e00ca017c01b0012001437f84fd0dce309c3a98397005d00ce1ed8398805f006c00480050dfe13f4373852b0e2a21e430f4027803600245e280050dfe01bc1c184fd0dce009c7a9802f006608ec032806100ae3f4c02e8a2b1d261c7c0518039035a266c3a6854506a20e9c15a403985ea251a019c00709fa1b9c01380090dfe24d400d402f89fa009c00286e710a62f147e48de8804f006c00486ff00de13f436a8715004e0f6c2dd802f0c5e00fc782852a805f01bc00d84fd0e2a00241ed85bb005e3c141988ebb0a5500be037801b09fa1c540138005001200bc1ed85bb00721b5438986ff070618cc540896b056a14ac30b867f00ee1f2a017c4fd006600bc01fc6d50dfe01bc06b82010b7618bc1988335044100ce38a86d50dfe01bc27e852b005e035c7f085bb1e0a18ba017c6ff00de36d44f790990f960f6c03b4027804e1c5400d806f09fa14bc20a8433086a3dd46da802f0a56149484c847f0a8a401c1ed9015090e1d942dd870908320cc4262811709ba32c41d48ca31a4616e2017cbd109fa006c38a8fd3001210347ba86d5000a1b9c01780bf046a073c1c5831f0166215a017c4fd00361c547e98009081a36d47ba8415004e01bc2979099005e0d142a283db090e1d9424085bb0e12044c049833103d2131426e8cb1194616e47f98fce805f13f436a8711000a1bfc0378383135a155c0b7817700f1006e00d85831166002400286ff070613f43738043009a309c017906f0342423c38f803e805f13f437f804d008600240028c270066006c8788397013e088c2c1802f06a2156448c83a108521732017c6e7009a1bfc00d88b3000a241c0218009184e00cc8788397013e0e3c54882230b462f14037815d0d2a18e43eb802f08522364075839f02f500be459802e809b43c400d85831166001437f806f09fa1c4c36a8715135a14944c28ff700a600343a283a11f561f5c03c40438036160c45980050dfe01bc27e86e7072210b42e080430daa26b4819878900ee21bc3eb40438036160c27e839102b622cc00283830dce2a843318043009a027c49389850e3e047a026c01b0b0613f41c8815d0b8203742e64043870641bc541871f07fa2a5c01d401b80122f1400284fd0dce006c0268051199214ac38f8715104601bc02182790339010e37f8907104601bc1c1804300b20e3c28a843d032e3c3c3ef845a80b3214c19a8fc90a2a10f41b14051809a006c0048bc5000a01bc27e86e7039e014402c829300be214c7e48515087a0d8c19a8ef080bf0e3c2934059809a) (ReplayFast.packedGroup 6 0x1b8c02e86e906aa1c74008802900060ed40fd804280531b9437186e70c321ba44ca81330c6a006438d86cb0e3a0e9c014913b009205e40a58099009a00f47d387c50f52019460b8b9f04fe05c403340658dc604cc01e8fa70f8a1ea43728065173209fc0c1806793c6270c2fb851080cb1b8c373816d02d2163c5dd40498dca1b8c37386190dd22654099801917e22fa40b6858f181500a637186e90dca1b9c30c899502661c6c361871d066a07d40ac8371207e16340a5802917da063c03240278dc61ba438d871d0dce1c6463b8093186e07d40ac903f029604c41a7401f8dc6017437286e9003e13dc17a82ed01d6009c31a8048804f017400c86e30dce10ac37a401f8dc61ba41aa871b0dca1c74373871900e60bd400f83b119e632144ca86191a2a009a00fc6e300321b9c0f086e300ba006438d86e50e3a1b1437387190dd2019c3218d15106e2cac614815f003e04c4041406780321b8c373806680e71b8c37480190dca1b9c09b81e100cf163c64c405d8dc61ba41aa80190dca034c06b810b021a0bcc033805d00ea13dc62e8ba3011e05d44388bf480bb1ba437287fb00e2328201ec6e50dc61ba45538a53045e268a014c6e50dc600a2008c6e50d8e1b0c371882f20060be402e80110c69006601e801880cf1b943748c3111b204da00cc0730d8602740ae80190d8e1b8c373879d0c5e10d42a2856f17a234d44438066813b01cc00c86c30d960d341d3913a81331b9404c8b99173e2e8c782886081331b940478c1718ba058c7828bf0811f1b9437386e902ea05a45f481551835010e0218c2480e701cc1d88335011e31dc04acc3701271c6c38e871902d205845e08f27069d023e039833507621b9437186e900e2450417a813709ee317460d816902c22e8c7938bf480e7006438d86e50d8e1c7437186e70e321ba4679807100ea0bd417989950a2a18642168e11026606140a58de50c8a01cc0568179133901d637286e30dd204dc03a4083972a05a45f840678dca1b1c371879d0a29009e59581330309007e37186e70dd230dc00f8be88033006437286e30c6a009c00c804880bb1b9437186e90a2d012637186930a7234fa021cbad02d2319a01ec6e30dd20d52013c01900e21a4c69f8b590dca1b8c37480270d0219ec5be8a7d005e217441980430861009e371884880332f4400c8027110e1c0c0248ce4804f1b9c013810b0fae0bd438d86e50e3a1b8c3748137007a31247bd86b50042419c02e8a9109ee0a74650801f17e900f600c802702161b2200cc0e701ca009c38d871d0dc61b9c38c86e9007a3dec83a86b506aa061400c801f19e500f60ae80830d861b2c01e404989ae1f52013c6e30dd20d5437282f5026e020c34e871b0d861b2c373808f049a13dc5d18c7d190a019c1d883a718ba0d4464481750306056c1658bf51932012481e85410a8a32348338c9d19220f7401386151a5d023e17a86e90dca04dc0388ca105ea1b9437487fa81071a2c4df82d10dce1ba412f806f004600d40a68083175a0cd41d88b9910c22e7a041c08f00e2020a047c06f05ea1b9437186e909ee32145fa817502c60ec419a8c16810701bc67983350762115203fcc6d12c501b606d80ec80d715dc0528673019e168412a840100d50176037886680b3287c06f405182761fa4209894c808b03b45b58a39062e037a01dc3f500fd00e61ed81cf0c1500be3808de9005e2a44091873104f200e42ae87010e7228ec00d88fd11e61604226896301c2043c1fd89e71a562c247778181156a280201cc7010e7201c4037873104f228ec00d88fd0dca23cc0178a9102461c143758b690bd21d2c777828919a23b340c48050805f1ce4038806f0e6200ba015c7311421009e0138778801b2c3451182891511002e01585e9007224c4548860517de1c8438f8713191600340388bd11a9e1b9437e806f008a096c12e8365001610ac213848b0076016419d8341074203ac02e882520fe0594107820311ca054202ed0b90646122201dc42700ba3d5c01d81010182090a02cc72103ee0ed4417810d228d002e2f4800a808b17a401c8c8b0c0a1bf462f862b0856396434b82d303ed00e637e8f9507de2f441ff88ad0dfa1b942f48039022200ac03785310b76062454d86030b4e01641fd858e807301bc37e802b0a6216ec1f78bd107fe22b454d81890bd21b94234805902a61a22015cbd10bd21b9437e9013193e09641f78713121a00ac234846b00b20894449402b804e00345e89013193e1c4c1f786e50bd2096448688ad0e423ddc128879317de01c46a786fd00de04444498129217204244838f6b017a00e401588a31446292448e851b14620274507402b87b201bc0988e290456064a006cd4f0bd21b9437e806f19ea00ac0368111001a2fbc8098c9f04b21e4c1288f7707de1c845e88893115a243409490b902123dac71e80bd120e00e44068936801b17a40368ce106ca01bc7728045001a11d2036c06f005601146a7848b1dda3bc4312842b0bd201b4234846d19163b7c24b8bef1376020c5c3406d80da01bc1fd8ef30e1a10b40f0408385a61a5a036c70d00de00ac0228d4f09163bb47788625085a109c67a85e90dca1bf48098edf08f2125c02b88cb115a1a22022c02b00de1bf465288731de2109c6a7848b00da11a4235804480db3bb46a78edf092e))) (q (ReplayFast.packedGroup 6 0x1224121814700ca1c5429540238b9e181c001401f800613f420380950006007c35080610d6d007e54880230006101c01c80611d720014001801101ae016c77780cd00b23a3403b80a1003d00e60028eef0046000c2038025002201bc27e8c950a561c7c38a8027092200fc2f487490c1601647ab88e5065e00e417f403f80c603ea011c003007e000c203800500462a44012801109fa3f4c1ed87f91456168401384910136015c2b5807b00a5015e39a806c80a73bbc6ab800d1ab900fe2038b20806f3bbc6dd8d8f0d02031a004c4fd20660262001c6ff000a13f40048007000628b40a2813d21e201bc0398f4b00ae16ea004cbc5000a04dc00480530b461bfc27e8a9118d6068c49e85570236147402985a3001200dc2d08005150600fc0f680b4807f23f439183b7152245a400b893d010e0374143403787360e847ec400980a6168400285a30e46002439782e5017643e473581870ad6397c09781488013014c2d18e6b00f223f400482311cbd002602985a1000a168c01387231d1a23f40048f3100de02bc06f8209025e01247c680828013063c6f5803f014200dc0044053978a23f402980e7000a04b40378e8d01da173c1ec8eef1f1e397a076c8fd00de03b472f405380a6001447e80e7025a01bc72f8e8d01db020c3e187990ad603c45ea8eee80a7039c0298d1681cf039c50284fd0a560f6447e806f152203b472f87350462015408040ed91fa01bc07680df04620bec080c9c91ddd039e5028079800a3a32001c6ff000a13f417e800720de160c5418715000601e2059c36d1ddd005600a801c80b32874059861d13f6039c02c40fb9dde03347658f0f001b11f400640879cea35ec0b48e50809306c40da804901420162031c06f01f2021c031873b13a9021e53a8b6512ce12ec5564081810e1cd404040d981b202da07cc07f064103d67758d99030605c473c900f1cad03ce7ed805d0b5601aa03fc64700fd03c6329807e81df105c03f40638cb201fa028c051001d014e031805281d71a746f440198032163a074c06f049d039e03784a281c331b407040c980de436a023c797008d015e02b80c881cb001c346402f8bd21bf401740e380b227ec50e85e3054103761ef807e81b711f401340cb89be01fa048c63b0ad5023e06986810196024412780a880330064047405580320152008c0190021036600c875e808b0064022406d803201b206bc0190f65003600c800c807f006401f40478032011a025c0190095024600c809080fb006403e40d380320932068c019096d030e00c80c2819f00644a440cd803210f2065c01909c9031e00c90d4818b006484840c18032232a05fc019114d02f600c88ec816f006459940b380322c42058c019127d02be00c8a52815b00644ed40a9803227e2053c019112d029600c8a248147006451c409f8032294204ec0191149021e00c8b6e810300645c8407180322af2035c019167d017600c8b7280b3006454440498032283a01ec019151900de03784ba805f1c44182805c80570e04878800f22220a0a00dc2731b3900662b1801b003200ac01e8271044e00bc42e87bf013900ae548802b005e21743df801b0ac600dc043822700b100de3e8801900d6006a015c0190036001c1ae800f083a4254009808080331c0400c8de8804300d401080371119006600d80710ac61c0400c800706ba004c2ba4019805e21743df89fd0ac634a400c90db1522048a00ccd29003609e403885630056027c00c8048813f00bc42e87bf0ac6021c113809d9522016639c8058805709e4017885d0f7e158c380801d152221340438227143e00aa027c489009e1c8c159401b8e02006c47e405980b203b204cc48b146d006e20e82790e62026400d8a4a813300bc42e883300e217d45e9822721e21fea04ac1411d250126024807e80f701ec03f40938cde017a047c04b0b25020e11883188007000c0a1407580060e8a039c00310e9019e001866280cb000c7a9405f80061c9202ec0030dc1015653f82fb15790136026805507ee2914815404d809a37a202ac04d0d6a0d846f4404d87ee1a9c35c84ff009a015435a8f391bea12ba028c2fd06ba072a026c3f70b1211e2024c7011cbe03bc695404385ee431a01ec0cb000d00a61fa84071159009e636901a803f0a246ff40198cda0e4c6a783f907e60bc41714011808e001a001d141131e004400186e50dc61ba48b48bc10a2a01c417a813709ee2e8a008c019000600443a8871b0e32009c00f84b2804f000c37286e70812009a008c00300fe006437186e700223474228863080231b9c001807f00321b8c23384530021009e001807f00321b8c373855f0b22343c22f8d34803f212c25640118b223462001cbd100060ec437186e906aa006437381e10ad9000e008800300e231dc04a80190e361c7438c815f10e200841a78f7b02ea2f02008c6e700061ba400c871b0e3a1c64008807118ee007c0a5834f012a07d40fe8c571a7206a4028401f8dd201c463b871b0e3a1b9c00f903f03ea025200fc07118ee056404a401181ce039436186cb0021000e36186cb003e0394073800300230ec41d5865d0695000e00f86e30dd20d5438d86e50e3a1b9c00182f5026e01d427b801117461cac0bc81c902622fd2008cc5d0dd21c6c38e86e702ea023c5fa81f502b2017a001c01f004e) (q (ReplayFast.packedGroup 5 0x33a009c06f04f2034c003800f000201347778027092211f474d400f8002013454880e280173bbc0698001000618dc21d8e9900fa034403d86811afa3a7c3c18088800f000400180070702013402388fd21e2003c1ae8a91152a089c3e3802913a2034c2f1802b148e1f34013849101223bbc096806f0002013400185fb1072012c3c58d6901ea012406d80b0800303ac69680150266002c72f808100020d4c13c856b1d1a34b411583190f861f143d087a91dde004c143806911fa19b401384f5102211f4011844d1e82034a009c08104f200bc0058e8d0ad608ac1c2866f0042169409b801300bd00be0058e4b152239ac0408d2d0002002c72f835304f23a342b5822b06321ef4018873501be00bc013403180aa01745de802680373a3473580a1050d004e5fb817909b50006040800b04f2006c000814f1522392c0378e8d1dde004c717401b810209e4000800b026e3bbc5488385002a089c0378a470b76290c01380fd05be011400d80a5062e00f200dcbbd0e6a015200ac00b1cbd00060058e5f0ad6020413c800104563a32000c06f0102321c0008015070a1694049401580de002c6968d711465000600a806f01020a1c00d866d2022284c01380d31d2e102c77780c501e61664309800080370a1c696856b001623f44908068802b15ac037800b010200544908e28802b01bc13c812d1d1a34b4143806911fa005487c8a351cd5002e878808106ba002a009c0c705120482005c01303c2004c007812d04f200c402080a3015a02dc00584f311fa444400d850e80633c34009800f025a09e439a809f015201ac0058a8711fa444400dc8130f322ec402880d28017001c009800f17ae01bc1c0866d047203fc00581190816163c5238575003603da009c01300de0e04003827921e2003c12b82fd22221bfc5238f93069a16ec10f806501161e742a680d51315004e0098006805f41dc0c780b28053113c8784023993e307c11383d9102d00861ad887f1915007e01880c8802309e47464009806a0c2c7bf8fcb033d0016090807080072f140018011000a13f400f800907f610041fa81cf004600746038029004212441c54029812e02ac05e80c1014e454c79a80d3019601ec01b4021800619b41fa86ff09fa00a44de8a9b006a056c01081050a3a102c03a8350804710041fa83fb002203343518023005e17a403389a1048602fc04e80c3014e08ac7484023819a034c07c8db900f6108a004c023003e000c00886ff000a13f401c805300ae1c7c39086730cda458429581470066056c08e85e9001200fc013405789fa001437f80030022007c01180390c19014e38980b88073) (ReplayFast.packedGroup 4 0x18da37a400480070002000c2d9804d1fae3bbc47e856b01e2397c074800480070a1c13c80070006005c47e8eef152200442b58e5f00de001406482fb05121f0c4e4801f0f42126c4a040038012000413c907d00060392004c7c70016001c0008de90012003409f848900c203840a3400d801637a4000800314da00342c987a4801b37a4005800114da0074001866d007610ec00480d321f2036407780071d1a15ac72f822b003637e2004c007001a04fc004400d800e002c6f480010cda003c00983fb0ad6101c299802d0bda010c20580850d66098c1b7800c801337a40058001000e003c00983fb003a12244748009001b37a40058007001e0032004c3790011003600088290cda35bc0138eef0002000c0064013800220a433685331ade000c5908c8b004e04fc0e6804f1dde003624880f30b8e3c440068ece801f034c0008013001e322c36d85290002000c00c400f80020fec007401380022f4407085730ff229b4007c07f0ad5002e6f4800104f23bbc0038137002e000c069808d11fa002c012800f0c6e28646be807b015201f434083e0801f09e4777806f000e034c47e8013001e0054548808e802b23f42f18007002e17ec4188791179a009a009c01501a5002e13c8007026e005c06988fd0016004c00ac63b09c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40517 : (runProg 6 (evenMask 217) (s40517,get4 s40517 0) p40517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h85 h91 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z754,(R Z5201 u112 112),Z754,Z754⟩,⟨Z1755,Z6132,Z1755,Z1755⟩,⟨Z2596,Z6993,Z2596,Z2596⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4122 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z987,Z5523,Z987,Z987⟩,⟨Z1888,(R Z6356 u85 85),Z1888,Z1888⟩,⟨Z2836,(R Z7469 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),(R Z4732 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5730 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6588,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R (R Z7810 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z5065 u84 84) u109 109),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5863 u117 117),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u12 Z2262 12),Z6807,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5265,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z6188 u85 85),Z1790,Z1790⟩,⟨Z2656,Z7078,Z2656,Z2656⟩⟩,⟨⟨Z267,Z4244,Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5565 u109 109) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6394 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,(R Z7568 u85 85),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z424 65),(R Z4948 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z5773 u112 112) u127 127),Z1336,Z1336⟩,⟨Z2177,Z6652,Z2177,Z2177⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z649 u109 109),(R Z5112 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5972,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u126 Z2391 126),Z6847,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5303 u117 117),Z910,Z910⟩,⟨Z1819,Z6244,Z1819,Z1819⟩,⟨Z2673,Z7146,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z306 7),(R Z4485 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5660,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z6456 u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7628 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,(R Z5011 u127 127),Z484,Z484⟩,⟨(R u91 Z1384 91),(R (R Z5817 u109 109) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2222,(R Z6712 u116 116),Z2222,Z2222⟩,Z3319⟩,⟨⟨Z689,(R Z5155 u84 84),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z6022 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2425,(R Z6883 u116 116),Z2425,Z2425⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,Z5380,Z971,Z971⟩,⟨Z1835,Z6300,Z1835,Z1835⟩,⟨Z2691,(R Z7278 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4648 u109 109) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,Z5693,Z1195,Z1195⟩,⟨Z2042,Z6524,Z2042,Z2042⟩,⟨(R u121 Z2964 121),(R Z7749 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z547 12),Z5045,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5842 u112 112) u127 127),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2244,(R Z6746 u116 116),Z2244,Z2244⟩,Z3378⟩,⟨⟨(R u7 Z716 7),(R Z5180 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z6084 u104 104),Z1726,Z1726⟩,⟨Z2507,(R Z6899 u116 116),Z2507,Z2507⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u12 Z771 12),Z5224,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1759,(R Z6152 u104 104),Z1759,Z1759⟩,⟨(R Z2610 u116 116),(R Z6999 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4160 u84 84) u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1032,Z5540,Z1032,Z1032⟩,⟨Z1897,Z6366,Z1897,Z1897⟩,⟨Z2848,Z7490,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4914 u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5737 u112 112) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7823 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R (R Z5069 u84 84) u117 117),Z599,Z599⟩,⟨(R u126 Z1545 126),(R Z5868 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2282,Z6817,Z2282,Z2282⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3755,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z5283,Z868,Z868⟩,⟨Z1796,Z6200,Z1796,Z1796⟩,⟨(R Z2660 u116 116),Z7085,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z287,Z4376,Z287,Z287⟩,⟨Z1115,(R Z5576 u127 127),Z1115,Z1115⟩,⟨Z1968,Z6410,Z1968,Z1968⟩,⟨Z2897,Z7589,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R Z4972 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R Z5790 u109 109),Z1340,Z1340⟩,⟨Z2186,(R Z6668 u116 116),Z2186,Z2186⟩,(R u64 Z3220 64)⟩,⟨⟨Z653,(R Z5128 u84 84),Z653,Z653⟩,⟨(R u96 Z1638 96),(R Z5984 u85 85),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z914 u84 84),(R Z5308 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1823,Z6260,Z1823,Z1823⟩,⟨Z2677,(R (R Z7165 u104 104) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z314 7),(R Z4528 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5671 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z6472 u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z7651 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5021 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1389 91),(R (R (R Z5822 u109 109) u112 112) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2226,Z6723,Z2226,Z2226⟩,Z3326⟩,⟨⟨Z695,(R (R Z5167 u84 84) u109 109),Z695,Z695⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6887,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,(R (R Z5399 u112 112) u117 117),Z975,Z975⟩,⟨Z1846,Z6312,Z1846,Z1846⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7302 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4666 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u32 32),(R Z5698 u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2052,Z6544,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7754 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5050 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5846 u112 112) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,Z6760,Z2250,Z2250⟩,Z3385⟩,⟨⟨(R u7 Z723 7),(R Z5184 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1738,Z6102,Z1738,Z1738⟩,⟨(R u121 Z2535 121),(R Z6912 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5234 u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1763,(R Z6164 u116 116),Z1763,Z1763⟩,⟨Z2619,Z7038,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5552 u112 112),Z1046,Z1046⟩,⟨(R (R Z1922 u109 109) u117 117),Z6374,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2858,(R (R Z7507 u85 85) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z387,(R Z4919 u84 84),Z387,Z387⟩,⟨(R (R Z1310 u30 30) u58 58),Z5750,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z6620,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7840 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z615,(R (R Z5081 u84 84) u112 112),Z615,Z615⟩,⟨Z1569,(R Z5872 u127 127),Z1569,Z1569⟩,⟨(R Z2292 u76 76),Z6829,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,(R Z5290 u109 109),Z882,Z882⟩,⟨Z1803,(R Z6216 u104 104),Z1803,Z1803⟩,⟨(R Z2664 u116 116),Z7118,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,(R Z4393 u112 112),Z292,Z292⟩,⟨(R Z1124 u85 85),(R Z5580 u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z1973 u104 104),Z6424,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7593,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4995 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1372 91),(R Z5796 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2194,(R (R Z6684 u104 104) u116 116),Z2194,Z2194⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5135 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1649 96),Z5996,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2407,(R Z6867 u116 116),Z2407,Z2407⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z938 u27 27),(R Z5312 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1827,(R Z6276 u104 104),Z1827,Z1827⟩,⟨Z2681,Z7207,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z319 71),(R Z4593 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5679 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R (R Z6488 u85 85) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7695 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5031 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 Z1393 91),(R Z5829 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2234,Z6733,Z2234,Z2234⟩,Z3353⟩,⟨⟨Z702,(R (R (R Z5171 u84 84) u109 109) u127 127),Z702,Z702⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6891,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z5405,Z979,Z979⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6332 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u126 Z2813 126),(R Z7360 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4671 u112 112) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1217 96),(R Z5702 u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2056,Z6560,Z2056,Z2056⟩,⟨(R u57 Z3030 57),(R (R Z7761 u104 104) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z555 12),Z5054,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1496,(R (R Z5851 u112 112) u127 127),Z1496,Z1496⟩,⟨Z2254,Z6789,Z2254,Z2254⟩,Z3415⟩,⟨⟨(R u71 Z739 71),(R (R Z5188 u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z6110,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6928,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z6176,Z1779,Z1779⟩,⟨Z2634,(R Z7063 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4197,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5561 u109 109),Z1077,Z1077⟩,⟨Z1928,Z6386,Z1928,Z1928⟩,⟨(R Z2876 u127 127),(R Z7550 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5760 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2167,Z6638,Z2167,Z2167⟩,⟨(R u126 Z3204 126),(R Z7849 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,(R (R Z5087 u84 84) u127 127),Z625,Z625⟩,⟨(R Z1579 u27 27),Z5962,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6842,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z5296 u112 112),Z899,Z899⟩,⟨Z1814,(R Z6228 u116 116),Z1814,Z1814⟩,⟨Z2669,Z7133,Z2669,Z2669⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨Z1128,Z5584,Z1128,Z1128⟩,⟨Z1977,Z6440,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7612,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,Z5006,Z472,Z472⟩,⟨(R u91 Z1377 91),(R Z5810 u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2210,(R Z6702 u116 116),Z2210,Z2210⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z680,(R Z5142 u84 84),Z680,Z680⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6012 u104 104),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2415,(R (R Z6876 u104 104) u116 116),Z2415,Z2415⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z943 u27 27),Z5371,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1831,(R Z6288 u116 116),Z1831,Z1831⟩,⟨Z2685,Z7253,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z324 71),(R Z4632 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5687 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z6508,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R Z7739 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z5035 u109 109) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u12 Z1410 12),(R (R Z5836 u109 109) u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2239,Z6737,Z2239,Z2239⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R (R Z5175 u84 84) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨Z2463,Z6895,Z2463,Z2463⟩,Z3632⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4092 u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z983,(R (R Z5414 u117 117) u127 127),Z983,Z983⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6344 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2825,Z7447,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4719 u117 117) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),(R Z5707 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2100 57),Z6572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7799,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5059 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5858 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u12 Z2258 12),Z6796,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3428⟩,⟨⟨(R u71 Z746 71),(R (R Z5192 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z6120,Z1750,Z1750⟩,⟨(R (R Z2581 u54 54) u58 58),Z6952,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z5206,Z758,Z758⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨Z2605,Z6994,Z2605,Z2605⟩⟩,⟨⟨(R Z189 u76 76),(R Z4123 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z988,(R Z5524 u109 109),Z988,Z988⟩,⟨Z1893,Z6360,Z1893,Z1893⟩,⟨Z2839,(R Z7474 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R Z4904 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R (R Z5731 u109 109) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6592,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3091,(R Z7813 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5066 u84 84) u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5864 u117 117),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2270,Z6808,Z2270,Z2270⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5266,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6192,Z1791,Z1791⟩,⟨Z2657,(R Z7080 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z268,Z4245,Z268,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5570 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6400,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z7578,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4949,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5777,Z1337,Z1337⟩,⟨Z2180,(R Z6656 u104 104),Z2180,Z2180⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z650 u109 109),(R Z5113 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1633 96),Z5974,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2393 126),Z6856,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z911 u84 84),Z5304,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,(R Z6248 u85 85),Z1820,Z1820⟩,⟨Z2674,(R Z7147 u104 104),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z308 7),(R Z4500 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5661,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z6460 u85 85),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z7632 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,(R Z5017 u117 117),Z485,Z485⟩,⟨(R u91 Z1386 91),(R (R (R Z5819 u109 109) u112 112) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2223,Z6713,Z2223,Z2223⟩,Z3320⟩,⟨⟨Z691,(R Z5163 u84 84),Z691,Z691⟩,⟨(R u1 Z1672 1),(R Z6024 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z6884,Z2426,Z2426⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R Z5394 u109 109),Z972,Z972⟩,⟨Z1836,(R Z6304 u85 85),Z1836,Z1836⟩,⟨Z2692,(R (R Z7285 u104 104) u116 116),Z2692,Z2692⟩⟩,⟨⟨(R u71 Z329 71),(R Z4655 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u32 32),Z5695,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2044,(R Z6528 u116 116),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7750,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5046 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1433 96),(R (R Z5843 u112 112) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2245,Z6749,Z2245,Z2245⟩,Z3380⟩,⟨⟨(R u7 Z719 7),(R Z5181 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6092,Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6900,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z782 u32 32),(R Z5227 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1760,Z6154,Z1760,Z1760⟩,⟨Z2611,Z7012,Z2611,Z2611⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4161 u84 84) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1038,(R Z5541 u127 127),Z1038,Z1038⟩,⟨(R Z1919 u109 109),Z6368,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2849,Z7491,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z366 71),(R Z4915 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6608,Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R (R Z7825 u104 104) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z602,(R Z5070 u84 84),Z602,Z602⟩,⟨(R u126 Z1546 126),(R Z5869 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2289 u112 112),(R Z6818 u85 85),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z5284 u127 127),Z875,Z875⟩,⟨Z1797,Z6204,Z1797,Z1797⟩,⟨(R Z2661 u116 116),Z7096,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z288,Z4380,Z288,Z288⟩,⟨Z1118,(R Z5577 u117 117),Z1118,Z1118⟩,⟨Z1969,Z6412,Z1969,Z1969⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7590,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z436,(R Z4975 u117 117),Z436,Z436⟩,⟨(R u91 Z1368 91),(R (R Z5792 u109 109) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2187,Z6672,Z2187,Z2187⟩,(R u64 Z3221 64)⟩,⟨⟨Z654,(R (R Z5131 u84 84) u112 112),Z654,Z654⟩,⟨(R u96 Z1640 96),Z5988,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,(R Z6861 u116 116),Z2402,Z2402⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R Z5309 u117 117) u127 127),Z915,Z915⟩,⟨Z1824,Z6264,Z1824,Z1824⟩,⟨Z2678,Z7192,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5672 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z6476 u85 85) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R (R (R Z7680 u85 85) u104 104) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5022 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1390 91),(R Z5826 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,Z3328⟩,⟨⟨Z696,(R (R (R Z5168 u84 84) u109 109) u117 117),Z696,Z696⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6888,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z5401 u112 112),Z976,Z976⟩,⟨Z1848,Z6316,Z1848,Z1848⟩,⟨(R Z2745 u61 61),Z7303,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4667 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1208 u32 32),Z5699,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2053,Z6548,Z2053,Z2053⟩,⟨(R u57 Z3020 57),Z7755,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5051 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5848 u112 112) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2251 12),(R Z6762 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3386⟩,⟨⟨(R u7 Z725 7),(R Z5185 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,Z6104,Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6918,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,Z5248,Z811,Z811⟩,⟨Z1764,Z6168,Z1764,Z1764⟩,⟨Z2620,Z7043,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4177 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R Z5558 u127 127),Z1047,Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),Z6376,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7512,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5752 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6628,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z7842 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R Z5082 u84 84),Z620,Z620⟩,⟨(R (R Z1574 u27 27) u32 32),Z5956,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6837 u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R Z5292 u112 112),Z887,Z887⟩,⟨Z1805,Z6220,Z1805,Z1805⟩,⟨Z2665,Z7129,Z2665,Z2665⟩⟩,⟨⟨Z293,(R Z4396 u112 112),Z293,Z293⟩,⟨(R Z1125 u85 85),(R Z5581 u117 117),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z1974 u104 104),Z6428,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7594,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z5000,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1373 91),(R Z5800 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2196,(R Z6688 u104 104),Z2196,Z2196⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5136 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6000,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2411,(R Z6869 u104 104),Z2411,Z2411⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,Z5338,Z940,Z940⟩,⟨Z1828,Z6280,Z1828,Z1828⟩,⟨Z2682,Z7217,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z320 71),(R Z4595 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5680 u109 109) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6492 u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R (R Z5032 u109 109) u117 117),Z493,Z493⟩,⟨Z1394,(R (R Z5831 u109 109) u127 127),Z1394,Z1394⟩,⟨Z2235,Z6734,Z2235,Z2235⟩,Z3355⟩,⟨⟨Z703,(R (R Z5172 u84 84) u112 112),Z703,Z703⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6892,Z2459,Z2459⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z5406,Z980,Z980⟩,⟨(R Z1866 u104 104),Z6336,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2815 126),(R (R Z7390 u104 104) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4672 u112 112) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1222 96),(R (R Z5704 u117 117) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2086 57),(R Z6562 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7764 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5055 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1497 u85 85),(R (R Z5852 u112 112) u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u12 Z2255 12),(R Z6791 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3424⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z6112,Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R Z6941 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5260 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z6178,Z1787,Z1787⟩,⟨Z2651,Z7064,Z2651,Z2651⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨Z1079,(R (R Z5562 u109 109) u117 117),Z1079,Z1079⟩,⟨Z1931,Z6388,Z1931,Z1931⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7555 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4929 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R Z5765 u109 109),Z1316,Z1316⟩,⟨Z2171,Z6644,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z7851 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z628,(R (R Z5107 u84 84) u109 109),Z628,Z628⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5964,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6843 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R (R Z5297 u112 112) u127 127),Z907,Z907⟩,⟨Z1815,Z6232,Z1815,Z1815⟩,⟨Z2670,Z7134,Z2670,Z2670⟩⟩,⟨⟨Z297,(R Z4420 u127 127),Z297,Z297⟩,⟨Z1129,(R Z5585 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z6444 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7621 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z5007,Z473,Z473⟩,⟨(R u91 Z1378 91),(R (R Z5813 u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2217,(R Z6704 u116 116),Z2217,Z2217⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z682,(R Z5146 u84 84),Z682,Z682⟩,⟨(R (R u96 Z1658 96) u128 128),Z6014,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2417,(R Z6877 u104 104),Z2417,Z2417⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),(R Z5372 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1832,Z6292,Z1832,Z1832⟩,⟨Z2686,(R Z7255 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4633 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5690 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u104 104),Z6512,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z7742,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z5040 u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u12 Z1414 12),(R (R Z5837 u109 109) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2241,Z6738,Z2241,Z2241⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R (R Z5176 u84 84) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z6068,Z1720,Z1720⟩,⟨(R u64 Z2464 64),(R Z6896 u104 104),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4108 u117 117),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z984,Z5415,Z984,Z984⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨Z2826,Z7449,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4724,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5715,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),Z6576,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R Z7801 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z560 12),(R Z5061 u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1533 126),Z5860,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2259,Z6798,Z2259,Z2259⟩,Z3430⟩,⟨⟨(R u71 Z748 71),Z5194,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z6124 u85 85),Z1752,Z1752⟩,⟨(R (R Z2582 u54 54) u58 58),Z6961,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u12 Z759 12),(R Z5207 u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1757,Z6144,Z1757,Z1757⟩,⟨(R Z2607 u116 116),Z6995,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4124 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z989,Z5530,Z989,Z989⟩,⟨Z1894,Z6362,Z1894,Z1894⟩,⟨Z2840,(R (R Z7481 u104 104) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z362 71),(R Z4909 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5733 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2125 121),(R Z6596 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3095 u58 58),(R Z7821 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z565 12),(R Z5067 u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5866,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2271,Z6814,Z2271,Z2271⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u85 85),Z5275,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1793,Z6194,Z1793,Z1793⟩,⟨Z2658,Z7082,Z2658,Z2658⟩⟩,⟨⟨Z269,Z4248,Z269,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5571 u112 112) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,(R Z6404 u85 85),Z1957,Z1957⟩,⟨Z2888,(R Z7586 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5786,Z1338,Z1338⟩,⟨Z2183,Z6660,Z2183,Z2183⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z651 u109 109),(R (R Z5114 u84 84) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1635 96),Z5976,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u126 Z2394 126),Z6857,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z912 u84 84),(R Z5306 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨Z2675,(R Z7158 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z309 7),Z4508,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5665 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z6464 u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),(R Z7648 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,Z5018,Z486,Z486⟩,⟨(R u91 Z1387 91),(R (R Z5820 u109 109) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,Z6715,Z2224,Z2224⟩,Z3322⟩,⟨⟨Z692,(R (R Z5164 u84 84) u127 127),Z692,Z692⟩,⟨(R u65 Z1689 65),Z6028,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2427,Z6885,Z2427,Z2427⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R Z5395 u109 109),Z973,Z973⟩,⟨Z1837,Z6308,Z1837,Z1837⟩,⟨Z2735,Z7287,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R Z4664 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,Z5696,Z1205,Z1205⟩,⟨Z2047,Z6532,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7752 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5047 u117 117),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1447,(R Z5844 u112 112),Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z6751,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3382⟩,⟨⟨(R u7 Z720 7),(R (R Z5182 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R Z6096 u116 116),Z1734,Z1734⟩,⟨(R u57 Z2512 57),Z6909,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z787 96),Z5232,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1761,Z6160,Z1761,Z1761⟩,⟨(R Z2612 u116 116),Z7024,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4164 u84 84) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z5549,Z1041,Z1041⟩,⟨(R Z1920 u117 117),Z6370,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2850,(R Z7499 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z368 71),(R Z4916 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,(R Z5748 u117 117),Z1288,Z1288⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6612 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),(R Z7828 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z605,(R Z5071 u84 84),Z605,Z605⟩,⟨Z1553,(R (R Z5870 u117 117) u127 127),Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6819 u85 85),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R Z5287 u109 109),Z877,Z877⟩,⟨Z1799,Z6208,Z1799,Z1799⟩,⟨(R Z2662 u116 116),Z7097,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z289,(R Z4390 u109 109),Z289,Z289⟩,⟨Z1121,Z5578,Z1121,Z1121⟩,⟨(R Z1971 u104 104),Z6416,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7591,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4977,Z440,Z440⟩,⟨(R u91 Z1369 91),(R Z5794 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2188,(R Z6680 u104 104),Z2188,Z2188⟩,Z3231⟩,⟨⟨Z657,(R Z5132 u84 84),Z657,Z657⟩,⟨(R u96 Z1643 96),Z5990,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2403,(R Z6864 u104 104),Z2403,Z2403⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z916 u84 84),Z5310,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1825,Z6268,Z1825,Z1825⟩,⟨Z2679,Z7198,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z317 7),(R Z4552 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5673 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6480 u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R (R Z7683 u85 85) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5028 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1391 91),(R (R Z5827 u109 109) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2230,(R Z6726 u104 104),Z2230,Z2230⟩,Z3351⟩,⟨⟨Z699,(R (R Z5169 u84 84) u109 109),Z699,Z699⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6889 u85 85),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R (R Z5402 u112 112) u127 127),Z977,Z977⟩,⟨Z1853,Z6324,Z1853,Z1853⟩,⟨(R u126 Z2809 126),Z7322,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R Z4668 u112 112),Z334,Z334⟩,⟨(R u96 Z1210 96),Z5700,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2054,(R Z6552 u104 104),Z2054,Z2054⟩,⟨(R u57 Z3021 57),(R Z7757 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5052 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5849 u112 112) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z6764,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3388⟩,⟨⟨(R u71 Z733 71),(R (R Z5186 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z6106,Z1740,Z1740⟩,⟨(R u121 Z2542 121),(R Z6920 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z5253,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨Z2623,Z7049,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4179 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R (R Z5559 u109 109) u112 112),Z1049,Z1049⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7520 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u58 58),(R Z5754 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6632,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R (R Z7844 u104 104) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,(R Z5085 u84 84),Z621,Z621⟩,⟨(R Z1577 u32 32),Z5958,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6840,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z5293 u112 112),Z895,Z895⟩,⟨Z1808,Z6224,Z1808,Z1808⟩,⟨Z2667,Z7130,Z2667,Z2667⟩⟩,⟨⟨Z294,Z4397,Z294,Z294⟩,⟨(R Z1126 u85 85),(R Z5582 u117 117),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1975,(R Z6432 u104 104),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z7595 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z5001 u127 127),Z459,Z459⟩,⟨(R u91 Z1375 91),(R (R Z5801 u112 112) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2198,(R Z6694 u116 116),Z2198,Z2198⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5137 u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6004,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2412,Z6870,Z2412,Z2412⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z941 u27 27),Z5361,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1829,Z6284,Z1829,Z1829⟩,⟨Z2683,Z7223,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4624 u109 109) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5685 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6496,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z5033 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u12 Z1408 12),(R (R Z5832 u109 109) u117 117),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2236,Z6735,Z2236,Z2236⟩,Z3357⟩,⟨⟨Z704,(R (R Z5173 u84 84) u112 112),Z704,Z704⟩,⟨(R u65 Z1704 65),(R Z6056 u85 85),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z5409,Z981,Z981⟩,⟨(R (R Z1867 u104 104) u116 116),Z6340,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z7403,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4707 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1223 96),Z5705,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2089 57),(R Z6564 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7768 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5056 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1498 u85 85),Z5854,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R Z5190 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z6114,Z1746,Z1746⟩,⟨Z2560,Z6942,Z2560,Z2560⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z5261 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6180,Z1788,Z1788⟩,⟨Z2652,Z7072,Z2652,Z2652⟩⟩,⟨⟨Z262,Z4236,Z262,Z262⟩,⟨Z1082,(R Z5563 u109 109),Z1082,Z1082⟩,⟨Z1937,Z6390,Z1937,Z1937⟩,⟨Z2878,(R (R Z7559 u104 104) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5766 u109 109),Z1322,Z1322⟩,⟨Z2173,(R Z6646 u116 116),Z2173,Z2173⟩,(R u126 Z3206 126)⟩,⟨⟨Z646,(R Z5110 u84 84),Z646,Z646⟩,⟨(R u96 Z1582 96),Z5968,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6844,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨Z908,Z5301,Z908,Z908⟩,⟨Z1817,Z6236,Z1817,Z1817⟩,⟨Z2671,(R Z7135 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z298,Z4472,Z298,Z298⟩,⟨(R u7 Z1132 7),(R Z5586 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z6448,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R Z5008 u117 117),Z476,Z476⟩,⟨(R u91 Z1379 91),(R Z5815 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2219,Z6708,Z2219,Z2219⟩,Z3317⟩,⟨⟨Z683,(R (R Z5147 u84 84) u127 127),Z683,Z683⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨Z2418,Z6878,Z2418,Z2418⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z961 91),(R Z5378 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1833,Z6294,Z1833,Z1833⟩,⟨Z2689,Z7266,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z326 71),(R Z4640 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1177 u85 85),(R Z5691 u112 112),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2031,(R Z6516 u104 104),Z2031,Z2031⟩,⟨(R u121 Z2962 121),(R Z7743 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z5041 u112 112) u127 127),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5838 u112 112),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z6076,Z1723,Z1723⟩,⟨Z2472,Z6897,Z2472,Z2472⟩,Z3635⟩⟩,⟨⟨⟨Z164,Z4116,Z164,Z164⟩,⟨Z985,(R Z5416 u127 127),Z985,Z985⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨Z2827,(R Z7451 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R Z4730 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5724 u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2112 121),Z6580,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5063 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1535 126),(R Z5861 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u12 Z2260 12),(R Z6804 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3441⟩,⟨⟨(R u71 Z749 71),Z5198,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z6128,Z1753,Z1753⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6976 u85 85),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u12 Z769 12),Z5223,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1758,Z6148,Z1758,Z1758⟩,⟨(R Z2608 u116 116),(R Z6996 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4133 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z990,(R Z5534 u109 109),Z990,Z990⟩,⟨Z1895,Z6364,Z1895,Z1895⟩,⟨Z2846,(R Z7484 u116 116),Z2846,Z2846⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4913 u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5736 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2131 u109 109),Z6600,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7822,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5068 u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u126 Z1544 126),(R Z5867 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2276,(R Z6816 u116 116),Z2276,Z2276⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5280,Z864,Z864⟩,⟨Z1794,Z6196,Z1794,Z1794⟩,⟨Z2659,Z7084,Z2659,Z2659⟩⟩,⟨⟨Z270,Z4308,Z270,Z270⟩,⟨Z1114,Z5575,Z1114,Z1114⟩,⟨Z1959,Z6408,Z1959,Z1959⟩,⟨(R u64 Z2895 64),Z7588,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4971 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R Z5788 u127 127),Z1339,Z1339⟩,⟨Z2185,Z6664,Z2185,Z2185⟩,(R u64 Z3219 64)⟩,⟨⟨Z652,(R Z5127 u84 84),Z652,Z652⟩,⟨(R u96 Z1637 96),Z5980,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6858 u104 104),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5307 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z6256,Z1822,Z1822⟩,⟨Z2676,(R Z7161 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z311 7),(R Z4524 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),Z5670,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z6468 u85 85),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R (R Z7650 u85 85) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u76 76),Z5019,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1388 91),(R (R Z5821 u109 109) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,Z6716,Z2225,Z2225⟩,Z3324⟩,⟨⟨Z693,(R (R (R Z5165 u84 84) u109 109) u112 112),Z693,Z693⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6886,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,(R Z5397 u112 112),Z974,Z974⟩,⟨Z1838,Z6310,Z1838,Z1838⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7288 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4665 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u32 32),(R Z5697 u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2051,Z6536,Z2051,Z2051⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7753,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z550 12),Z5048,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1461,(R Z5845 u112 112),Z1461,Z1461⟩,⟨(R u12 Z2249 12),Z6754,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3384⟩,⟨⟨(R u7 Z722 7),(R (R Z5183 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z6100,Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z798 96),Z5233,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1762,(R Z6162 u116 116),Z1762,Z1762⟩,⟨Z2613,(R (R Z7029 u104 104) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5551 u109 109),Z1044,Z1044⟩,⟨(R (R Z1921 u109 109) u117 117),Z6372,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2857,Z7500,Z2857,Z2857⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4917 u84 84) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1302,(R (R Z5749 u117 117) u127 127),Z1302,Z1302⟩,⟨(R (R Z2159 u46 46) u58 58),Z6614,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7835 u104 104) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R (R Z5072 u84 84) u127 127),Z609,Z609⟩,⟨Z1568,(R (R Z5871 u117 117) u127 127),Z1568,Z1568⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z6824 u85 85) u104 104),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z879,(R Z5289 u109 109),Z879,Z879⟩,⟨Z1802,Z6212,Z1802,Z1802⟩,⟨(R Z2663 u116 116),(R Z7108 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z291,(R Z4392 u109 109),Z291,Z291⟩,⟨(R Z1123 u85 85),Z5579,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1972 u104 104),Z6420,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7592 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4994 u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1370 91),(R (R Z5795 u109 109) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,(R (R Z6682 u104 104) u116 116),Z2189,Z2189⟩,(R Z3237 u61 61)⟩,⟨⟨Z663,(R Z5133 u84 84),Z663,Z663⟩,⟨(R u96 Z1646 96),Z5992,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2404,Z6865,Z2404,Z2404⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5311 u127 127),Z917,Z917⟩,⟨Z1826,Z6272,Z1826,Z1826⟩,⟨Z2680,(R Z7200 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z318 71),(R Z4590 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z5678,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z6484 u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R (R Z7685 u85 85) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R (R Z5029 u109 109) u112 112),Z491,Z491⟩,⟨(R u91 Z1392 91),(R (R Z5828 u109 109) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2233,Z6731,Z2233,Z2233⟩,Z3352⟩,⟨⟨Z701,(R (R Z5170 u84 84) u109 109),Z701,Z701⟩,⟨(R u65 Z1700 65),Z6044,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6890,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,(R Z5404 u117 117),Z978,Z978⟩,⟨Z1859,Z6328,Z1859,Z1859⟩,⟨(R u126 Z2812 126),Z7358,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4670 u112 112) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z5701 u127 127),Z1212,Z1212⟩,⟨Z2055,Z6554,Z2055,Z2055⟩,⟨(R u57 Z3029 57),(R Z7759 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5053 u117 117) u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1495 u85 85),(R Z5850 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2253,Z6783,Z2253,Z2253⟩,Z3390⟩,⟨⟨(R u71 Z736 71),(R (R Z5187 u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z6108,Z1741,Z1741⟩,⟨(R u121 Z2547 121),(R Z6927 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z5255,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z6174,Z1773,Z1773⟩,⟨Z2632,(R Z7051 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5560 u109 109),Z1076,Z1076⟩,⟨Z1925,(R Z6384 u104 104),Z1925,Z1925⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7529 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4926,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5759,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2166,(R Z6636 u104 104),Z2166,Z2166⟩,⟨(R u126 Z3199 126),(R (R Z7848 u104 104) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z623,(R Z5086 u84 84),Z623,Z623⟩,⟨(R (R Z1578 u27 27) u32 32),Z5960,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2310,Z6841,Z2310,Z2310⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R Z5295 u112 112),Z897,Z897⟩,⟨Z1813,(R Z6226 u116 116),Z1813,Z1813⟩,⟨Z2668,(R Z7132 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z295,(R Z4408 u117 117),Z295,Z295⟩,⟨(R Z1127 u85 85),(R (R Z5583 u117 117) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z1976 u104 104),Z6436,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2940 57),Z7596,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z465,(R Z5005 u112 112),Z465,Z465⟩,⟨(R u91 Z1376 91),(R Z5806 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2207,Z6700,Z2207,Z2207⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z679,(R Z5138 u84 84),Z679,Z679⟩,⟨(R (R u96 Z1656 96) u128 128),Z6008,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2413,(R Z6874 u104 104),Z2413,Z2413⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u27 27),(R Z5362 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1830,(R Z6286 u116 116),Z1830,Z1830⟩,⟨Z2684,Z7251,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),(R Z4630 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R (R Z5686 u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6500,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z7737,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5034 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1409,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1409,Z1409⟩,⟨Z2238,(R Z6736 u85 85),Z2238,Z2238⟩,Z3359⟩,⟨⟨Z705,(R (R (R Z5174 u84 84) u112 112) u117 117),Z705,Z705⟩,⟨Z1706,Z6060,Z1706,Z1706⟩,⟨(R u64 Z2462 64),Z6894,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨Z982,(R Z5413 u117 117),Z982,Z982⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6342 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z7413,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4716 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1228 96),(R Z5706 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2095 57),Z6568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z7798 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z558 12),(R Z5057 u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1499 u85 85),Z5855,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u12 Z2257 12),Z6795,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3427⟩,⟨⟨(R u71 Z745 71),(R (R Z5191 u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z6116,Z1749,Z1749⟩,⟨Z2576,Z6949,Z2576,Z2576⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5263,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1789,Z6184,Z1789,Z1789⟩,⟨Z2655,(R Z7077 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z265,(R Z4240 u117 117),Z265,Z265⟩,⟨Z1088,(R Z5564 u109 109),Z1088,Z1088⟩,⟨(R (R Z1945 u46 46) u54 54),Z6392,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,(R Z7566 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z422 65),Z4941,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5772 u112 112),Z1328,Z1328⟩,⟨Z2175,(R Z6648 u116 116),Z2175,Z2175⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z647 u109 109),(R (R Z5111 u84 84) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5970,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6846 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5302 u127 127),Z909,Z909⟩,⟨Z1818,Z6240,Z1818,Z1818⟩,⟨Z2672,Z7136,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z304 7),(R Z4484 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5657,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z6452 u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R (R Z7625 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R u91 Z1381 91),(R Z5816 u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2220,(R Z6710 u116 116),Z2220,Z2220⟩,Z3318⟩,⟨⟨Z687,(R Z5151 u84 84),Z687,Z687⟩,⟨(R u1 Z1663 1),Z6020,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,(R Z6879 u116 116),Z2423,Z2423⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u84 84),Z5379,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z6296,Z1834,Z1834⟩,⟨Z2690,(R Z7267 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z327 71),(R Z4644 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R (R Z5692 u112 112) u127 127),Z1182,Z1182⟩,⟨Z2041,Z6520,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z7746 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5043 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1424 91),(R Z5841 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2243,Z6744,Z2243,Z2243⟩,Z3376⟩,⟨⟨(R u7 Z714 7),(R Z5178 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z6080,Z1724,Z1724⟩,⟨(R Z2476 u46 46),Z6898,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3641⟩⟩,⟨⟨⟨Z180,(R Z4121 u84 84),Z180,Z180⟩,⟨Z986,(R Z5417 u127 127),Z986,Z986⟩,⟨Z1885,Z6352,Z1885,Z1885⟩,⟨Z2830,(R Z7463 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),(R Z4731 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),(R (R Z5725 u109 109) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R Z6584 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7808 u104 104),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u12 Z562 12),(R Z5064 u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u126 Z1536 126),(R Z5862 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u12 Z2261 12),Z6805,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3443⟩,⟨⟨(R u71 Z751 71),(R Z5200 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z6130,Z1754,Z1754⟩,⟨Z2593,(R (R Z6977 u85 85) u104 104),Z2593,Z2593⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40517 ok40517)
