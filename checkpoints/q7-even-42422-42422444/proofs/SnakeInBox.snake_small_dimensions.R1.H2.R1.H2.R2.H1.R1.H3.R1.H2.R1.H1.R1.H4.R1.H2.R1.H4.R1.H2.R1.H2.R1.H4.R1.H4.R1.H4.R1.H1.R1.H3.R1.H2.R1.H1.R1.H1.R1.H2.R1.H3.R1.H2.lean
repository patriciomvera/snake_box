import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 6789149499130388987926) (lf 57349)) (node (lf 88253503491431971867082756) (lf 119858847760436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 918834387058524214) (lf 14295801989) (lf 14295801989)) (node (lf 13208400238163494748198) (lf 1130534359092019232) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 614411) (lf 3219847) (lf 7453232293481722200100) (lf 614411)) (node (lf 1351106279510458380) (lf 128657088397396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 8634031095177303195712) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 828743699054886920) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 123154362794024) (lf 8781541992974418231352) (lf 10403111059)) (node (lf 1387139475112755220) (lf 1053928082228723740) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 990910679573217428) (lf 8634112170965712289876) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056429) (lf 1071957873766367240) (lf 2056429) (lf 2056429))) (node (node (lf 1279039888305586188) (lf 1053968763756265483) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550824107) (lf 1117019159478976552) (lf 12550824107) (lf 12550824107)) (node (lf 15101305051) (lf 138000118136840) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 6789194529629104635916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204357) (lf 3424597) (lf 6789122479731647971354) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 12214730806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1053942375879884854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 137999850127398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 12214951990) (lf 8781541981979301953572) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 139652607492186) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 1116998268758130752) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 82469680496648) (lf 974947) (lf 974947))) (node (node (lf 117110136348821) (lf 981883684142137396) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512781245968695318) (lf 1053936877918584872) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116066455) (lf 9150593984532266614870) (lf 135804116066455) (lf 135804116066455)) (node (lf 925761) (lf 6124985642184786214924) (lf 925761) (lf 925761))) (node (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (node (lf 139650863153334) (lf 918828889500385324) (lf 139650863153334) (lf 139650863153334)) (node (lf 69825364451415) (lf 1130500272888872972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 6789095454835348815892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 792718203121172506) (lf 2483101701)) (node (lf 31338833174537) (lf 112163071557696) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270279) (lf 954865383100809274) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962059) (lf 1130514569493037112) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 15033491552) (lf 8781478932684030279718) (lf 1187975)) (node (lf 62125695672337) (lf 810733698323644444) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716473472877428752) (lf 981894677446475848) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1126035161941164210) (lf 828752495148040200) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 819742003734659206) (lf 105562445316160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16577388695) (lf 1053947873035026472) (lf 16577388695) (lf 16577388695)) (node (lf 66526426865737) (lf 1053962167089184858) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 675616916227932172) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919820304) (lf 12885426216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97322144410151951708749891) (lf 9371981911925203976236) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709823844512) (lf 1130534358286712852) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260721) (lf 7305649324896429572116) (lf 3260721) (lf 3260721)))) (node (node (node (lf 188423) (lf 3342703) (lf 7305658338692754096160) (lf 188423)) (node (lf 90068884532267569981440010) (lf 128656283091016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 9371981919621785370682) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 738667307118723080) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139273) (lf 810733704162213916) (lf 7305739412282139934768) (lf 139273)) (node (lf 3959873587) (lf 837755300114546716) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1008918474234003532) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 828755793682972680) (lf 17114783959) (lf 17114783959))) (node (node (lf 85232590957989897410068490) (lf 981902375571374166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11511308769138242404392) (lf 981902372551442472) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1117015867454570708) (lf 1053968764158951526) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 7969714092754625363980) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 963869283820683316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442819) (lf 1130496975293464602) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 7453313349478921994260) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 7305739397988488773654) (lf 548869)) (node (lf 12148056227) (lf 12080513076) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 8486466144289054965814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 1130504672546062372) (lf 15504007335) (lf 15504007335))) (node (node (lf 1663115) (lf 112159246352395) (lf 6789167521225479897124) (lf 1663115)) (node (lf 130304007577771) (lf 119861129461846) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097464460) (lf 8634058116775067467840) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485263) (lf 972858889278226440) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161240211) (lf 128652189450280) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 101716973625493) (lf 1144000075715706908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9150639019429028773972) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 107758448312328) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 1144042956669141032) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 138001997414408) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 7231952416195958210572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7969714100451206758426) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 7822284280641524072506) (lf 4899528773) (lf 4899528773)) (node (lf 16711999689) (lf 1130511270018580522) (lf 16711999689) (lf 16711999689))) (node (node (lf 253969) (lf 12885426187) (lf 6494019617145101828134) (lf 253969)) (node (lf 3154468903) (lf 136354475212896) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9150503904843137646664) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 891797393312530440) (lf 679987) (lf 679987))) (node (node (lf 954862087519248530) (lf 1116991671687872523) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957927) (lf 98963563118632) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 9150639020528540401750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 963864885774172204) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 137998105296908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 7969687075554907602964) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 7305793443383040573466) (lf 4630618117)) (node (lf 31339370061833) (lf 123158187999296) (lf 31339370061833) (lf 31339370061833)) (node (lf 58829979623499) (lf 963872582355566650) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234498250) (lf 1130512371275055172) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695883) (lf 15436177510) (lf 891803991993270310) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1008892084880736284) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 9150593976835685220424) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 90166262005768) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 1035937872303685643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 963880277192015912) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 1144034160576168026) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326217) (lf 6789095450437302304780) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954589) (lf 14362001448) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 1144008871808729132) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 6789149498030877360148) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3424627) (lf 7969786161343779700768) (lf 1368199)) (node (lf 129205167022243) (lf 116561923440716) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 1116994970223247418) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 828739301008310280) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 1008892084880637959) (lf 7305793455477668479024) (lf 10805715085)) (node (lf 12148170899) (lf 9150449837458353291292) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 9150639015030982262860) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 828759092217905160) (lf 16577650871) (lf 16577650871))) (node (node (lf 6862900449933387776138) (lf 1117010363385823243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 1144031961552699432) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 9372063008604333998182) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7305649320498383061004) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 119858310889516) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 1116991671688364084) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859749) (lf 1130512368456482842) (lf 1859749) (lf 1859749)) (node (lf 3506491) (lf 7453367392674450538516) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 7305793441184017317910) (lf 286731)) (node (lf 12148056197) (lf 105565330604086) (lf 12148056197) (lf 12148056197)) (node (lf 113812943986883) (lf 981884781841825846) (lf 113812943986883) (lf 113812943986883)) (node (lf 16577781959) (lf 137999715909668) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 7231916400593078714404) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 14362214486) (lf 97318390243469) (lf 97318390243469)) (node (lf 647243) (lf 9150593972437638709312) (lf 647243) (lf 647243)) (node (lf 131407344877774) (lf 720658405899026440) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10182836931262867980292) (lf 864785690750451719) (lf 1071965570348073030) (lf 10182836931262867980292)) (node (lf 99517749035156) (lf 837764092583575592) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641372183) (lf 9372062998708729348180) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040505) (lf 972888576092618760) (lf 1040505) (lf 1040505))) (node (node (lf 121506572181645) (lf 1117021359777448042) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953510047) (lf 8264961094718503436332) (lf 12953510047) (lf 12953510047)) (node (lf 14832803997) (lf 138004682096648) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 8781478918390379118604) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3440987) (lf 6272640667264605274138) (lf 1597579)) (node (lf 1035927981061849222) (lf 119859250413626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 9150449853951027707962) (lf 4899528713) (lf 4899528713)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 13691347020) (lf 7453277330577507614758) (lf 385035)) (node (lf 26941189365801) (lf 136354877866086) (lf 26941189365801) (lf 26941189365801)) (node (lf 7584096335) (lf 8265105225299742343240) (lf 7584096335) (lf 7584096335)) (node (lf 2023635) (lf 792721498568917000) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1116992772475125814) (lf 1237015) (lf 1237015)) (node (lf 16577405111) (lf 1116992771199516712) (lf 16577405111) (lf 16577405111)) (node (lf 53332287348821) (lf 8634085152666482901082) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 666609716973174796) (lf 3260675) (lf 3260675))) (node (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (node (lf 12953526433) (lf 8486511174787770613804) (lf 12953526433) (lf 12953526433)) (node (lf 6510338137) (lf 1130491477332590612) (lf 6510338137) (lf 6510338137)) (node (lf 3326251) (lf 6789122476433113088020) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 1071941381092261914) (lf 11074117765)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 981886980865081402) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444022773874507946) (lf 1130534361642156102) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 927828394321723526) (lf 1106032) (lf 6789194546121779052586) (lf 927828394321723526)) (node (lf 105564995944592) (lf 7084324429206577840156) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430150867) (lf 9371981927318366765128) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 828753594659684360) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 1053954470104891403) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279136297) (lf 1053954470104891432) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 9150621011627589025888) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454621) (lf 15704342568) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 7379562419573154644020) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 1130511268676403222) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 6789167512429386874900) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 7305793446681575456800) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 128656551526476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996997) (lf 7822320312737077985344) (lf 5167996997) (lf 5167996997)) (node (lf 69826438324327) (lf 972854491231649800) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1204243) (lf 85769423388683) (lf 1071953475720167472) (lf 1204243)) (node (lf 12550824099) (lf 9371927859933582409756) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 8265105231896812109908) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130777) (lf 972874282441244680) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136351858475188) (lf 1117012562409111592) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558295504352788506) (lf 1144050653250650224) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 6789149493632830849036) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 136350985551916) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 8264979114614571089974) (lf 14295802051) (lf 14295802051)) (node (lf 1941669) (lf 1130493677161185312) (lf 1941669) (lf 1941669)) (node (lf 3457347) (lf 6493947550754970746902) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548899) (lf 3293521) (lf 891795195900248086) (lf 548899)) (node (lf 30239724216359) (lf 117659958689846) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 9150593966940080570422) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 1130504672680280102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 1138728) (lf 7305739405685070168100) (lf 112711552868493)) (node (lf 792728653582860428) (lf 126458467762266) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 925807) (lf 828744798566531080) (lf 925807) (lf 925807))) (node (node (lf 117108525670547) (lf 981879282806915079) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 954857684640038952) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 981902374027870294) (lf 135804250415303) (lf 135804250415303)) (node (lf 991345) (lf 5534689831825006821388) (lf 991345) (lf 991345))) (node (node (lf 990878240020267148) (lf 1144050653250650123) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114292407) (lf 864785693971841068) (lf 17114292407) (lf 17114292407)) (node (lf 69825498701915) (lf 1130491476795719692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 972854491634925580) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 747682206847385626) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 12483166266) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 918836586081779770) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 1130514568956166192) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 14362001419) (lf 7305739406784581795878) (lf 647199)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (node (lf 7584096329) (lf 9150548940839411433544) (lf 7584096329) (lf 7584096329)) (node (lf 2056371) (lf 972865486348091400) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044239291965446) (lf 1116994970222805003) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388631) (lf 102262098051112) (lf 12282388631) (lf 12282388631)) (node (lf 66526963769431) (lf 8634112174264247173210) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 6272568601973985820684) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749213) (lf 139648446742556) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 9371954890327439704108) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 1130500273425743892) (lf 6510288929) (lf 6510288929)) (node (lf 3522861) (lf 7969714097152671875092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3506539) (lf 7305649331493499338784) (lf 13221798021)) (node (lf 58827831894059) (lf 117661166649416) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 9371954898024021098554) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941709) (lf 138004682096734) (lf 1941709) (lf 1941709))) (node (node (lf 3288473613) (lf 16643981323) (lf 7969822195638356869162) (lf 3288473613)) (node (lf 12886352016) (lf 810733702350274588) (lf 12886352016) (lf 12886352016)) (node (lf 14698602707) (lf 1117002666804641864) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 972868784883023880) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738707987) (lf 1144026463994478603) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023593) (lf 981901273039798312) (lf 66524816023593) (lf 66524816023593)) (node (lf 136903762026697) (lf 9371999954911015813216) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 6789122472035066576908) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079196) (lf 98967589650476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 42336097181763) (lf 8265060178308352278580) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859747) (lf 1130534358420930582) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 7453277320681902964756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3449251) (lf 6494001601647080685604) (lf 1138699)) (node (lf 26941055131661) (lf 117661971955796) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 8265060184905422045248) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324271) (lf 720657306387382280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 94560953106443) (lf 882806688343162936) (lf 10134659219)) (node (lf 31339638464533) (lf 8634112140179386712092) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 9150566961834990714964) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 891813885987192840) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 123152819290123) (lf 15944730714125) (lf 15944730714125)) (node (lf 172627285393450) (lf 123152819290152) (lf 172627285393450) (lf 172627285393450)) (node (lf 1126020867820241050) (lf 137999044263944) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3244315) (lf 7231889365801174908940) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 109963242962996) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 9371810780636921724982) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1130504672277626912) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 6125057705276382412822) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7305658333195195957270) (lf 90117)) (node (lf 10773096719422698307588) (lf 123157382692916) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7822338331541218279556) (lf 9150503894947532996662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012120989734) (lf 1130494776941264932) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1155211) (lf 3416479) (lf 7969741127546529169444) (lf 1155211)) (node (lf 1351104630041640972) (lf 14227996756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097464516) (lf 954868681635692608) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361574202983892762670) (lf 882786895388639240) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013723795) (lf 123154631229480) (lf 972878680890736696) (lf 12013723795)) (node (lf 101716973740197) (lf 9150638988642703196188) (lf 101716973740197) (lf 101716973740197)) (node (lf 972894631594852500) (lf 1035944470044786772) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056413) (lf 891820483057057800) (lf 2056413) (lf 2056413))) (node (node (lf 88521223397525) (lf 126451354222603) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824091) (lf 1144040757645852712) (lf 12550824091) (lf 12550824091)) (node (lf 14832853205) (lf 138000520839176) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 7305703363693911605260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335429) (lf 3473749) (lf 7231844337501482516506) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136351656640566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 9150639002936354357302) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 12482723851) (lf 972867685774458916) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1144019866925006912) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 720660604922314760) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 1053941278180196404) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 94565516541992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068102) (lf 9371954913417183887446) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 794689) (lf 6272559594774731063308) (lf 794689) (lf 794689))) (node (node (lf 6375612447) (lf 105563585773596) (lf 6375612447) (lf 6375612447)) (node (lf 139650863153310) (lf 9150503889449974857772) (lf 139650863153310) (lf 139650863153310)) (node (lf 69825364451359) (lf 1130504670935449612) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 7231817312605183361044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 7231952423892539605018) (lf 4630585349)) (node (lf 31339370061861) (lf 116561118134336) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564270277) (lf 8043744288718243676218) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962027) (lf 1130522266074546232) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 15033171979) (lf 7305793449980110340134) (lf 1302673)) (node (lf 62126769446953) (lf 837755296490520604) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473472877395984) (lf 9371927884122838220872) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023543) (lf 882795691481792520) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 1116998270033264704) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 105560632983592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 9150639022727563657306) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225552) (lf 13422362664) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 1053936878321745964) (lf 13356277955) (lf 13356277955)) (node (lf 15101296800) (lf 1130488178931875862) (lf 15101296800) (lf 15101296800)) (node (lf 3309873) (lf 7453223277486374420500) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3482023) (lf 7305676353091263610912) (lf 319495)) (node (lf 102815948431523) (lf 13422690376) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1053944574903140410) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 747674506507681800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 837755301926486044) (lf 7453313364872084783152) (lf 3288604689)) (node (lf 12282405043) (lf 7379562406379015110684) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 9150593979034708475980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783927) (lf 882798990016725000) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194837147) (lf 1008923973335646294) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511308769138242388008) (lf 1008923970718318632) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1117012018962530504) (lf 9150639029324633423974) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195157) (lf 6125057699778824273932) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 8265123228703135580212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15772442787) (lf 1130500273828397082) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 7969822183543728963604) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3244363) (lf 7969822184643240591382) (lf 286727)) (node (lf 99517413499013) (lf 136351522422836) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 963870383332311094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1130511269615927332) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 117656804573195) (lf 7231889378995314442276) (lf 1155085)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 981890279399964736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 81370168852488) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 9060614184) (lf 891820484667686980) (lf 7748434236364146507923)) (node (lf 101167217918116) (lf 9372062967922403770396) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232775721031) (lf 9371999948313946046548) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735135) (lf 972886377069330440) (lf 8523735135) (lf 8523735135))) (node (node (lf 88521223348365) (lf 1144040757645852683) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953542839) (lf 136347495825448) (lf 12953542839) (lf 12953542839)) (node (lf 15101305037) (lf 138002265882632) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 7453313345080875483148) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3277145) (lf 720660609083113498) (lf 1597575)) (node (lf 127005875298467) (lf 112162668904506) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 7896071256936496496698) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040009) (lf 1130512369530224682) (lf 2040009) (lf 2040009))) (node (node (lf 385041) (lf 12886040640) (lf 6789167522324991524902) (lf 385041)) (node (lf 7449468971) (lf 139653010145376) (lf 7449468971) (lf 7449468971)) (node (lf 130855776895174) (lf 8265096218100487585864) (lf 130855776895174) (lf 130855776895174)) (node (lf 1666396739890462770) (lf 84668703784968) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087049461892) (lf 1116991672963498036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 954863182198259752) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270018969750) (lf 1117010363386036310) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3219847) (lf 7305577262904345001996) (lf 3219847) (lf 3219847))) (node (node (lf 10805829787) (lf 117658213859356) (lf 10805829787) (lf 10805829787)) (node (lf 35737953509409) (lf 8265123224305089069100) (lf 35737953509409) (lf 35737953509409)) (node (lf 105785658228184424395685918) (lf 1130534357749841932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244331) (lf 8781343814799604269076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 882790195668746266) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 126456722931776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 58829174300739) (lf 9371909862027747311674) (lf 58829174300739) (lf 58829174300739)) (node (lf 9224444023324234498218) (lf 1130534361507938372) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1302663) (lf 15704580202) (lf 8781541983078813581350) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 1053928081825529884) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933443) (lf 9371954905720602493000) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 1071946878649925640) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1053952273296474184) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 1008916274136809512) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764553) (lf 9372063002007264231514) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178765) (lf 7231817308207136849932) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 14630469672) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 9372062976718496792620) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1130496975025029142) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7305658332095684329492) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1630343) (lf 3473779) (lf 7231952427191074488352) (lf 1630343)) (node (lf 837764100167843978) (lf 117661435084876) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634058123378647646346) (lf 1144016568390123578) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856897103) (lf 882782497342062600) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 7969876242132420296752) (lf 11879456909)) (node (lf 12550856883) (lf 900805694897848348) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 1117004865827897420) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372063017957162926262) (lf 882802288551657480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8043492070650799079562) (lf 1035947767908483083) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184565) (lf 1008926169741606952) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 1117021358502314090) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 1144013269855240244) (lf 13490495683) (lf 13490495683)) (node (lf 15906660517) (lf 1130514567479771162) (lf 15906660517) (lf 15906660517)) (node (lf 3522875) (lf 7969885233938512265236) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 882787996645490710) (lf 548875)) (node (lf 810742502000967812) (lf 109963377180726) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497987) (lf 9150566945342316298294) (lf 118210990497987) (lf 118210990497987)) (node (lf 16577781927) (lf 1130534359360454692) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 10470121500) (lf 7305703376888051138596) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 136353804124246) (lf 130304007577765) (lf 130304007577765)) (node (lf 647239) (lf 9371954901322555981888) (lf 647239) (lf 647239)) (node (lf 139654017663182) (lf 738672804676943880) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10182981046450943836164) (lf 900814488306286603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101167217803412) (lf 864785690750451752) (lf 101167217803412) (lf 101167217803412)) (node (lf 103367511432038939215151174) (lf 8265123247394833252438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040497) (lf 118753564753928) (lf 1040497) (lf 1040497))) (node (node (lf 720662262378037388) (lf 136347495825419) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341559) (lf 819749697698054188) (lf 17114341559) (lf 17114341559)) (node (lf 14832738461) (lf 1130484879725854732) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 7305793435686459179020) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3473755) (lf 6789149501329412243482) (lf 1335443)) (node (lf 126456052375686) (lf 123157785346106) (lf 126456052375686) (lf 126456052375686)) (node (lf 48933166964745) (lf 9371810782835944980538) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1130504673351368752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253959) (lf 14227767307) (lf 7969786164642314584102) (lf 253959)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510190665) (lf 8486466154184659615816) (lf 6510190665) (lf 6510190665)) (node (lf 2023603) (lf 828750296124751880) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 900822189384204346) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1008908577555300392) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1008926170815397978) (lf 48934106603593) (lf 48934106603593)) (node (lf 3285391) (lf 8781316788803793485836) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 128653330300956) (lf 1302683) (lf 1302683)) (node (lf 12953460897) (lf 8634085127377715462188) (lf 12953460897) (lf 12953460897)) (node (lf 53332690018337) (lf 1130493676355878932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 7231844334202947633172) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 6125057710773940551712) (lf 13221601413)) (node (lf 32438747504683) (lf 139650862661696) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385855918090) (lf 9371927876426256826426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941739) (lf 138002266046538) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 917515) (lf 7231916403891613597738) (lf 1187857)) (node (lf 12886352044) (lf 8043555121041219354652) (lf 12886352044) (lf 12886352044)) (node (lf 14698586323) (lf 1053952271484534856) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 882796790993436680) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 112159246647372) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542185) (lf 112157702848552) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903762043081) (lf 9371981940512506298464) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293453) (lf 6051252709085342334988) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454609) (lf 917544) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 7896107282434980642868) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 1130512368188047382) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 7453250299084138692628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 7969885240535582031904) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 13691125836) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996941) (lf 7896107289032050409536) (lf 5167996941) (lf 5167996941)) (node (lf 61030076833871) (lf 1071933684510195720) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 7305793459875714990136) (lf 1543675923)) (node (lf 12550824083) (lf 8486511165991677591580) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 963886876006727764) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130745) (lf 96763331870728) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 1144034160575987752) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 137998104625160) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 139649520484396) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 837769593765707830) (lf 117111747322053) (lf 117111747322053)) (node (lf 1613989) (lf 1130494776672829472) (lf 1613989) (lf 1613989)) (node (lf 3178821) (lf 6789095455934860443670) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 1071939182069006358) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 119858981978166) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023109831) (lf 9371954895824997842998) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 1130511269750145062) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 11543863340) (lf 7969822192339821985828) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 128657491050586) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1053947873438023744) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 882787994900283400) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283283) (lf 1116987273641295883) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 981879282806915112) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 9150566962934502342742) (lf 119311441649815) (lf 119311441649815)) (node (lf 991329) (lf 5682263784414951669772) (lf 991329) (lf 991329))) (node (node (lf 990879889489035404) (lf 1144050654123114616) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114292383) (lf 9150449846254446313516) (lf 17114292383) (lf 17114292383)) (node (lf 69825498701911) (lf 1130493675819008012) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 8781325800401094754324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3211615) (lf 6494019610548032061466) (lf 1089541)) (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973286921) (lf 9150503897146556252218) (lf 5973286921) (lf 5973286921)) (node (lf 131407546245347) (lf 138000521216048) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 647215) (lf 14362435670) (lf 7453313359374526644262) (lf 647215)) (node (lf 26941055115281) (lf 16643981424) (lf 26941055115281) (lf 26941055115281)) (node (lf 7583899665) (lf 9371909869724328706120) (lf 7583899665) (lf 7583899665)) (node (lf 1859795) (lf 747687700647411720) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1116994971498381370) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1035947768579670106) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 6493929530858903093260) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293661) (lf 11543085096) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 8634112148975479734316) (lf 4765294659) (lf 4765294659)) (node (lf 794657) (lf 1130504671472320532) (lf 794657) (lf 794657)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 882795696851353733) (lf 3539307) (lf 7969732118148251156512) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 119860189937736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 8634112156672061128762) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941677) (lf 666609712007053320) (lf 1941677) (lf 1941677))) (node (node (lf 139277) (lf 16644137080) (lf 8781478934883053535274) (lf 139277)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1144024264971518024) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 91265773649928) (lf 16712130775) (lf 16712130775))) (node (node (lf 85231410240267290920763402) (lf 1035944469373550603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11511056563710617616424) (lf 1053958868151468072) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 136904298930377) (lf 1117015860944175200) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 7231844329804901122060) (lf 3244303) (lf 3244303))) (node (node (lf 8265006124671624773776) (lf 100067101294636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734143692867) (lf 918833287546896436) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 1130491477735243802) (lf 15772475619) (lf 15772475619)) (node (lf 3178809) (lf 7969786154746709934100) (lf 3178809) (lf 3178809)))) (node (node (node (lf 106507) (lf 3473785) (lf 6789149506826970382372) (lf 106507)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 918839884616663104) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567834702) (lf 738671705165299720) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403094675) (lf 109960491499560) (lf 8781532985775163473976) (lf 10403094675)) (node (lf 1387139475112869924) (lf 1035913683719208988) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 1008922872280514644) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 909828284765110280) (lf 2056427) (lf 2056427))) (node (node (lf 18143888187405) (lf 123154631360608) (lf 18143888187405) (lf 18143888187405)) (node (lf 172627285393434) (lf 1117015860944044072) (lf 172627285393434) (lf 172627285393434)) (node (lf 1126020867820175514) (lf 137999446966280) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3277083) (lf 7305676342096147333132) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 112162266251316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495621) (lf 7896107283534492270646) (lf 13490495621) (lf 13490495621)) (node (lf 61029808136231) (lf 1130512368859136032) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 6272631657866327261206) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 6494019608349008805910) (lf 155653)) (node (lf 10773132748219717271556) (lf 126455917625396) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 954863184077553718) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 1130496975964553252) (lf 16040911075) (lf 16040911075))) (node (node (lf 1269899) (lf 3383707) (lf 747687704405524516) (lf 1269899)) (node (lf 97318390292645) (lf 136353669906516) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 8043744292016778559552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773485287) (lf 891794094777597960) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 126450682626059) (lf 8781623057767711047736) (lf 14161207443)) (node (lf 101716973740181) (lf 9371999917527620468764) (lf 101716973740181) (lf 101716973740181)) (node (lf 990909030104334484) (lf 9371981933915436531796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941725) (lf 909834881834975240) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 126453166243942) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550758555) (lf 128650377510952) (lf 12550758555) (lf 12550758555)) (node (lf 14832853197) (lf 138001057775624) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 7453277316283856453644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 3490133) (lf 7305631313796454940698) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 139650191573046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 1116992771199991862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040039) (lf 1130500274902138922) (lf 2040039) (lf 2040039))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 8781623046772594769956) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 9372062987713613070400) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 828746997589819400) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 98963563118603) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512781245968597014) (lf 1116987273641295912) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 972895731106496662) (lf 1035945569556414550) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 139650863120542) (lf 8265096202707324796972) (lf 139650863120542) (lf 139650863120542)) (node (lf 105785658228184424664186958) (lf 1130512367516958732) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3457321) (lf 7305604288900155785236) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 7969822186842263846938) (lf 1409392645)) (node (lf 26940786647049) (lf 117660629778496) (lf 26940786647049) (lf 26940786647049)) (node (lf 118760746303684) (lf 8265105217603160948794) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407411765419) (lf 138001058086968) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 15033524320) (lf 7969876236634862157862) (lf 1695889)) (node (lf 62125695639569) (lf 918820090991149084) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 8634085142770878251080) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 891802890870751240) (lf 8523817079) (lf 8523817079))) (node (node (lf 963870385950048390) (lf 918844284475113544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 1116998268757737512) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 9371999951612480929882) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207516209168) (lf 13690830888) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13624713411) (lf 9371999926323713490988) (lf 13624713411) (lf 13624713411)) (node (lf 15101264032) (lf 1130491477466808342) (lf 15101264032) (lf 15101264032)) (node (lf 3375413) (lf 7969732111551181389844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3359091) (lf 7969759139746015428640) (lf 581639)) (node (lf 129204227498147) (lf 136352864600136) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 9150639005135377612858) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 765688905285599240) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 270353) (lf 864776899690758172) (lf 7969822198936891752496) (lf 270353)) (node (lf 12550840499) (lf 8043645193033766928412) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1035940071998275660) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 891806189405683720) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407060603027) (lf 1035945568885194763) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 1053959967663112232) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454570696) (lf 1117019159479058534) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227925) (lf 6789140486433576091660) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 11953868503918561476612) (lf 981883682330198068) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1941731) (lf 1130504671874973722) (lf 1941731) (lf 1941731)) (node (lf 3440955) (lf 828743701605318676) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3260747) (lf 828744801116946454) (lf 548871)) (node (lf 12148121765) (lf 139650057355316) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768226848774) (lf 9150548930943806783542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 1130512369127571492) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 123154362793995) (lf 7969759141945038684196) (lf 42334217805837)) (node (lf 130303739125925) (lf 126458199326806) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097415308) (lf 9150566950839874437184) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144045712696983758) (lf 1071938082556772360) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 9329049640) (lf 7969903274725300846660) (lf 1220629)) (node (lf 101167217918100) (lf 810742494416699432) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232775720983) (lf 1117009263874408532) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783983) (lf 108857959956488) (lf 17114783983) (lf 17114783983))) (node (node (lf 121506840682645) (lf 128652189499498) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953542815) (lf 139646433361960) (lf 12953542815) (lf 12953542815)) (node (lf 15101304989) (lf 138003205521416) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 7969822179145682452492) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3359067) (lf 6125057707475405668378) (lf 1204363)) (node (lf 100066766635142) (lf 116560715481146) (lf 100066766635142) (lf 100066766635142)) (node (lf 40136939708425) (lf 8486367067296275890234) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644882632) (lf 1130514568553513002) (lf 16644882632) (lf 16644882632))) (node (node (lf 647185) (lf 13422878792) (lf 6789194543922755797030) (lf 647185)) (node (lf 7449468967) (lf 128658296356966) (lf 7449468967) (lf 7449468967)) (node (lf 6510207049) (lf 954873079682203720) (lf 6510207049) (lf 6510207049)) (node (lf 2056439) (lf 738678302235164680) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 100064618741814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639143) (lf 1053942375476805672) (lf 12416639143) (lf 12416639143)) (node (lf 1108003719927611542) (lf 1144031961552912470) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 119857237147676) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 8634058105779951190060) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 1130485979774369812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 6051252713483388846100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 891797394923503642) (lf 4630683653)) (node (lf 10920724715757726105608) (lf 128655746220096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 58829979607107) (lf 8265123232001670463546) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444023324234301610) (lf 1130514570432561222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695879) (lf 15704342539) (lf 972868785286086694) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 85769423487004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107619411) (lf 8634112164368642523208) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 765703198936973320) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 963882479503720524) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 109958679560232) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043093) (lf 8634112177562782056544) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 15033172008) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 819754095744565300) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 1130500273559961622) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 7969741118750436147220) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926016521) (lf 3506547) (lf 7305739403486046912544) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 123158993305676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478159274122) (lf 9372062984415078187066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 891789696731021320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879587985) (lf 1035913683047514123) (lf 7969885249331675054128) (lf 11879587985)) (node (lf 12282388643) (lf 954848890426392604) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1144026463994773580) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 891809487940616200) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539944263818) (lf 119854284357643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105565532897460) (lf 1053962166686400552) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224275530) (lf 1144042956669190250) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 128654404042796) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9372062981116543303732) (lf 117111747289283) (lf 117111747289283)) (node (lf 15235326117) (lf 137999044821018) (lf 15235326117) (lf 15235326117)) (node (lf 3350935) (lf 891794096388620308) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 7453376400973216923670) (lf 286739)) (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8634085132875273601078) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 1130496976098770982) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 1105960) (lf 7969786163542802956324) (lf 95118293082253)) (node (lf 130304007577741) (lf 139652339056726) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 8634112159970596012096) (lf 778319) (lf 778319)) (node (lf 139654017630414) (lf 747680004065902600) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10182981059645083369476) (lf 900814492802809900) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 900814488306286632) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8486484176279750525014) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040481) (lf 1071975465952673800) (lf 1040481) (lf 1040481))) (node (node (lf 990879889489084564) (lf 136348770959472) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114341535) (lf 7822284272944942678060) (lf 17114341535) (lf 17114341535)) (node (lf 8265136760400524181660) (lf 1130485979237498892) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7231871359099246788634) (lf 1597587)) (node (lf 1035927981061849222) (lf 126456320278586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 7896107285733515526202) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545429098538) (lf 1130511270421233712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385031) (lf 14228217940) (lf 8781442903887011250214) (lf 385031)) (node (lf 62125695688745) (lf 15704391786) (lf 62125695688745) (lf 62125695688745)) (node (lf 7583932489) (lf 8634040106774604464200) (lf 7583932489) (lf 7583932489)) (node (lf 2056419) (lf 882793492458504200) (lf 2056419) (lf 2056419))) (node (node (lf 10256632915856606773254) (lf 918836583665713163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 1035930175722176552) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 9150593986731289870426) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 5682272791614206427148) (lf 3293443) (lf 3293443))) (node (node (lf 1302679) (lf 10469900316) (lf 1302679) (lf 1302679)) (node (lf 106115288670369) (lf 1008900882047959084) (lf 106115288670369) (lf 106115288670369)) (node (lf 794719) (lf 1130494775867523092) (lf 794719) (lf 794719)) (node (lf 3440941) (lf 7305631310497920057364) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 6493992592248802672672) (lf 11074183301)) (node (lf 58827026571307) (lf 112163608428616) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 1008908578629353530) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 1130534361910591562) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 1138800) (lf 7305703380186586021930) (lf 1140957193)) (node (lf 11879678096) (lf 8264916049926136627228) (lf 11879678096) (lf 11879678096)) (node (lf 14295916739) (lf 9150639012831959007304) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 891803990382395400) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029859659795) (lf 112157702848523) (lf 50029859659795) (lf 50029859659795)) (node (lf 66524816023605) (lf 1117004865827602472) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622493385) (lf 1053965465624068192) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326221) (lf 6125039685380314759180) (lf 3326221) (lf 3326221))) (node (node (lf 864779649745649808) (lf 16643981352) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 8265042163909842763828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925347) (lf 1130514567211335702) (lf 1925347) (lf 1925347)) (node (lf 3424567) (lf 8781415872393642328084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 972865486751203360) (lf 9740205152082650513412)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 675621309442588680) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 7453367412465659838520) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1008892085954936860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 1071953475719790600) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888236565) (lf 123152819290119) (lf 18143888236565) (lf 18143888236565)) (node (lf 136352328261812) (lf 1035951066443415592) (lf 136352328261812) (lf 136352328261812)) (node (lf 120410684874907) (lf 137998641561608) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7969741114352389636108) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 100067638165556) (lf 15235080355) (lf 15235080355)) (node (lf 13758963909) (lf 9150422830154240180278) (lf 13758963909) (lf 13758963909)) (node (lf 15906414757) (lf 1130496975696117792) (lf 15906414757) (lf 15906414757)) (node (lf 3195205) (lf 7305631311597431685142) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 6051252716781923729434) (lf 1106053)) (node (lf 56628540153895) (lf 123157516910646) (lf 56628540153895) (lf 56628540153895)) (node (lf 7896134315035445444742) (lf 1035927977370370102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941351) (lf 1130512369261789222) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 12080734260) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 14630649946) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 9150639008433912496192) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 891795194289242120) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 1116987274916986924) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437233557518980268054) (lf 1008900880973791272) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 991297) (lf 5903624713299868942348) (lf 991297) (lf 991297))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 17114259615) (lf 9371810775139363586092) (lf 17114259615) (lf 17114259615)) (node (lf 53332690001951) (lf 1130494775330652172) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3244383) (lf 8781415875692177211418) (lf 872488965)) (node (lf 31339370061863) (lf 139650460008506) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125765) (lf 8486457139288823463994) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407546245323) (lf 1130534360165761072) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 7969822193439333613606) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 17046683760) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396644405983100600336) (lf 8265123239698251857992) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1859763) (lf 765702099425329160) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 918839882200645643) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282290327) (lf 1144016568389681192) (lf 12282290327) (lf 12282290327)) (node (lf 53332287332425) (lf 9150621008329054142554) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 12080021544) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 1035922479812231212) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 1130514567077117972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 6493992585651732906004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3285391) (lf 6494001599448057430048) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 123158724870216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 1035930176393625658) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 693631310173929480) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 17046757502) (lf 7305793452179133595690) (lf 2214731785)) (node (lf 3691421747) (lf 819740901605031964) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 954875278705459276) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 1071947978161569800) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 116555749425163) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94300641436780481776877608) (lf 116555749425192) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9150593986187843240136) (lf 1144037459111051360) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260687) (lf 7305631306099873546252) (lf 3260687) (lf 3260687))) (node (node (lf 1008911880453079184) (lf 102266124582956) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 9150503893848021368884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3227961) (lf 7231952420594004721684) (lf 3227961) (lf 3227961)))) (node (node (node (lf 221195) (lf 3539321) (lf 7231871364596804927524) (lf 221195)) (node (lf 26941055082509) (lf 123159530176596) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150503900445091135552) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 747678904554258440) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 112159246352424) (lf 7969885253729721565240) (lf 12013707411)) (node (lf 1387139475112869908) (lf 9150620974244193681436) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056411) (lf 972878680487821320) (lf 2056411) (lf 2056411))) (node (node (lf 1279039888305635340) (lf 1117015861950873696) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 172627285327898) (lf 1053968763756265512) (lf 172627285327898) (lf 172627285327898)) (node (lf 9224362949183415074970) (lf 137999715434504) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 7453250294686092181516) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 900819988549009462) (lf 14295867589) (lf 14295867589)) (node (lf 13208400242012121219142) (lf 1130514567882424352) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 6493992586751244533782) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7305703369191469744150) (lf 286725)) (node (lf 11611185315) (lf 128654940913716) (lf 11611185315) (lf 11611185315)) (node (lf 56630687899719) (lf 8043744286519220420662) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 1130500274499485732) (lf 15504007367) (lf 15504007367))) (node (node (lf 1400971) (lf 9060024331) (lf 8781397866791225835556) (lf 1400971)) (node (lf 97318390292621) (lf 139652204838996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 963875880890449984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411994831) (lf 909808493555515400) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 126453166161960) (lf 1071957873766678584) (lf 12013756563)) (node (lf 99517816152213) (lf 1116978477548830748) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573102740) (lf 1053958868554301524) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16779149532) (lf 972885277557686280) (lf 16779149532) (lf 16779149532))) (node (node (lf 86322065875085) (lf 1117019159478976523) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1117021358502264872) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 138001863180296) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 7969786150348663422988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3539285) (lf 7453205266386399789082) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 105565599039546) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 1144014369366868022) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 1130504672948715562) (lf 1892553) (lf 1892553))) (node (node (lf 7527046286980775231620) (lf 12886007872) (lf 1071946878650400804) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 15033303136) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 918844282663174216) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 882790193923571720) (lf 811059) (lf 811059))) (node (node (lf 954848892909928580) (lf 98965375549492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639155) (lf 1144008871808172072) (lf 12416639155) (lf 12416639155)) (node (lf 1108004270019068054) (lf 9150621006130030886998) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 139650460467358) (lf 954857686519414828) (lf 139650460467358) (lf 139650460467358)) (node (lf 105784551419033653416149022) (lf 1130514566540247052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7453178241490100633620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 828747000140202010) (lf 2483134469)) (node (lf 31338833158153) (lf 119859653066816) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 8634040099078023069754) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 1130534360702631992) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 15436144742) (lf 7969885243834116915238) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 981870486713860124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 1008916275210747976) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 972867685371379720) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870386419851398) (lf 981894679258415176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558581) (lf 1144019866924613672) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498056) (lf 1117012562409291866) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449))) (node (node (lf 106113677910173) (lf 14227767336) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1116987273641852972) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 1130493676490096662) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391797) (lf 6494001592850987663380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3391859) (lf 7305703374689027883040) (lf 1237127)) (node (lf 129205167038635) (lf 139651399532616) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 9371999934020294885434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929839) (lf 792710503452475400) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 401425) (lf 900805696709787676) (lf 8781478938181588418608) (lf 401425)) (node (lf 12148170915) (lf 864776897878818844) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 972870983906312200) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 117656804786262) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 117655261069352) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454554312) (lf 1144040757645934694) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277077) (lf 7231862344203410636812) (lf 3277077) (lf 3277077))) (node (node (lf 2886000675) (lf 117659287601196) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918762827780) (lf 1008905280094470196) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1859781) (lf 1130511268944838682) (lf 1859781) (lf 1859781)) (node (lf 3473723) (lf 7305793440084505690132) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 8781478923887937257494) (lf 155659)) (node (lf 11611185285) (lf 102266795671606) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 8634058111277509328950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1130514568150859812) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 10470088732) (lf 6789194542823244169252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 128657222615126) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1008911877164236864) (lf 1695823) (lf 1695823)) (node (lf 139654017663206) (lf 693636807732150280) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801187861) (lf 136348770959400) (lf 972886377472131142) (lf 46732801187861)) (node (lf 828761849185206420) (lf 819749693805658152) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106488855) (lf 1144030862041284692) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204511772910) (lf 1071965570347876360) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 121506840682637) (lf 1117021358502264843) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341563) (lf 810742498443296812) (lf 17114341563) (lf 17114341563)) (node (lf 14832804045) (lf 16845094920) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 828739303558807564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3391835) (lf 7231862351899992031258) (lf 1335435)) (node (lf 126455045701766) (lf 117660227125306) (lf 126455045701766) (lf 126455045701766)) (node (lf 5973286983) (lf 864793390553235514) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 138000118562858) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 13422911560) (lf 7305703377987562766374) (lf 253963)) (node (lf 1450033) (lf 15435956326) (lf 1450033) (lf 1450033)) (node (lf 7583948873) (lf 8043744296414825070664) (lf 7583948873) (lf 7583948873)) (node (lf 2023651) (lf 747685501624123400) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248516) (lf 100064887177270) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639127) (lf 100063074762792) (lf 12416639127) (lf 12416639127)) (node (lf 1777753) (lf 9372062999808240975958) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 123155772080156) (lf 1319071) (lf 1319071)) (node (lf 12953526449) (lf 981879284283686956) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1130488178797658132) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 6125039689778361270292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3539303) (lf 972862188216320026) (lf 10000375941)) (node (lf 10920724719606218129416) (lf 12885819456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 99739700883462732043010058) (lf 8634058113476532584506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224435015574619766954) (lf 138001997611078) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695903) (lf 15704612970) (lf 8781623047872106397734) (lf 1695903)) (node (lf 106114751766673) (lf 1116978477548240924) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 1035937872975020104) (lf 5839151171) (lf 5839151171)) (node (lf 8523800631) (lf 792724797103849480) (lf 8523800631) (lf 8523800631))) (node (node (lf 32437539397651) (lf 1035940071326973963) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023607) (lf 1008918473160097832) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 1035951067114553440) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 123705863938193) (lf 15435874344) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 837768494254080052) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 1130504671606538262) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 6494019607249497178132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061023700435124228) (lf 3539315) (lf 7453313356075991760928) (lf 9740061023700435124228)) (node (lf 1053944578930204810) (lf 126457528238156) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 909804095508938760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96767761850508) (lf 1053928084040663068) (lf 891809489551409200) (lf 96767761850508)) (node (lf 12282388627) (lf 963856089681149980) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 9372062994310682837068) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1693419988264353848) (lf 909823886718533640) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8043618171440365453450) (lf 1117012562409111563) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780468) (lf 119854284357672) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275482) (lf 9372063010803357253738) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 6272640659568023879692) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 11543642156) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 7822257256844736544822) (lf 13758931139) (lf 13758931139)) (node (lf 1941701) (lf 1130534358689366042) (lf 1941701) (lf 1941701)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 7969885235038023893014) (lf 548883)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023060679) (lf 1008906379606097974) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 1130500274633703462) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 327691) (lf 792723700679311396) (lf 112710479126669)) (node (lf 130303739076749) (lf 123159932829786) (lf 130303739076749) (lf 130303739076749)) (node (lf 909391) (lf 1035933474928508992) (lf 909391) (lf 909391)) (node (lf 1144045712696983758) (lf 792716001010696200) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516339626131) (lf 918828887084204043) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 918828887084204072) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 8634058128869695373398) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040449) (lf 130849266450440) (lf 1040449) (lf 1040449))) (node (node (lf 990879889489084556) (lf 139646433361931) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12550856863) (lf 8486367059599694495788) (lf 12550856863) (lf 12550856863)) (node (lf 53332690034775) (lf 1130488178260787212) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326245) (lf 7969885229540465754124) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597603) (lf 3539291) (lf 7969741122048971030554) (lf 1597603)) (node (lf 26940786663461) (lf 128655343566906) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899512329) (lf 900822187572265018) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545428901930) (lf 1130512369932877872) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 14362402902) (lf 7231952430489609371686) (lf 385055)) (node (lf 62126769446959) (lf 136355146301546) (lf 62126769446959) (lf 62126769446959)) (node (lf 7584096333) (lf 963880278936961096) (lf 7584096333) (lf 7584096333)) (node (lf 2056403) (lf 891800691847462920) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 1053944576715079738) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388647) (lf 1053944574500093992) (lf 12282388647) (lf 12282388647)) (node (lf 53332287348809) (lf 9371954915616207143002) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 9150593961442522431532) (lf 106115221553312) (lf 106115221553312)) (node (lf 6510338081) (lf 1130496974890811412) (lf 6510338081) (lf 6510338081)) (node (lf 3457325) (lf 7453205263087864905748) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 6789140497428692369440) (lf 13221666949)) (node (lf 58827831877675) (lf 116561655005256) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 9150593969139103825978) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726061) (lf 1130534362850115672) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 16644104312) (lf 7969786166841337839658) (lf 2214731789)) (node (lf 105564995944592) (lf 774704905331245084) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 9371999941716876279880) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 909818389160312840) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119913) (lf 963886874261880872) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930389) (lf 9150639026026098540640) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 6272613637970259607564) (lf 3162383) (lf 3162383))) (node (node (lf 1008894837821505680) (lf 17046683688) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 900818889037381684) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 137998776385558) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 6789194534027151147028) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 6272640672762163413028) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 139651667968076) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 900825486107148352) (lf 5167947789) (lf 5167947789)) (node (lf 69826438324303) (lf 693635708220506120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812127763) (lf 94560953106439) (lf 7969876246530466807864) (lf 1812127763)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 981901274516242516) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708208312) (lf 882806686598234120) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888236557) (lf 123154362925152) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1053965465221333032) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241098) (lf 137998775795720) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195163) (lf 747674510265991180) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 105565196386356) (lf 12013887651) (lf 12013887651)) (node (lf 14295834821) (lf 864791191529979958) (lf 14295834821) (lf 14295834821)) (node (lf 129757540286628) (lf 1130500274231050272) (lf 129757540286628) (lf 129757540286628)) (node (lf 3227973) (lf 720658410059857942) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 6125039693076896153626) (lf 1138821)) (node (lf 56628540203047) (lf 128655075131446) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9150620988537844842550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 12214919222) (lf 7969885242734605287460) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 136354072559706) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 9371999937318829768768) (lf 6375989319) (lf 6375989319)) (node (lf 925745) (lf 972859988789870600) (lf 925745) (lf 925745))) (node (node (lf 117108525670533) (lf 918833289358835764) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512781245968695334) (lf 1035922479140667432) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 118211661586583) (lf 1008923971792142422) (lf 118211661586583) (lf 118211661586583)) (node (lf 925793) (lf 6051198665889813790732) (lf 925793) (lf 925793))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 105565600006302) (lf 7896107278036934131756) (lf 105565600006302) (lf 105565600006302)) (node (lf 69825498701855) (lf 1130496974353940492) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 7305703371390492999706) (lf 1409359877)) (node (lf 26940786663433) (lf 109964048269376) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 8634031091878768312378) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245291) (lf 1130512370469748792) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 14630871130) (lf 828753597209968678) (lf 1187979)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716463577138528272) (lf 8634058121173113978952) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1728691) (lf 792723697592205320) (lf 1728691) (lf 1728691))) (node (node (lf 118209782210711) (lf 105562176880704) (lf 118209782210711) (lf 118209782210711)) (node (lf 16577388711) (lf 900825483422728232) (lf 16577388711) (lf 16577388711)) (node (lf 66526963769429) (lf 9371981937213971415130) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 7305586270103599759372) (lf 3178761) (lf 3178761))) (node (node (lf 10625756950164884652048) (lf 12214255656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 9150620983040286703660) (lf 5033746499) (lf 5033746499)) (node (lf 15101296856) (lf 137998642167828) (lf 15101296856) (lf 15101296856)) (node (lf 3244337) (lf 6789140490831622602772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 73735) (lf 3309935) (lf 6789149504627947126816) (lf 73735)) (node (lf 90068884532267570048622602) (lf 126457259802696) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416439491) (lf 9150620990736868098106) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 720652908340805640) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 17046683659) (lf 7231952435987167510576) (lf 3288473609)) (node (lf 3959857203) (lf 9150404801462079504412) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8486511192379956658252) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 792726996127137800) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957988797898440714) (lf 1117009263874179083) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11511308769138242404404) (lf 1117009263874179112) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1008925627905638600) (lf 9372063005305799114848) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293455) (lf 7453205258689818394636) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453062800) (lf 105564659515436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734143692805) (lf 954862084565925940) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3277113) (lf 7305739396888977145876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 352267) (lf 3187075) (lf 7305658340891777351716) (lf 352267)) (node (lf 1351106279510458404) (lf 126458065109076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 8486457142587358347328) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567638062) (lf 792714901499052040) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 112155286634507) (lf 891813887597920312) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9371981903129110954012) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990910679573217476) (lf 9371954912317672259668) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056379) (lf 101161378447368) (lf 2056379) (lf 2056379))) (node (node (lf 1279038238836817932) (lf 1117015862219309152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 126451354222632) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 137999849668616) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 7969759128750899150860) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931077) (lf 8265060179407863906358) (lf 13758931077) (lf 13758931077)) (node (lf 13208400242012121219110) (lf 137999447474208) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 6494001593950499291158) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p40324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c0408e23054a08fc8db415fa3ae38c45e5825323f638f413c8dab01d2475c718825323f638f45e582791b56020c13b8e1300a2027c0c28def02e6057a471d1b91cb1057e4718bcb23ae38c412991fb1c7a09e46d5808304ee384c028809f01460a8c03f815f240639542b58e58a40711bc37e86fb22c611f47288e4b077610a49018e58a40f21fc3fd5203892601940d380bd0eae1d6c393872f10221ffc25e85970811057e71e82791b56062c6e080f5054601fc37e86fb02be39548b18e5100ca124c72c81a714630574406c0bd0eee1cce440875882bf38f413c8dab0316370407a846f00fe1bf437d849114622034399877b02be095c54d4a3180fe1bfc37e845304ae28c2006c15d0eee1dec39587330eb2203405e800d089d238e12988e323f706bc37f86f9237b0ecc1d148e381ce38f2129cbcb23ae38c470091c911c6030c0da81b31cb237646f791b9237a039412951ed8ef62174406425381ee018403f86ff0dfa1bec37c91d3017a094c12a8c6702b6313c3ba85990e4e478e3c281bea3a703dc03091eca34f01fc15183ab01c6480a471ce0123c61bfc37c88e323f6466a477d1d30ebd238e8eb8e3123c647dc8d3833d1c460aa40f38063062a38048e48e470dfe1be447180d307460ea40de87851b221c9c12087990441238e8eb8e311796238c8f191f7234e0cf471182a900c638048e491f300fe47f490248e38e061bfc37d8083010a065c477825711c5481637f86f9074603441d4848f240706f4900c0bd23ff46fc3c251fd81ca38028d3d1e323ee0c5470091c90dfe1be46ec806107460ea41db91a7026a1da4393878523f606f406982d4a3f705cc8fc8def237a05dc0758daaa3f31bfc37e816d810a05b28ded1bd02ee020c6d551f78dfe47d637c83a6a3e71ae4356806700d20d0c8da51e38dfe1be48f891e31c7a0ebc1d180c305a147c637f86f9035e0ec41d151e3a3ae38c45e582771c2609e46d5805101060a8c37f86fd1c0247246c891eb02e6027c06191b302da0c54197832d1bde376471180f703ce478a8f5c05f01c64724151807f23d606d40d98e591bb237bc8dc91ef81ee02f48f6c7570eb21d6c393872b0e5e1e143bb876d037e05742cb8136a3d70a8c03f86ff0df20e9c1d1832d075212bc71151e98366467a8f3c0f9028112be11f80e32392018c0de87850f121e2c393872f0e661d5c3a187c1017a01dc25782cca3cb018c11087990e4e1cfc06f91c923c6001403751e380c608fc09a822123c31dbc42e879ea3bf037c8eec13500de476e3b491d990fe1cfa3b1c8810ec5475e37f86fb23ab021c13751a781e203dc8d351d38442474639b87a090a7220c42951cf865e05028e6c7a1017a1cdc3af51c58dfe1bf48e251cb8dfe1be419783b1074147260ce86ff0dfa067c0d08def1bb2471e04291c4816702dc05991b183ce08825e5cbcb236a46c28e2c10102e1470e16391c1817a1eec8dfc87f0ead46de37e86fb01ce0b1c3dd87270eae02f42488493236d46f60b9817502ee37046d591bb809e027a8dcc6fd0df6127c24d91b79ca2458c72a51b58dfe1be406583a6a3632f2c37f86f9074236444dd91b11c8e0ebc71e823f048a388c8d68e12a3671bfc37c80c3074d46c612382411c26388c8d7c069235b07a411651ab836a050272bc23f13752f2e6c88bcb1cae1be437a86251c8e46ac5918713164d46ae12082471c46384c8d2c06903d208ba8cdc3b70745395e5e5919b234a1ab437b8625065e278472b842f086a3944725806b0786465a8d4c025006e084a5e5d19b178e466c37c87131795469e8cf8deea34b1be431591a397961c4c5e351a18e061adc1fb84fea33f1bfc37e919d810a05c28cdc6f923331c4438c8bc8a32f1adc35685270841465606783a2a3270fcc3ecc58f09fd1cf639e87d8a307460c3f051918a9a1bda8c7c1f303ea1b028b9c59322e5463643a918b91061f1a289c6d1080e144a8c4c2e30619461e36e83690ded46160f780388fa322143e85183910a1f128c0c4c909d545fe16e821d063d21a643486aa904321e4410482d905a22143bf517d906a21143f4517b910a20b28bcc1d10b8d45de2c681968f9321e43e4517583f209b28b9c1cd012e065a8b8c58f0cb20ff4241516f8a6645b626384e8a2d7008401a8402a2d30e248b3c08703d609b28b2c1af03ad44be1e5912ea2c7022425283cb08d9458607c8124a2bf181c360515d8592456e3cc887f0f750e2637f8388a2b31be43835157818a033c0eb4001801200140008493085e143c204813722ab20048a9c85d0edd454620f914f8c0e1844360514d85ca0c2a8a5c0c9019a00e20f7c1ed03de1b02292c6e50a4a01ac252841ea29301ac252841ca28f0c2409251458dea159a8a1c0ff09c545062c58488a27f1abc35d8526a27b1244260483990fe20e289dc0f9024d077e2c5848c83b3077c06181d8a273197438351378dae1bda89ac0ed076a0b62899c4bd0ff644c643f8810a25f022425284648a5714ac3588524a25b362c2b58d8ea257136c26e86bf061644a610882090071449e2c98706a24b07c413551238cba44862c58706a23f11242b8511d8c3e08d288dc10902d5446688c8cfb0a6a347a88cc5390a7e33ca88bc4d509ae00e211ac1f104690d3e1a78359165d445610e834d0495444e25a84b919c5) (ReplayFast.packedGroup 6 0x9743d4872b0eb202f40718ddb0ad637fa006ce071bba37c47088e0f01ee038c006521b8dfe1be41d3832d242e381c70482491af9485e90b8d83048e38ca90bc245048636128e4c70102be0a6c37f86f91c160e9c196833d1b9e37341218dc69c1700cc8f480370dfa1bec06781b508da37346e38dc31baa375c13b86310ad62eb2518ca311b951cee01187010106057c14d814d0dfe1be435c873b065a0cf4115830b1232382c58f8e051b96389c8cd80a3013e11bc8e480cf07460edc0c58db705f226f28cdc6ff0df2030c074919aa393020c01b86fd0df611b401991e902be37840d2802300d2027c0688173035e28c2705c6fb0df22df45c4866917092cb67058d7d085a383258fc6ff0df2095c59e86711669246637d86f916422c9c3388b1e8e7700cc8f4803700461c04041815f0536085437f86fd0df61be41d091b3074e0ea4051809f019e06740da81af08de05cc23683b7068a1cec6e68dcb1b8a375c6e38dc31baa0a9c03f80e3094615ac13b891923851cee380829b0df601845188b330c621cec5964b33855601fc71c8e0f1bfa394c13b80e30946470a39dc6ff0dfa1bec37c863116422cdc5b68b8905c21b3c18f87d30e761f8c1bd856b1c2209dc71d4a319bea38946f08e2f1c5a038c153807d01ee0036251856b0019057e37f86fb2391053638086ff0df6057c5188083029a094c599829b239307c41394b3384a601a451880830dfe1bf437d86f9242e2ccc1d380cf036608b472c8def006e11b472a856b16de1c4c5b94b33862a094c19e8dd900c247ec70091c9243604d43b6872f0eb6485c0af8a31050e38c403f87030dfe1bec0728e590b8646e42db80bd16ee0964599521b81e203dc8f48deea42f053412991fd1c8e384c1238d90a3fb1bfc37c83af065a0e82129c14d1c26388c129823b1b21094e0a68e131c46078c031815f04ea1bfc37c8253015202dc0ce91c91c0247ec71e83a70746456e18a83a92419238e8ad82c684a705347098e2303c6018c518808304a6057c37f86f911c638f41438e3100fe0aa48fe9217074e0e8c18a83af04421e7443891f30eb6034424780bca42f057c51882871c620aa403f80630dfe1be40da8e591bb246e405e875b0e5e1e748d88315062e0e841d78e46a3fb238c71e91fb23f9238e0a68e131c46078c518808302be09d438086ff0df60abc14d8273006647a46f7807d11c6039c8ecc2a500c61bfc37c80bd23861d6c1d4872f07421e7418a8220829b28c40af82750dfe1be414582911c6238f403f82a3029a06740da81af1cb2376470091b900c2038c05e875b0e5e1e748ec8e23242e470c8d892198752485618a83a0a3b305340ce8a3102be0a2c718807f052238f41518e59237206d46ec8061035e380407180bd0eb61cbc3b681b31bde03dc06581e9236f08b4560c31502690536518815f052238f41458e31054601fc13a86ff0df22b040b991f91bde48540a683a707460cf41d48dd900c206948db414d958205cc129814d23b238048f2c3b103a94766518815f052238f46c8828b1c62388c0319215054601fc13a86ff0df247248f283a1075246da0a6cd911c46053470091e523ed05367238a3102be0a4471e8d91051638c471181e700c64854560825304ea05326e0d1d90f31053606f817323f237bc151807f03aa37041d487270f4e096c0a688e323854856518815f052238f490a8e23242f08fc6c852159462057c1488e3d00d207a4116832d1c8e09246c85213834a04d2560c6ff0df20e8c5188ac11c0248446f791f7062a057c1488e3d1b22037c02f828b1c620a8c03f808304a609d41d483b11c8e47cc1248dc101a21c9c2478799238646c40d28e23067a3762908c18523f1370612480df00be1cfc3dd82c7075207540c58dc1241f00fc03751e59462057c1488e3d047e0a2c71881e700c6038c1518275062a08848f287991bb21c9c19787bb1c8e0eac163520d858e456c11051eb90fe1e62560c1b71462057c1488e3d051638c437f86f907460edc8f58d90946328c4063920c946336ac0af920923f6380406b807b0e062b047188a31241a032c0da81b31cb237646f7819702ee03dc03091b923921bec37c91d3017a0aa4711822d062a04d43b4876b0e4e1cac3c28777037e05740ad859904b22c12906c15f241247ec7008dab04ea1bfc37c83a3075248340b9817723f237ba906c0d7239201ec0de87870e561d34047803d1b2128c6380815f15820a7c7188dab241247ec70080d7239201ec1298029006607a48f48e231bde018c1548177240a36ac0af920923f6380401991e91bde05dc5608e310e020a7c0f48e230552018c01b80d7239201ec37e86fb019e06d42368e591bb239548dc80f70ad628c2905c8810eed2b066d5815f241247ec70080d7239201ec13a86ff0dfa1bec37c828504e6384c0118033006e07c40238e2323d237bc0bb808f0e961c9c3ba8ac10746033c0da846d1cb2376472a80f70ad60572560d1e91c26057c90491fb0d720ebc723830b047236ac70087031bde065c0bb8ac105f204946e052098e021bfc37d829d05422f2e0438bca84a7057c38086ff0df61be405f80c307460b3c129829d24070a845e5c1eb04e5094e0af86ff01861be41d182cf1c7a0ea48d980c5017e09d437e86fb013203a42348e01076e364472a91c9065a)) (q (ReplayFast.packedGroup 6 0x37146e183ab15a12d966ff8ded16ca2b460bb8ad0a43b0184155807f017a1d6c397876d026a487407b8deca43b018437e86fb026a04e400a80f70a2248746f491631bd52b4e6cc8d951b52365c07180610946487a165c2f9029a002c00692090dfe1bec37c81af07460e9c19e8ad31b463654165869d1ae6092491dcb8504ae2ce291cc06101be092405e87570eb61c9c397873f0eda48de0379217800a04d2165c06107520aac03f921701ce125c1655217835236a2569c6fb0df209e4569921b242d2b4e13c83a9055601fc0308ad3034a489e24b923695a70ea435c92271bca467c8fc8183004200cc0b9830d04262b4c70452279c66489c918c6fb0df2485e5908b270cc62c8a719c3a90d72467c8fc8183004200cc0b9830d04262b4c6be824913752b4e06c8047242e244604782c70e9a22043de42f9829a0aac03f800b001a482437f86f90d72368448881af074e0c5419e8dcd1c7638cc251827b15a6381c6f181e9233e47e40c1802105f1487e07b8c2a9c67373471982ab00fe1ae471d84a315a6378c8cf91f903060084019830d0426360c703824713752b4e0d4806101ee2b4c705c1a91667018409a4ad38eda1cbc3ad80db01792446155807f0dfe1be41db8df707420e8c06b833d033a06cc6e68e3b1bc61cee251817723dd003690491d700d21c0c37f86fd0df61be419691f107420e9c11683a9018e033c0ce81b3006e07840f4819708da003439d8df71bc636847038e251c7638e40bb856b04f62b4a39dc0610e76244490e827704f2366a488c0611c1e487c599473b8e06065c37e8d9f1c0a37846fa8e2d1c5e09f40bb856b15a500360da80c723ae382c6e5400b80d200340f4873b001a053437f86f9001606740da81b3035e0edc1d08315122130ae91880bc968f21c43b64b418df61be46518c9b0ce2325a488cc2b076e020c0af81e900d208bc48886150d6e1ab42968b41168e2d9491c85111b8a0eac6e752399bf60eac71f4b659bfe0eac7224b478df61be45b28b690cc62d9a5a0c6fb0df22d045a38663168548ce37d86f913a2274c33189d6a3db0a9c6e78df91bca018407b80e3026a47b48d3c76d190b21c43ad4c2b876e020c0af81e900d208bc48886150d6e1ab42968b0d0dfe1bf490d8061246635ec6bc8d891b0a36046c783ab094214446158c8502a6469a919c061054e037c1248de523da03dc918c75d22a604d2488cb0d1bee378c7128dcd1c760aac03080f7094604d43b6872f0eb6039405e400ba3360034041815f00d2053437f86f907460e9c06883a9076e0c5419e848f2422244413a8b0d001648c491992391c4a3734155806101ee360c09a876d0e5e1d6c07080bca473486c030848f246f0a9c07382cb817a1a743af82cb246b1cdc3e152339bca489c6f15231a462486c0d28de5244f09246bc521b9b9e09246bb400b8016477e03a8ded0352370a03ac1a5034e375a005c3150dfa1bec0058de31c4a373407b807522c638e49138e3a9b67002420540759c6e01846c181350ed21c9c39f85f31c6a010c216807480172c3424780e7054e1bf437d82c723861eec005806100ca1c9c6e58dd30f4e458c12e86311ba92c3603e807f1bc124460f480510d7248b417cc30d04250036041815f00d2053438086ff0df21ae414d800d12220e8c1d383a9062a0cb419e830b23360edc0689211243648b48ef8db3161a48d417c8e271b9e38cc6f282ab246548d66dc8dad1b5e0a9c919c1a500fa123c030922b81ce470a6d9cddd245636ca8efd1df245648bc13b92319bc606946e6522f9bc206946e5522b9b8e06946ee51df8e020a6c1db922d0d720c2c1d4922b23be37746d9c07d1b6548ae6f18e071b9a38cc6dc80f7245548b6041818b237548ae03082f906b604d4914cac10fb5477e04182771bc2372c713806101ee48a404f803b23be3602914c6fb0df2062c6db82f9140e28243318a0c9b67123c380829b01061ae435b8e071b8e3774702806101ee36cc051809f08de062c085914b0772115c09a8e0f0ed618c4395880908a136ce030803b23be35f2560c87f0ed1244600687010106057c14d8069029a030c0ce81b5036606bc560807f055636cc488822d065a485a6d9ce071b8e37746f88e1101c6128c8f7808302e605d404f804f1b6524460a6808302be003456082ab00fe06bc0da819d122237dc6e68e3b094648946c152278c6215ac5b651ef80c247ba912c06100820374911c06f237f02f48df873e92230534041815f001a2b040f281af036606d40ce8701053601a413b873b01ce1bfc37c83b707420c54155807f0dfa1bec4888ddb1b8a37fc07b80610946487405e8dfd0eb6458c3978dfb0eda4726288813a92230aac03f86f923921eec39387570f4e09748f683ab12222e7433b80bca3db373c7228061094602f28e4c2ab0d3a0b22560c1af036606d40ce86ff0df238946f08dcb1c5e37d4153807d01ee018425180e3017a1d6c397876d14620edc56083a0946301a439dc32d04590036380808302be0a6c0a686fd0df6008c019803723d21cec90d80c3019e06740d780a3013e11b42378173001a06d4518400d806647a40f0870102be0a6c03f82ab23920184006921f1bc638ec71c80f7094615ac318845323da0572910c85d0ef5487e12282771b164876155807f0dfa1bec24e8631175a) (q (ReplayFast.packedGroup 6 0xe8c0198021065a0d946bf8213048a380a72bc8971cae1bf458d86f9164e47c438186ff019e0e9c2e1832d163a16647104e57912e0abc39b8db18df21bec3494d9981f647a247cc0c3018e46ea471c8e311f2364c0ba8d9691f305ec0bb8dae91c736c46ed81791b31225e471889723e2475c381926f11f200848f48b0d1cae49dc11f928b1af6014402a81971ae635d40bd899ea39f019c0da91ce91f3475c47c91e9161a225c8f8926f11c6395c93b823f251627a46bc52898df21bec34749e98e061bf437c86ff0d6e27cc4f489dd0e22054c4f8899f0dea0654184812b0be613fa72bce571b0149de37c86fb03ce2eb48ec48f9912e1be437d88f922bb033c3494bc58612084a47cc033112e47c493788e3054a018c37c86fb0dfe0e9c1d183a906ca084c94588f923862eb6247869291c747c415291d70df21bfc0ce80a922ba0e9c1d18315065e0ea41b29269233e00cc01082132516238c059491985be49da44bc7a70dfa1be437d8897175a2c845e2823f0b46363a44bc7a7033a0534152821500c6475c37e86b50d5a1be437d86ff23e24574318891924d2467c0198021074e0e8c1b282132516225a934d26b1b86067c6e24919829a475c3d391f122ba18c40ce82f91232489e0d3819f1bfd246610a86fd0d6a1ab437d8d791bd608fc8b18623123145760ce8df5033e06846f082f91b95225e48c8b270bf2188c331916317751e9e15782ca8e5f097405e87330f511cae43f87a68e4f4a249348d9e8597053424b814d0e6e4a5c39380e300c60a9c00588971b0201fc05e8b1f0eb21d6c395872f0f521e7491382a705960af48ae8d8b0c621bec55a515d8dfa1bec35a86ad088e458c94086230bf64572165c1e700fe1bf437d86b50d5a09743188d8b2502458c2fd86230595489e0f3807f00c60a9c37f86f904ea097431892810bf6489c90c8228912f1bfc37d808704de09cc13a9209051600cc0f0928b23d2476403e8d788e4f08fc37d86f9112e1c9c4eb867713a14a6e37e86fb1c5a458c7154727847e038c03182a70df61be405e87570eb61c9c397873f0f3a01bc4eb89d1000e19c41114b1f80c60a9c05e875b0e5e1e743ab87270f761bfc37d86f903ce48f48d891d90bf20c5458f83a117120ea433482cca52f1cdc031814d054e002c37e86fb0df21ad435691f124de35ec11f92971bfa458c3118dfb094217ec4828b7d17064a643318df5163e498294bc063054e020424e80bd0eae1d6c393872f0f761e7494b8df52533021c37f86fb04de09cc13a81e123b14a5e03182a70dfe1bec37c8631236248f45c483150cd20e841d482cca52b079c2fd8228a527018c8d882270bf638aa948c0bd251f32148d8528d90e21e72945c237047e35f2944c27d04f23812919c6ff0df248ca943c789250b21c43a152818dfa1bec6c591631b1149e6031823f241d1cde37f86f90e6e48ce0da832f074d47162b58e208e6f002c03c92331b921cdc0d48e2080f31bfc37d807900fa01fc6ef8e1503664712919c0df1afd1cde919800b1b9249cc030814d24fe0a9c37f86fd0df61be405e87570eb61d7c393872f0e6e1e143b6885f250238549418df307620e8418a927b24f2387471091631c3e18c434e867f0b423502941d27300c21bfc37e86fb0df204d409b831507420ea40e18e210a22165c2cd8e1d1a8a458c3188e1ea5031bfc37d808704e607ac70182451afd49fe37e86fb093a128493ece1f22c63872919d233029949ee03080bd234e04ea939c0f101ee49ca93cc5111c4149de17d9275a3060dea3f0c8850fc149ce8f48ddea4e3033c1d3526f81c6037c6bd526d8ad638ba935c1a1034a376a934c2771b351f1e3e382faa4cf1bfc37c86b90d5a06bc8f88343074d499670f85fb1c991d36440874ca4c71bfc37e86f91a9231ac12b815724c34704164525f862a46c292ec6fd0df6377c6f585fb22c637a2385c70b1a89496e028809ea4b301fc03181e7247a09743cd925791021ea2642cc850f3949560e883b6a45f018c91e515d8dfe1bec9178d609a7f198c69f4bc182ae31725ddce1f1b1648f406f915c85971bec37c8bbb1782198c16552538eae21fc3a54c5b8dfe1bec37c8c610cc6316a5dec663177949464028739817a1ce43b04db38f321e8439387370e7e200c6d9524f8e5e49363ad80bca497039c15386ff0dfa2c346f08e2b1b02128434e8d3b18ba055c924c0bd0eae1d6c393872f0e7e1ffc6d9cdb300e5491e05e840b0eb6491643887fea4871e844208802a483018c0328e1ca47f0784139523d83ce088a917c25718b9487637f86f90d721ab41a183b7074147b61df8511081d47168cf8e33806609ca615c0630dfe1bec11091b103c209cc7124b65a42237da568c6fd0df612742508e3922c638da17cc08523890b2e37d86f9177a2f0c3388bc8801b458c727400b801648248eb814d0dfe1be435c800d059638946cf8e27054e01ec06c82f9035e0e8c1d38315067a372c39d8ad115a648bc8cf91f9030638cc0108033061a09f41098e0495a701846154ad1894638ba39dc0f101ee47a46f042f99c4a036403d82a70dfe1be41db8df507420e8c19e819d0366372c717873b1bc10b2e0a6800b001a482438186ff0df201fc15582f905960edc1d083a3062a0cf40ce81b3032e2b4c13c8b65094647b406c8279243a) (ReplayFast.packedGroup 6 0x1cfc3ae879f25763684568803d047601ba95bc0dd047e0a948ee42258d1a0892724c177011d386e06e819d0186017c724807d25921da43b7887f10ba1cfc3ae879f238a08fc11d82d915a3067406786f90df62f2c0f382a9017a08a456885f90d2e38f2596c3a9036e06cc38181971c36392403e8703036e06cc0cb805f033a3924964876910fe1cfc3b7885d0f3e471411d823f0eda21c43bc80f702e62cb40ae856b1c764adc70851c581ba0674067805f0df21bec8ee806f054a0aa4156800700822f2c11292df0bf21a5c7184e4981ba06cc0ce8e4923ba0a941548de325be3782724c1b3047e08ec8e24b2d8366067402f86fd0df62cb442e876f259204e46f591631bd214446f64b2d836e037409887451c922cb28e2d2b91bc539263cf875d0e0606dc0d9819701ba067406780c700be1bf437d86ff008647148b1846908fa0274724826f092638a415480bca38b01040038e0f25fe08fc8e252ff81ba0674067805f0df21bec8ee8225055a17e434b8252965b1c0c0d98197032a017c0378071047e08ec5968e0f238b4adc71c4b2d809e033c06386fd0df6458c234846d08fa2cb404e8037256e2f1490e4e1b8e0606dc0d9819702e603740ce80cf018e017c37e86fb1bbe01f407b92c90ed21db443f88710e7e1de40ae91c51c3e458c234847d1c3a386c218804300e14bf62db851118894bee06786f90df6126424e8e4f1cb24be630f86969b6b1bf437d8db4a5ef033c063805f0dfa1bec707916308da38341dc83c50a222cb420452f58bf208ba979c5b709854bc6067923f8df21bec3078696a46f031c37d86ff2362088491f8df4a3bb017c8dc88410f42088400a800723b946e602f87470ee248da642c4a32371089e64282269be337d49698df0a3ff16dc05e91ff03854bbe13a82d0a5db4b7c6ca522d8dfa1bec24d849f1baa458c6e94e078df21bfc9164733803602f439987288f5f21043d74bcb8df61bfc7038bcb1c494bae1978a36a5a707ac96952e988da38e23fbc8710fed4b9e0f5829ca5cb03e48e748058fda2012971c0eb25c30ebc16c52df81061bec37f828704dd4b768c6929ca4a7494c05e52db80a20a2c0f58212a5b31d6405e5131817a130c8988756a5af021c0af52d582e605dc92d8da2a5a71bec37f8087050a09c2518c1e914614b463768370a59f03e48d5c06723554b3602f80d5011e01c4965d2850e9d4b2607b8134a58f13342cb856ea58b1be437f81b307454afe03f825a8f8f220c3e3526ba33e03ec0cd4e01806647a254dc6931c010da6165926b06d22a6a3f1c8830fc54a8e02f80dd034206f409a91f3968e1e223d6c85d0f592a6e35c86ad119e0be416591f3068647a4019822f0df21bec55c87110c4a2ada467c2cb2546233c6f18d79049208fc6f2832d1bbd233e16592a31af2017c95f83a9075e47ec6f291f31bb6091c12080dd1bba377c0f4833d045e49a430a860f1bd237bc25086fd0df21bec55c88cd1536233c0af8de1055602f43ab887f0f0a070c2cc8deca58703b416c52c190361fb43aa52bf8df21bfc95ec3a32577030c16c52b99bba4ade075829105a1496e04180eb0522496a95ad1fb1bc549ae37c86fb15721c5c52647398e72206a1b4c36924d548c69188ab8a567281c540810f13651cd64208734a563092c956c7cb0f4b218c3d251ad8d26376251bc6f90dfe0ebc1d042cb8df61bfc51b86fb143e4acc16586fb14990b2e16592ad235947de0d783a6a36b06bc8fd86b91b3247a4908830d006600849048212a35b46d48fb81b3036a37946e18317235a377a956c6f90dfe0e9c95681b3036a37b49588370a55b0dac935d2b50df648c2367c7371c2d0b2e95992a30d721b3c1858311021a4adc1d88d99236a0ebc956926b1bba378c11b82cb1bbe183c11952b786e61bec1b58a4c8d9f1b3c95186fb0692281a417c883105d1b3e95a86cf05c24a8c37d871106f61f9443c87d5063e087495b87131ad54ade37d87130c4a358295ac6f90df62ae2958c6fd0d5a1be437d86b715722a6c2cc85a1154a4ac454752b38df21bec38b8ab8a5631544293487790f221da957c75f01794ab695581b505f20cbc0a080f91b5d4aae6e18d991b594aa66e782f91bc9207e441881ea54f0b7c17e52a585be0dea951c6fb13a14a8603186fb0dfe46c4110923f1bc14a7e91e868d8bf21a3294ec2df05f54a5e04286fb0dfe09ba918c711156d48b60d983a6a45723dc1db42f983620be28ddc2e106f523de074922c912f23dc0a68897246144b66f086311bd5225e15788f7001644b415788f70016225c8dd48f7912e472447b912d2377386411f8d84a25b08f41248d7e963744b46bc4b119c8a08f471048f7a3ae46ec35686b90df21bfc1d3889723920d0c17c8b0d13d20e8c1d486fd0df62c9c5888b1b11ee1a4c247922b24fb055c2d18deca3931be437d860f0d1d46ee44b82af0df21bec06781b5035e1a5c307921c9caf144407b927a93d30a8c1528e1491c701847178e2b0e7606a48e44897912e47c472b91bb11c649f41968ddf1afe09147018055178a00cc4f4527d912e0abc39b92778df21bec37f915da2ba0e9a6dac49f093649f2471d1f10e061be437f81951b6a01a419691b3074e08b40638023013e238c4cf4db58e0606546f98ddf1b6a05d44cf51bb8df21bfc0d991e9074e)))) (q (q (ReplayFast.packedGroup 6 0x1e496b819d019e031c02f86fd0df605341558dcb1c5e14442b5922d1c5a1dbc236885d07720f144008409085a38a26d7c75b10e21db43ab887f0f0a06d40ce805f0df21bfc6d78dd1226306f490c92c89ba306d47048079019e032c06386fd0df6375c2b58dd508da44c41e28dd0829f054c0a781af110605340da840500f24b5c37e86ad0df21bec35b852d25724b561558dcb1c5e144468b86791a394ae60da8ad100f247f40b98e0903664b5c586819d00be02f43ab875b10fe21c439f876d1b5e05dc6e3922d0a2239146d4925b1c22373e12392249b8f017c6e78d9524b6371c020824700dd36be0ce805f1b5e3714709c511026d096e0d9807925ae2c3412d825f03ca384c708863125ed4a0e704888300f206cc06780cb018e1bf437d91bf08da44c41e28de6a4e713ec2b352499bea05d46db523788de12f2916c05f026d487606182d4a42b1adc35684050a5a1bf437c86ff18a6312c2b591d38a2237528dfc07925ae06cc896c369225a37ba8d6c63108a944c63ad88710ffe0ee401b805f085a4bd42054e099106128424f8e589b6b16dc8984daf835e37fa6d6d285102936ae37c86fb25f1368e02f924896e7458c7294b2d8e2e3512568c079019e1be437d869300152a6e3ab80bc91074bc403c4867961a37840f3866a8f8705dc2db8ac880f306d403c400d801a394a3a1c73f0f8512be8e28d9a80f301e40d9819d018e017c37d86ff1b8637246eb807d042e48b42578dcb04e600dc0f58dc7047646fc6ec82ad0e8619ac06f80d525da37323a1c0cf01961ab435b85f90bf6374c212841f0882149a385c6f90d2519ae8e68222895f01e406786f90df646b403c8dc90552375c91681b31b861bf437c86fb095e37542b586310e1512be10b81b31b8601f40ce80cf018e017c37e86fb22c611a42368dd308de00d401283b9078a17ec6e88043085a102c3fd87fd0ffe21fc44088710fe61ca43ad83e1003602f427280f501ba03546d68dc51b2a062c0934217818e1bec37f81e103ce09cc6e54079826201e425682170366033c37c86fb24ce376c43387430cd606cc6ed807d033a033c37c86fb095e0c5c6fc83af1bee037c54d8df709464a6458f8df490cf030c120823f1bf24b846fb47c3883e109c03947c19106219c3554743842e01e409880cf0df21bec37f926707420c54257866b855a2a6a257c05f033a48dc3d088410ee24b22256d2671bfd0896438876d2591085e03c813124ce37ca03cc1b3033a033c063805f0e061bf437d86ff036e037459682171bbe38846da8225095a0c5451b8e19237e388c03c8e1504e64b7c96980371b3a065c701846d02ee091c70f856b158d01e603c82ab017a1d5c3ad887f10e21e143b69282895b089459682171c4236d493980790366377c06e819d019e017c37c86fb25924a8c3b7817710ba36743ae92df017a385415586931c4508965968217036e04c406786f90df6385c90e86930e6d085e06e81b3033a033c063805f0dfa1bec1128da323a612b43c4878b10e2217439687430eda1e743ae87c1095e01bc11f8219042e378c71d807d01ee02f400d849b07724ba2257c0dd033a017c0018005026e12bc11f821915a238ea257c50901ba033c065805f00ee109c2578bcb1c760aa491e85110bf2108c71b44af807a001c001803b01ba0674067805f0df21bec1528dab059a02f411181730cd61a4c25744ad9b4603740ce805f038606f40b984ad0ed21dbc43f885d0e7e1eec3ae879f16e601bc01d8003000e00f43e18dab833a033c06180c70df21bec15282c7059a02f411182750cd6027c3498daa96e708fc3e1c5b71c7512b60ce80dd03861be46d181b300be1bf4256823f1bc638ec07b81370b2e166c55044ad833a03740de81730386474c37f86f9044a0c541d081b71b460edc0d9805f1b5e01f407b8e09026e1efc3e18b7310e2210471d87430ebe0a9403b84ad017936be6ee8ded16e604dc07880f31b5e451e02a9146a3a71bfc6d180dd03660674063805f0df608ec8e2873f0e8621fc43887690f121efc0e181bd1c12378c15282c704ea09dc1378de09c1305cc0ce80f702ea05dc09b8b731c7636a46df82a5058e09d447c4b738dfa1be42cb859b16e5368e1128317062a03740ce8a371c8a368c70491c50e8621c43c48e1b8b6e070a6d1c1b31bca01f406e819d00be4b4c96a8e2723a60aa4568c4950179089606e81b3033a4adc56882251bc637749698de1055247741208de5075e386a568c19d256e037402f807d01ee4b2495187690ede05cc0bb887f10ba386c39f875d0f3e471456883af1b45471602f823b008201ba6d1c0dd033a47146cd8da325a609046cf82a923b9471692d91c5048238228dfc0cf1b6146e694287be965b1be437f83a9242a2cb2724d1bf00ed2cb61d480dd03660674061805f165a386c6ef807d25921da43b7887f10ba1d2c39f875d237202f495c8e03008201bc12282471c2e386416892e304ea39246ce52b981ba030c063805f257201bc01d803d1b3a496c04f8e17051627a295cc1b31bbe01f41d480dd01860acc70b925b05a2367413a803d1c9146e66da8e209c3706cc0ce80c3256e386c16c8de2844b03740d9819d019e017c37c86fb0476078c8ee91b9055a21046f787a10449386e0ce92b71c36037402f807d25921da43b7887f10ba) (q (ReplayFast.packedGroup 6 0x9cc70f8029006e07840f582ad1c1e02f411d80410eae19ac43f85f90e8649925b9c56b01c2054472a8c85034e01f403c805f0df21bfc5b981559c5a0aac05e875b10e21db43ce83a707460c545d681551c3d2eb602f91b1048208fc72083af1c712dce06481510ad6395464281a700fa01e402f86f90df61bfc0af82731c3e07840f582ad1c1e02f411d875b10e21e741108315074d05460a88ad1894e36c20a8c6f90df6054434944ad8922017c1df84ac8edf017c256c431081505462568e530922038403c805f0df21bec37f80c90952393c1df8431074e0c540a88e2f0ede02dc03a9233067a391471082410f5346c45618db28edf1bfc03c86f9074e10c42568e53077e124402f86fb15a20c54729849101c201f402f87ff100221c442e875b0ede02f41548e2102ab0cf4964825e82a301e437c86ff074e0c54070807d00be1bec0af82731c4207840f58e1104760104039873f10fe1c9400d815502a21ea2568c40b158717e4347477781be03546d0414f829e02f2385c811097d12b637c86fb0d2612b4385856b034e01f403c87030d5a1be437f86b7091e12a42538e4d0eee0e9c296825f242a038418a80f70a22166493d8c450546170c8fd8e388e1715ac0d386f90df61a4c03e814b0e061bec37f80c9091e129c71680e102be09cc70f81eb1c1e08ec94c8e3925be47ec6d38dfd032e05dc5614667892a038402f84310986165c20644ad82ae054c0ac86670e16375c03e80790df21bec37f83a707460c541d492a31bfe12b48fd91f125ae38ec7228e2f05462eb491c48f980560342385c6fb0e1623e2562c277112d23e62b5866702b2054c0ab807d00f21be437f825f074e0e8c24a831507524a8c6fe926723f647c496b8e391c8238b4477c2a32471199e0a9815700f21be437f866724660e9c19e8e211107391412080790df21bfc1d3831500be1bec07087a90f0e394a3d4c07d09221ea471782a925211ea6248844700fa052c3818701253238ec96f91fb1b5212240cb84731589199e37c856b02ae01f437d86670eee1e1e25386928eef12543bb46678ad6054c0ab84950ccd1c2e253870a8eef01e402f86f90dfe48cc07083a71c820c5419e8e1f05521cee0f3824111de02f2333c06700f21c0c37e87010df6199c04484a708d211b41e29233091a0344075919a8ccf01f40a587030e021bec37f8e2d010e057c137923301c209cc70f82751c82078412091d91c724b7c8fd819709122b342e18ac9096e2b1212dc6ff010e1bec13980370dfa129c236414f8eb64a14039407981c201e40d980cf0dfa1bec0a7825b1bd2458c6d591be84b706bc12d81b300f24b5c586819d00be1be437f88830f5206d40a682ab1bea372c39d866702ba1de43bb887111021db43c391308ccf01e496b87a91106053c0a682ab1bea2b448fe8e2725362dcc12d81b3161a030c063805f0dfa1be40b9924902ee367c92d804f1c0a0284020824708de01bc39f887f100e114c33386791a911ea6441807915a2053c5b9825b03664b5c586819d00be1bf437d80bd0eb222043bb880923fa06d40a687a902ba005c07b8dd31b96458c6de47a9836601e496b8b0d033a017c05e87591102202412d8ad10dfa1bec3d488f922c636bc00b80f71b7b46b46ea4daf8df61bf447c916315a21ea40d9807925ae2c340ce805f017a1d6c438876d0eb22204404875710fe1cfc12d8dbd1b8a37f48d681370a1236ba6dec6fb0dfa458c0b981b300f24b5c586819d00be02f43ad88710eda1d6444088090eae21fc39f825b15a205dc6e3922d0a1236bc8d68e411b4e496c6e78e0e9b5f033c065805f0772002420e842700e123e60b9814f15a206cc03c92d7161a06746fd8dd31c7e05dc6d2925b1b9e38323d4c173036601e496b8b0d033a37d46e58e2702ee367c92d8dcf1c091d863b080bc84b706bc12d425f9bae15ac6ea425b829e06cc03c92d7161a067402f86f90dfe313c5b981b51106053415580bd0eae1d6c43f88710f0a1db412d825f1bae44c46ff425f84b601e496b814f189e06cc0da8883029a0aac5b98b0d033a1bf437d856b04be458c6fe91ef1ba9097e0a781b300f24b5c586819d1bf647bc6e9425b836601e496b8b0d029e2dcc0ce805f189e220c0a682ab017a1d6444087a90dfa1bec0b9815304b6097c727425b82a605cc0d9807925ae2c34568814f16e6067402f8c4f036a220c0a682ab017a1d6c438876d0ffe1d6444087a90dfa1bec2b58daf22c637f46ea817502ee36f46d3925b11f209d412d4daf82a2054c0ce87030df21bfc6e9922d0b2e16842e18c5896e7033c37e86fb1b62321472792fb16e5097e6ff916302ea05dc7298dbf1b5218c447c827504bd313e936929a829f06cc03c92d7161a067402f88831c12053c6f78de125060aac05e414f8dfa06bc0a786fb0dfe36bc62786f918a6220c0a6866318a136be0da8e09110606cc03c92d7161a067402f814d1b5e02f41558e2901ee372a6d7d219035e36bc07b8dd0a43306bc0da8e091106054471492b8829f053c0da8e09110606cc03c92d7161a067402f921925c602f420286fd0d5a1be437d86b70a5a4b540a652e3836a06cc03c92d7161a06743ab875910fe22043c2877702ba03dc6e28dd70b6e06fa90cc14f036a382444181b300f24b5c586819d00be05646d780bd1c53) (ReplayFast.packedGroup 6 0x372c2db85111a2512be68b840d0ce234720afc15f001b124c006415f895e1be48fd81510e061bf437d85c302be37cc71085b71a6e34c43498d330cc605320afd1fb244e1be437d815f0cf31a4c0a641c18eae1d6c43f88710e7e1e7402f81c0895f47ec91384af029a1bfc03c86f907460ea48fd815100fa017c38186fd0df6057c6f985c31c4216dc69b8d31038619e490041c1848201bc003822082bf0ab403e805f017a1d6c438879d16d601e437c86ff07460ea444181c102be38ba5b5c0790df21bfc1d3831507460ebc8fd805f1bf2090411091b103c637c2441c07d00be0ab48ff4227844e02f2257d1fb244e1c0c2e184a90dfe01e437c83a3075e054437e84af1c9e38746fd8b6b1c7d12be8fd87030b86054437e84af1c4237cc2db8a96895f10c437f80790df20e8c1d783a7062a47ec02f84af1c8a37fc441824102ee01dc6d4873f25be21fc71787991b7b0aa48d844afa3f61c0c2e184a70dfe01e437c83a3075e054403e86fd1b7a0aa46d384af1bfa39045b5c5b704822daa257c3bf095a1bfc03c86f907460ea48fd815100fa1fec3fe887f11021cfc3c28809089e11cc6df92d325be12ba6dfce1b1be936f603c86f90dfe0e9c18a805f017a1d6c43887ff0f3a369c3b780190451369e37c86fb1585367644088089b37021c0684469811211a2006c6fd0df61254248800c990b017c05e875710fe1cfc03980070cd5319e2da85a898c32b0c2564c4f80be313a62ec6b50d5a1be437d8e1d1c6e188c11f869d166d316e05e91a7026d313e03880090811312e0a586f90dfe49a4622c33d074d2e0e37e86fb16fb022423646678df21bec37f8c670cd2199a59bcb7f170a19c45c64b3596fa2dfc3318b828ccf1bfc3334b1f854e0ab470b4b1180be389470a823f0bf6492a57fc06901a11f0e21b84bc8ebf01dc94381c28e77031416a466798b631720aad2cb0125054637e86b50d5a1bec37f815102aa396433391631c9e1cec070868100ea067c0ab8dff23f6472c71d800b1622388431185fb16691a0672c82ab094201f403c805f0df21bfc05e875b10e21db43408e21074e0c5419e8743a592375a340c2ab094201f402f81e7038217ec340866a8e7705440aa8e590df61bf433391631c9e128471780e102bd1a0611f8e3a8ccf03840a881551cb2394c24e807d029601e402f86f90dfe057c71782ab0c62199c71083a7062a0cf48ef921f04bd199e0a881551cb2057c71782ab00fa052c37c86fb0dfe070471d823f17122c7c93e8b36838301f403c805f0df21bfc8fd83a7074637fc18a83af033e1cec722415f80fa01e402f86f90df61bfc043815f23ae388413983a7074609d415681e103d60c541d48e11047608843d08799108221fc3af87bb017a0b1c0cf8e3b23f637fa0aac0e102a2199c0058151190a01f40d387c302aa0534155805f017a1d6c43887ff0eae21fc408878503821bec37e91630e061be437f8c4f18ce3114044805f0dfa1bec21886810cc21d0a340c4310112017c37e86fb0d01070603e81a70556054c02f80bd0eae21fc3c286fb0dfa458c03c81c100be02f43ab887f10221d6c43887ff01121bf437d84310d321d0e26184bf0b2e11bc20483b908d51a063b7840d0772165c91b846a8ccf03843e18151029a0aac37d86fd02aa458c64281a700fa017c05e87570eb621fc43888110d021d0c57f8c8500fa069c0a682ab00be02f43ad88710ffe1d5c43f8811189617ec34c866698970534155807d00be1be437d8e170d9e1a7470c8d6d0492498a57fc7ff15fd1d0e0a68e1d0e8638da340c151190a01f40d387c3029a0aac02f80bd0eb621c43ff875710fe20443c286ad0df61bf40aa91630d6a188c38186f90dfe313c3408c6118ce19846258c45a3f637ec2e18c44989710c42fd92f323f637ca340c07d034e0aac02f80bd0eae21fc3c281530d02312a627c6fb0dfa458c03c86f90dfe166457f83a323f60ea40e18dfa8d031d5c43f878500f21a040e0c1c123f616dc6fd4c4b80f21be437f83a323f60ea40de8df28d031d7c420885f055617ec34041c18df21bfc1d191fb075207046fd48f991f211b257fc05f0862022437e86fb0b42166420484bd077211bc23547c38df61bf40aa916302a232140d3807d00f21ab437c86ff0d6e05343e192d7189e0e9c1d1800b01c20c5419e83a923f6372c2968df501ee1444951927b02a6311c33c8c4a8f87369c0a8814d02aa02240a580790e061be437d86ff01c209cc0f58aff054e0ab41d18e171c060ebc96f91fb1c3236742e181971be6091c3e14aff8dfa1bec04486ff04e600dc235846f03d609bc13a86ad22c61ad43118c85034e01f402f80bd0eae21fc3a588111b4a366c23e809d15fe16642608af98df6198c3348c5b02a62be26d3c6fb0dfa05548b18151190a069c03e805f1c62385415680e1249e1e743b682ad00f21be437f83a7062a4a4c47182411b9648cc7134aff8e061be438086fb0dfe123404e8da70df21bec57f4daf80be388c7288e3d1c9608fc021842d00e51a0634c86809b4f054c6338c610cc231aa6d2c03d01252bfe5848b050cc22bfa6cdcd9d1b4a366c6cfc4310bf608ec6d14b73818a0b623a1c23f163d05562b580e102a2395464281a700fa01e402f86f90dfe2dcc3a18154988b16dc62c474380be1bec37f808702be))) (q (ReplayFast.packedGroup 6 0x37ac6ef82a50552378c6f092d325be475c6ee8d9704ea01048e2847302a9070603c86fd0df61bfc5b5808502e200cc1398bcb038205441b4805f0df21bfc615814d11de128424e927f0ce6199433b929b047e2cf412b8bba98572f2c2478db097972dac5d6c6fd0dfe021403c817101e200cc8fc817305f2017c37c86fb07460e9c933827307520c54404807f017a1d5c3ad887f10e21e143b681bd026a37125b5c1c102a2378c6f58ddf092208fc0a88deb010201e402f86f90dfe02f494c875b1bc221c43ce925f074d07060a8807900be1ae435686f90dfe0e8c1d383af062a0d0c09882f9255237ac6ef80810382003405e4b6580be1d6c438876d236d2c7e218869d097d2c46253923e95871bec37e916302a201e402f86f9094e096c5c18035078a467c6f38de31bd2377c6f08043085a037c11f80730e7e21fc3cc929e93d3126c24e8e588eb31d646ec48ef9c7238943188e3c8eef01e406e80df16ca1dda471c60f045d12be38186fd0dfe12ba441c151225920266e592a31be91d663188dca895f02148fc8171004e03ec06880eb01da066a226c1511bc20be46e586fd0dfe021403c817101f636dc01f836900be129c25486791c5e12bc22684310a2201c420486cfa40e1cfa257c15100f21bf437d86ff1bd212bc715467982a201e437e86fb0dfe37ac71684af9c6605c2129c05f01024944256415181c205420afc05f047e19e20a8c00d02be054437e88830016094c257869d16de092411f86cf1c3112be257815f1106002c1298c5d0f5201f402f8e170eb202f40d38e3a8eb301e402f86f90df61bfc3ac875b110221c4404879d11c638940438273074e2f2c0f0831504760882471c6fb0dfa458c71c815100fa18c48d684531a820ef425a8e35087e32fa441c4af02be01f40a580790df21bfc1d383150ffe220c96b923f065a0cf42548e3f23be374c4778e2a9107057c3ff8db100f21be437f83a7062a01f402f84a91c3a393c11f82a5034e4a6405e928f1c551ffe71b84a91b611d0e3e08848895f057c0a886fd0d6a1ab437c86fb080a12bc00582530c461cdc3b48e170bf634fc69c47378d3a1da2257cdb102be12bc00584af00f21be437f8737188a01d239bc4a7095e4b5c218840502be054403c805f0dfa1ab437c86fb0dfe1adc1d38315065a0cf429687370e860a8c4718d1704b2310a3a1c43102be01f402f80bd0eb621c43ff876d1106238c3a18e452472375a3a1c74323a5238e71d85111b991cde2028e2f1c5a372c1df88e30a221dcc4028408895f10140af81510d6a1ab425786230e6e069c0a687690d3a38ea3b4c6fd0df21bec6a48d410ce234ea39bc15f095e1ea40a8807d00f2017c37e86f90dfe02f43b4875b10e21e741d38253062a4a5470b87370d3a38641248b6e8f532c7c12947698e02057c37d80c90dfe052c21884af0f5209bc13981eb054200dc202807d00be02f43ab887f0e7e20443b484ab0862101437e86fb08d611bc23e84bf0d3a36ba3d4c4050d5a1ad43118b111c611da670b8bcb1b3e38f2257c43102be01e402f86f90df61bfc25780b7034e388471d83a3074e08fc1d483150cf21ea4717467981921bec37f827304de078413a920c895f057c03e807900be1be437f83a7062a12bc7108e3b047e0a9405e928f0cf112be0af84af04a21da43fdc9e90552385a3b4c4af00f21be437f83a7062a0e8c253807d00be02f43ad88710f3a1d0c5d68e1e8e8701f402f8b6b017912be37f86f9094e0324218815f00fa017c37d84af04e600cc0f586790e860a9470f8e0300820914039873f10fe1fec6304743819a057c03c805f1c2e38e45e583bf008208ec039873f10fe1fec20485090a22050c6e646798df6032437f843100f21be41d183a9095e09bc13a84a700be02f43ad88710ffe1e7433c9289238617e411f84ad1c3d19e603c86f90dfe0e9c18a80c91c2e2f2c11d8c2a895f1be437d8e251c2a0a9411f8ac31909057e006815e844b02f46ce875882bf057c03c822523f6312a112c4af02be4b5c03c86f90dfe0e9c18a833d044a48fc0a6807d00be1d0a112c15f00f21be437f83a7067a0c541d183a923f612bc96b86fb044a19e2257c15f25ae01f403c805f0df21bfc8fd83a3074e312c1d48315067a12bc3b4814d044a1d0e71782ab017a1d6c438876d00be1d0a112c07d00be089415580bd0eae1d6c43f88710f0a1db49648c4c844b017c6df8dcb044a1e223b4c05f0952393c6e98dfb0b6e4b24340d1f3038512be0af80790df21bfc1d3833d07460ea48fd8c4b25ae1da40a684af0d01314e1df91ac9107102400b83bf02763752340c6811c5d12be218840502a201f402f86ad0d6e220c29682ab017a1d5c3ad887f10e21e143ff84af0a22313670d8dc4895f1bf437c86fb095d1da6218815f00f21be437f83a7067a0c541d183a923f6312c8fe805f189a37fc7228dd701ee4b24951876902e605dc43f8da90e7e496c03b82471c21313635b815f00f21be437f83a7067a1ab4202852d23f61c0c2e18c4b25ae054403e805f0dfa1bec4418d13017a313412c8d451a62166c68b4c4d8dfa1be437f8c53189a166c6214d13894e057c03c86f90dfe0e9c19e91fb1896017c3ad88710eda2dac6ea80f71c252dae3ad88710ffe1be437d8c6091071adc35684050a5a1c0c2e186fd1bea) (q (ReplayFast.packedGroup 6 0x1dde03391e68ebf16e421d875e8eeb178401c476d8caa1c1a3b4c7cb0ecf218c3db475d81be49e23adc0e90106028404f912303ad1d6603381ad02811d5e32e829a8e6b1cd40bb81751e591cd67af81791f6d1c9e32e84828cf31c7c0e1466580fa1992212c06b084919960b0866504c119de37a85648ccb1eb43bd4151847a054212fc31723b905461208eee817b1ae435680bd05f2199205ed1fb01021be437f8151074e06740da80bd25a64b7c8eb827504bd199e05c88ce84bf01e433c8d76817b054405e825f146e1be437f83a7036a1bf437d8c0f00f235dc6c283171afd097e05e88cf0df21bfc0a883a7036a28dc37d825f0ad638847228317143d02f68fd8151146e1be437f83a7018e06740da80791aee36146bf8317017902e637e86f90df6199c05c86f90df6054c33b40b98df61bfc05c4677960a2be458046679a8a1da43348d38842f1fb44074151842e47ec03c87030dfa35e46c28d7b1afe054496992df1afa065c6b9823902ee2c6c5634151a3f60c54333807923f62c6c03c8d8f1af61c0c37e86fb0b860542333c0791b0235e46bd819f0df21bec05e863101921a4c6c84217862a085c37c83af00f21bf437d8b1b0ced085e10b91fb25d649a4040866725a64b7c8eb82750cf301e46bc8d7b163635f46b980f7008e05dc06b808f02ba1d2c339c87f0ee9199e37f86f9075e0e8c8fd92eb24d2031c05ec0791afe36041548631017a364210bc6ff0df20ebc1d180cf23f64bac934826f0dfa1bec6e48dc31b8a085c6eb825f093619cc3338677965a3222339d2eb0df20ebc6e1825f23f6371438186fd25be065c6ca817715ca1c5c578466781021be437d8dcb0eb20aa434b85f901ca473411444af80361cd43d0413581e604d2236c6fb0dfe09ca226c721038509be03080631b9102f6040806300f21bec37f80b3092202f43ad88710f3a369c11481e103ce09cc6c0425980f22c6a12ac06911c507060d680d082e3021c38086fb0dfe480c137415f8eba02f20aad253012505462db8d308173199c63140b380f203946bd4079816601e437c86ff074e0cb41d192d7017205441db92112412055444b91b50e4d0556059815100f21bfc37c83a7067a05546e681a91c75054605c80790df21bfc1d3831507460ea48fd8170817302cc03c86f90dfe0e9c19e91df02a902ce03c86f90dfe02cc17c8254816702cc04481c102aa02a405b815100f21bf437c86fb0dfe377c6f180b91bc20e8c1d3827307520c5401b815f08d902e60e081511bc6377c11f86fb0dfa02cc8b18de9088e055405c80a9016e017c568814d24ba48f42188db281670964059436990ba1d9a12cc07905f21be437f825587460e9c93383a9062a05c637e86ff010a01e40b880f123f205cc17c815504aa4a8c0d48dfe84ab37140d18dd6816707040aa80a9016e054403c805f0df21bec37f8ddf1bc608fc059808723ae09cc13a83a3074e07848ad40b3847e05446f5815500f21be437d86ff110637841d3831501661e84349868f108212a42fc8803095a37a20e0c15502a201e435c86ad0df21bfc8fd83a3074e0ebc1a182f91bb6068c6f6415582aa03840e082551622002a12ac15501c2070403c86f90dfe0e9c19e831507460ea496b80890dfa47ec12a91f902e219cc257817301e2129c40482ab0299095603c815501c207048fd86f90dfe0e9c19e831525ae1bec37e916302a20da402f8de9161a37846e1800d0862095405e82ab04b219dc6f7425580be1d5c3ad887f10e21cfc3b6921700e107060aa808900f21bf437d86ff038209540b8803508da123c25387a9175909560aa81c10df61bf48b1815100be1ad43568ddf1bd2378c11f82a51586053431184a10bf6219c482929883831bec37e91630112054403c805f0d721ab437c86ff07460e9c1d78315068604c417c92a91bbe37a4120843100ee1cfc43f879925420aa41568de104b637ba0aac0e102aa01e437c86ff074e0cf419683a325ae01a437e81c1017619e404291f91b3205cc3bb800b076e48440e6920901a209541518897089a0ac44e54255816205441b48db91c4a36843ff803f04aa10c496647778dfa1bfc33c808500f205c407891f902e6366437c83a7062a0e8c1d4815106d21c0c8fd88090336096412a89dd013a170c5158a39096e28ca33cc6f902a20da437d88831bc20a8c12c8de323f619de3498ddb1b861c0c35686ff0d6e12a46f6852d0b864bf46f441c182aa01e437c86ff074e0cb41d1806900be1bf40e0808523f205c40788673076e0734068848f0cee02f403f80810cf119de03c86f90dfe0e9c18a805f0eae1d6c43f88710e7e1db409a80790df21bfc1d3833d065a054402f92ab1b9a486c90746738dfa1bfc042807902e203c401991f902e61be41d3833d062a0e8c1d492d700d2017c8fd84af10120314247807f240a02f45b28dc48383055403c86f90dfe0e9c19e832d062a4b5c0a88deb11062c346f28dc30382378c91c848f093236ac6f441c180f21be437f83a30752054402f91fb1bb6124405e875710fe1e140e185b71bd9055635c86ad02aa070417c87770ccb4b1470383af0685070606f80dd02a24ad46ed415580f21bf435c86ad0df21bec37f81c107460e9c1d4831502aa021417c91f902e2499c1a18173006603c41d782730ff620220aac0b102a2) (ReplayFast.packedGroup 6 0x14bc27483d7090a06140be88ec9c7f1be43b64e2b930638ac26985770df21c3c71ec4a70d2218f631e870692cb38c44b98e3900fa0204713857112b613344b28e3b8a9216fa71cc07d010216042c4896b1c4e256a719c2df06fd38c638f89829c5f21dc42a4e2d8e1e38ae36b89878e32261a714c4a70d21389e26485709c4b020c07480d09c470bd4710c0210425387e2c9917301a2020c0cb4e1d878610f420e47438e8617fa70dc053014138563a687fc8817102c367807290df0184288886f22aa04ea709cac10e9538462ed86489c1f16340cd4e0d808610b42058e098d9e01c2703ce0721da10e48744e07885a10cc8754e058b02162c0b5802101412eb608087588e4b06c408081688997041c172816884c306c40a04115847e2eb415481e700be01fc01f875d01e61cfc3a0872523d61cac3b18b0d245e098436983170632173448c837b022a1f94265884a9c0713642c085769bff03ec0d5818302d137f6173830c9bf7036c0248477012536463298d909bf305a40b681090aed1dd62f187748c3700d407e80ff084a185e30b861b0d8137d62c787069be716443834df18dc61c3a19ac32b066a37b61e783cd0d81379e40284089b8337041114de59856100a6eec84b106215b26edc0ed07660b426ecc597037d375e0f191c51b8208826eac2e30615374e21f841e9ba312544034dcf805a05026e5c067036a03426e4c0330249371e01e843708ee01c46e2d2cb0121370e32a864e9b7f1a243874dbd9582478a6dcc1b5075e0cbc1cf4d418552079c03f8063249a4abc94687af1a81070603381c09b6f0ecc9614db3855649326d8c56902c136ae6d582d09b5f0e340684dab852a1c1a6d4c127025e03f41854da78bb6193a6d2c54b09a2464a6d0c3bb0811367e28481429b2f01642014d95862e2c123f8c34106721b021e0c3c10fe136462ea864e9b1f36b425e4d8da50e06fa62ecc5d1619362e2f486c09b1300f40374d8785be0de26c2c4770121360e37a83729b0319648a04d7f8b7206fa6bec13723c208a26bdc5f90c5935e621d80769aef1bd42b14d758a2204ea6b9c80723c51c2e403870a9a8b210433f4d418442098469fc31506ee0e7a69cc37702b534c694280729a3b12a41e1841e9a271cc43e24c8985ee0c541b64c618776102a62ec79f0fbe0d6a629c43f16213136942807698970b2439082c69637023c58d874e831f063c3834297852e1c1a615c3c9078e1b0214bc051052e12040514c0f834e201a5e5c06f23b62c125e2c6e10e1d2eee3e887c4975b037c151804104ee079412e8b1b0f552446152823712212dae0958591032d244606c804704fa24425b2c5f10e0d2cf626483dd09d12cb607c9146963f1bd4316475b809e1d6a58dd28500dd1d7e02f875e922301ec488415580f60552335c0630cd5089e0318226962301ac8a84a9b81ce2c7a129c49904a522160328db29103068491245258a4a149a3e1c0e10f8521fe24a92f290f30204629487180ca4a52437c49b23d921b603d92cc90d701ac8cb4135834204d2434c1a12459218e0d092b68edf124c3b7486180f6369242fc2a924b1217602a8bc480e7017c039406f80be01ba038c05f00e101de02f807682b701f40ad422180c60882049c07b0125097603f825c82bb01f40ae416180fa0582205c0650815023e03d808e88a30204228440980ca1022207c065081d1036032840c8453018c114422380c6088a09dc061027504de03081368273018409c444f8102113a229c08108a5024603d809084c301fc130445581021152425c87910d1211643c884a905321e441447d590f21f52396c8710e591f7643887dc8ecb21c43b2480790fe2a6a392c87f0e491fbe43f88068fd71fbc3f547cf8fde1f3a3dcc7ef0f711e0e3f78782906b211441a4825908a20923c0c8450f010f0643183c090af218c42b484d90c62132398c8850e6121464428850908f221442347ed8fda2182421c7ed1085206e3f6881a8ff31fb43fc48419082217a3cac8410f2920fe42e883e9057217441547df90ba1f7a3c5c85d0f151ca644087288feb22043fa479191021e42355c86f0d55219643686aa8fe321ac355473190ca1aaa1e0c7f10781006e398801a8e5b1cb400d47298e52006a392c72500352c360318dbc960b03dc030921296031b6c8c84af9810e45d2232c08908c9029e04180a68147020c0514af180d24472116c0690459119e044846688d70224235464b8df6192a118c069046108be034822e846701a41194273810e09ca135c08704d509b6043826c95cb021c8924271810e09c2387c6f90e1d15e637e85788c9f1bec327457b8dfa15ea2bec6fd0af915de37e8576883f01ac20f414180ce05020a3c067028d052603381488143020c050409f8106027a052c0830149051603381448287019c0a1464d8df61932328c6fb0ca1192637d864895a3021488d416b810a05aa0b4c08502d105be042816e8aff1bf42bf442180d61082211c06b08451076035841c817b111c05e446d810e11b2563c07925012b0e1e59148846b01a411a490580f2363a477c0791b19238e03c8d8a919f01e46c4488380f2361a433c0791b09203e03c8d82901301e46c047ff80f235fa3fdc0791af91ede03c8d7a8f5b01e46bb47a180f235d23cec0791ae51e6603c8d788eb7062c3ad477b835a))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c1ca8c1d125e24b434580d12336074c6e08adca3370e4c1c78bf3233649b441b529ba5322f1432f893f192e25045fb868b0d0a0e741cc80d1193630bc31986350892111c12b8c7b1732162c04c865d09114a665e2865f25360e4c64b8c8b0d0a380c94c8c9aa5372f1432f8c1d18221a147018c212533111c319519b8cbe0e4c1ca838f183a24bc4968bf30d161a1406881531842497c31a911f172609448cd8c00a52b1f3c43e86eea527019c0a1802d01a149fe034822f005e03424edc9db011a268285ac6ff0e0d40de36f870e9fdf13447c7c6e90d813cd635186a524fd37062c685c29b4f13642bb8f5f0a59360637c86fb0d1e0532629c197032a013c051498d88ba122a4c4c6e90a4524c6174811b0621249e33085cb0c65243e1f583fb0071232602980a6914b02240438da69143226445088c9114a0b8445d889b121e249c017822d1fde03240448083006200b404386d3043a364432d899b12620a7c17a85f30c5617a420f86c1098a262433085cb0e852626491894b0692261676890b7085a42e2498c90f018e3602493c92f121a261410e8083010e196c4cd829d053e249c15781fd06924ac494e490f805e08b444d88bb019202240438d9113361a44487892f121a26144ca898d06a20874495d0ab217618c4860490f805e08b438c89891262243c4c8892b043a19841a490c09337020c043865b041a0a7a45fcdc100e522c631890b4913722944508c5311362dac44988bb2522266c45f81531161360636b83a6916302140418f35011a22c404480831b0122fe7c78581117d3e3e81b88be9eef154c9274f419f1e3d0418b8f76a52300bc116528f85aa0eda944c551249d4a0e37085269e6b3d2479a83171e892196432882509d14a064128864a4eb164c244526d8fd6054c1bd4fa19f623e840bb8f2691ab160481b48bb9176236c38c88d4a4c7155427f525985ba0bf25b5c083010a2daa8fac5890a923902892c841255d40e67d681771e3d40de04480850af53fbe06391f496d716340e88196917722ec1b58b6b03a2314e462871f11a92466224856c917700bc116802d06d60bd44cd80c90062007c092912524b2224c62988a124da00b400f836b024a02fc1a280c7113a229444c88bf02a622ec7f79275206e24642ab81d724c53fbe44c80851fde087431288c8a06f0d140429275123240dc2869038923308ec48c52758106021472e817b07623a8a629c54d09a2390436d8e4b0a521c0c629525991264494936836b068a228492c88a4a4db0224042858324d944961b588b5224a228245ac893113a043c45a5125916a224c452836b068a449492cc2e1113a22fc17e815324e944961b58089010a15ec2c088c505c20d1444e82fd0f9a20948929259117549fe275927d85fa49e63e7882696d7020c016801f010a2dac0c9526d89a615f2818c2572061373e266911e9337031c6e7497f92fe1c544cd52658c0a1b02931c083010a407c7cf817b1e89497e12b837f0c6a1f9e42b87e6a4bb02fc16a525981120214929c4d90afd25ee38d871912f549463f187d2a49f1b6c37b4f6182f23d82822cfe3208a05e47c6524b83e208ba924c053014548fe0fb81f90d8148f603f82a3255d374e1e18dd2a47303dc62d523788ce2df4919c585223548b6040849b100d489e11d81e30401489619c8140a43f16c42d5521b81d60a1c051521983660e140b4521781da48560d780d0a42710dc87b5211886e3f72907c4a908454836142920583d609aa901c1af07660e7a8fed1fd24061c4c38b8ca0a40735c43908ca4a3ff1c4454351fd8e321c4438e8ca2a3df019c8f751f988e611c479451f3a3e60dca704ce09081147ce0d781dd0aa207548f8c58d0b7d47be035852a864b12a4387431d863a1a9419251ed807a11cc04851e78ad6113a8f1c0550255477e30f8230a3b3069407b815aa3a703842488c5aa39b458c89791cb8caa192a8e1c0f301ee3c6a8dfc107233946de02984810cb6028a62dc06118b546d613c81e7257d46c602c8038a35b17748d3c6e70d81466e167865d01320a728cbc5f70cb2196c05351938546079413b825ca3231a7416651838a3645d60d8810102913d7e2528f5ea2b706cc1c2839ea2ab0e1413551518dba0d9c37b51498a92153c201514781d6028a898c18d0e0d44b62c9809d03354496263853109d544762c484fea23713642bc412f81f605a2094c12f004204a27dbc4d309fd3d7e1e5841e9317014c23e83c50805260e35e85f682fb05f44c5871313053bbe17283889cb3134c2824e55841a0c42729c2e5062139461fe85049c9f1ba42964e4d87ee392e26885029c8b0fdc2834e4189a2140271fc2e3061d38e61fe85f69c63460c9534e2d8cc618da4c3c5d50c9126062c2845d0aed25ce03e80811c4e13244b2c831104213aa4a7c5d90bae00e24a4c4d30aed05f60be8e2d130505f64c1817d1066215c32f8965130225cc4a784b5129218ac4c349739c6225cc715c6f912d7162c3b64965810201fc31b495b839e072406848ed82420c420bec9831c6225cc71c896512d605f44a785bf096a25242ad89868f07043c0bf417d930638b40be87830aed05f6358870f02fa1e0e22e84590d2105f671889730d621c3c32f84c51c56256c03e808100f601fc2bd8e3f130218dc42a885b0b8616fc4108783036e) (q (ReplayFast.packedGroup 6 0x32c0608e769ceb169c421877292cf1bd44a6c8d7112b1c6446844bb912a10c444684271d0e007401584bb080613ec44a897d00ce39d4288894d096a259a743c01d084e00ac25d888d1d721bd420184f100d6019c29686e906e201ac033888d084e00ac00e84bb080613c429686b309f617cc18844bb9d722234213806b00ce12ec27d86f50ac63a1c35b86ad0a593a1e4468e8b0975254e23f84810e0d12ee4be8895093e3ae4446842700ce10c473a851107fa12ec2d7914489773a1c2f98e7b262a019c73a81a90f4211bc02e84bb1fda036c72d847f12a53fb639c84c0897712ec7f64e8780f6020472d847d1d0d3fb60348e7d03c64c540338e75035201743b088430b563fb43358237264e39fa7f6c709019a17e433486951d19225644a806b119e223421384fb26353ae6446806b1d7213ec7f5ce8108623f7a75cceb9084e10c4740886726353ae6433888d084e01ac7ef802b003a3a2c20149638d7e1acc2964911885a43da446c88d12fa01ac7f5891112c63ae496f8fcb087641cc21b85b71fda442275cc91112c610bc2188eb892c7032c060818d03ad2446013801d0b1a1624093488d92fa402c9948feb111a24444b185bf0196030473b8eb892c747bc21385bf25d1244603591ef00ce3c2c74e85b10a1a16fc4b1488d886210ec0358fcb00ce43b480b8437092a08fc15291090be63f042df891120e616dc4468880a627037c11f82a5100e316c39f800500dd4c4647787069fd701ac988843108763faa988c06b26223a12805c97d23de01ac033932720163be474c93131df9402e8f7806b00ce402c87e90092667143445b500ba3de019c219900b2663144445b532980d64ca4218843b21f94c9e1d793269d7347bc0338eb91d3e16dc2888962a5bf47bc03580671d6e3c2c2dc8e9d0a1a258a4bed2df086225f2997c1e70cd548be2f78706a21f0aa49174dd78476375a4bed2df12fa443a996c2af047e42ba887c06b0876443a96fc97d25bd4cae2c58402a65301ac77c842f1df91ef63c887bca6474a34111529b846e4a6a98ec1a103854b7e96f92d4a6174c1c3834e8b89f64c2a4bed31d1d16109c015801d26462414214897d1e114c9e06082d8a61717bc9854ac5958a2022771c49300ba4c9c771807f0552201c3a58653019a0304015801d0cb2196c2f880a308ce3b0c7358f0504f611cc04953278052196c329826ca64b02f44715323a63a01ac786531d886e4c7474553218e3a229a98fc43120e14c7603c8427086201ac015801d221625f627d897ca63700ac00e897ca63336348e25317824e4bce32c912692fb100c32c930a92ef25dc4be49118196030403581d703ba05cc0c583a912223e5a7f6c5f3262e3f027e5c06b00d24bcc8634fc18876427a4bbc71912ed22560358e8525f601a47e585f3112a3f02745c06b1d163fb298bc23b12013a2e2188e8aa62b01a473e80c1054a4b8473f53138a1e22da988c42f1d114c3e2d792a0a61b1aec3578528a617009c00e9127024d4c2631685d30bed4c1e060865b05a9225611d8894a60b235c38888dca04b163c7204f4d9e9a40940bc8f5c9e9b05ec0ba8f4c92a71c1c32c8952a473221c4034e5189a2163c7284e798cba02742464e778762077272fc1a52471397672e8e791cb605dc73b4e5d9cba397c0bc8ea29cbb05ec0ba8e5c911301ec04088891cd211f477d5303a5fe3be2205c019000e102a980c04300e20f8c3fa8740a5ff10c421b90f2a5fb161438352fb80d64bec21884371fcd4bee03592f99d0a10a47414e159c2a024297bc65b22b14bd632d87069ff3143c7fc4e0d87763832857c06b00d23b5483fd07f048a42ba979c06b00d24bc6217843b1da94bb668982faa5d708dc11d8ef0a37346e416452e9918222b429b88b6a5c71fd41f052c9912a4b2444f52df80d6019c7898ea10a1e3c3296ac06700d614ac45b52d38dba1bda966c58702ce0652964c21d118d4b162c8859308054ae614282d0a56f161c38352b5a4f24a9a958c8c7115a101c45b508f847e08ec84752ab847e2252954c65b041a4a8e4c1830aa543234438f88c0a53f01ac77c823b2131313e3a288010862313a94dc2a50cd522164428222a5331aec35f81faa4db161c0cd519b877610ac204517783c60ab41114d31897a34c440a5125804a00ac0188037222e140a64dd14b083d325e254841e85130a2416a4c8788fa30be1e28464984303d40bc815c9817463c1164ae78ad6058209dc1a501ee04ea42fc06103524aba3d8c3d30d810b1606080bf078a015c01c42c1810218c40f382c50cd6088c42f87a305821fb433e42c595ce09743d892570fda4b64162867c95cf0af415d91250cf924fe20080550bed24be2a785be90af074c2e14833832e383c07d919c8d4b129c32083d308cd1a8e4ad8dc08d43215c419437b8d8e1b2436586a50d461a8438d87190e3a321c42d87eb2336302c497893f07260e3c6088bf30b02446c0a5837a927f322c5fb858122360e640a5837b185d24be5e2892f127e325c4a08bf70d161a141ce839901a2326c617837906f6095c0a5815317322b9c04a858d12b6065a497cbc507260e541c78c1d125e24b45f9868b0d0a0de41bd80d11842095c0a5815303a62e4c56e809522ed321e643919b982e0e4c6474c87a336302e6058393190d466e5e292992536) (ReplayFast.packedGroup 6 0x45425d806700d6402408881c501c24a8487f81a9092a16f4467828f21c20ecc0dc8706851f01ac03490b900ba08fc1529238838b019c0358115201243f48f7933321fd045608884bb00d644d40e28115087643b208ac1c5084e045403c84bb007e01ac467828f01e60a5c7e5875d0e821d8c4a98135818200ac00e80a1080605cc09a4297807e01ac7e5823f0eba1d043c885f31f820a5c21d8f96852f078c13e8202851f01ac033843b202d071625d8079022244d403581150be625f437a803f021a019c070806f0e7e2b0414792ab200e03cc0e283151c1643ba147c06b0be61bd489a803f021a01a4033900301e603844be806f0e7e2b04033806b00d2400c0e28315166606a486441c581960ec41cf8e5306dd045608883b1097601ac08a86f52642235a0dcc0c10cb60b5a08ac43b086e4422088c4bb00f201ac034811120da418408a906703720a3c14a81c50522416411d80c1003a028403588cf0e0e23f42c684b312010716147829500d6233c383847f03890a3e06082d4837301ac01f8f5d01aa06e4147874f011e09d406083af05a10a3e0358f5d01aa01a48309285238a41642f981c5886e41c20dcc06b1eba019c7fa80f3007e05cc7a68027019605a41bb80c100d60ebc90c906325de01a4035906103ce0aa406a807b00ba4afc3d587af250a1cb43a991c510c241641ec85f320e1045603c806b022201a483084bb0196009c3ae82a50e7e1cac08a817303723d747a6921902d2418c1bb91b4837301e425d811100d604540b9806920c21d743a39235054a08fc06f80c1003a027c13a8c4a822b01ac0338ff501e6043403490610eba1d043c887630e9a00fc08984e500d201ac830823f01be109c060802b003a00a421b931f0be6100c82c846f03c602441018f5d04ea09dc23f809f20c645540ca411180f212ec035806900ce037408a8111037206848019007261e1d743a2878b075a07120dcc4bb00f2037401f806b00d210dc98781bf0f124a14037897d03721d742f990c2837301ac2f990e8826b13940894111822a12ec06e8079007e01ac467810d018201a403381b9261e044485c900925424bfc0d0828f0b1a383c14b929e82234c3c25d84370372045403c80dd007e109c02e831901e606841d781bf0f121d945a38111191204d218cc06b119e019c015801d20224b1498541b9911e045603c817b02e612ec06e806b119e0304034806700ba007421b8b83022a400c79f90110142027c23f847d04ea4c2c80a90071aee0204248875d047e1cfc3a38807246a06e41634115804e05cc0658079097610dc5c1816b02f601ac21380c100d2007408a8fcb1ee6430c050848100d6233c7028706822b068403c80f3019605cc01384bb086e2e0c0b5843b02ea05ec06e803f00d6233c213805d1b1a3e4c7cb8e0526163e0c6bb875d10c61cfc3a0831b06322b0490c88691ef601fc08a8977100e133c22585d107813816015801d0b0a13dc2014d8d81820074050809f0cba032c013816b0b0a01ac46787069aef01ac01382a50552486486a4b8382ea05cc03588cf018200747a6904912a602824bed32d00d642bc445c23b212512ee03580791df212ec4458eb7254216bc03580671d3a06840798137168e1e2446780cb0182007407281bf02e605ec0ba8e6d1d52028404f8e05227125860bd896092ef01fc0f3872892c3035c048488b9cee01ac0338e9d01e625842d781d11e1a25dc445897d00d6019c74e81a9092a01a476a80cb00ba0a94073927b0ec20c5442185ab0e120e924bbc06b00ce3a7478681a9092a03cc4b081d10b1a03044bb8ea900fa2e0c89a8eed01ce49ec18a91f2970701ac0348ed5054a25f689a8eec92ef01ac0b980691daa233c02e81851cda1c1c03d804501b617bc7818d85226a1d2c77682a5100d258606580c123c919de2c88e40897701ac0338e9d097619da446c04502f2044a3adc02b003a162499544bb80d612ec2848ef90eb6155c4a6475b884e35da33bcf0d0a1a3c2a25dc06b09763be231fc6bb0a0912ee284806b084e4ba433b8f0a80f301e425d806b1b1a12ec03c863f111a25f437a875b12c216dc4bb496180d622de75a84291d6d1d6e03384bb25f62234065863f0182075c213806b0dea45142b284f3024214b437483708c7f01e425d897d019601ac033805d005216bc45b8b831d0e258474188cf1e063adc74e8e850e0e06a43ad84951cda01ec02480db08ee44d477682a51fda055434e827504f23c3c772863f04d93a0e4b080cb00ce09642148e831d363ad40d487070eb639ac06d8ee3008e17c47614e8780f212ec0358d8d9df235ee2148ef6970712ec4b081b70b852586013801d0b12163409392fa84b30334065806b00ce00ac01386b70d5a1bf43d68b83233e14b4288825912c1230638285c2916f01e425d806b00d2217676a84291da501e621b8078851f3634037428d8dca14b203cc43100f212ec446897d084e01ac03390f31fce40440d480e1092a1bd446088b720e216f4383828d00d601a4861930721d208fc152828f1af6088a146c06b00d2430c01481e703c6437484e828d10b90a3e035806921860a9402e928d23a2493491e807b21ba3e4c14788f6916f01ac87986f51fce06dc45b85090ac613e42e148b7804e007445b85491b82049a460c06b1cee4c7c2db88c09cef))) (q (ReplayFast.packedGroup 6 0x18d298dc5390a86296298ac4d120154c3e52e853b15150bce17882f300714c2e04280830331474e04091d2a60f17640fd52fb83ba065a974c71f15754b7e391871f149d4b56547844914d54b16553872114914afe1b686f6a5571c64553529f869628727f3c7130e2a3f9a94dc6ff05e21764360527d8e26498e38a8aa6a47b07fc17d52398bb2174c64d52278296447a90fc4d10a9a13fa909c4a90839484632c90e0a3e707bc10951ef878a11aa8f2c829106146d6027809ea3232d143918b7aa2fb00d401281248bbf177c36051698b421664690514584da0e22893c10d24b106e637286c081c7038c0dc51118b06134c02c80550a0943fe37f82eb0dba1b0287bc4c921df131c68d50ed86920bea870c6ff224d4356074809e9e8302347a050c99e5642be2888f30a11f0504296507fa4fa13ba398c2dd0da61cc2839c5cb0ce217f2838c6e7068541b62ba86c08303022c0c050678dca105c29150638dae1c3a830c051014d1ee62c387b88f630f443d85059898a13aa824c05101412eee18f8bbb24b140a610e83dd216d405e8c58e86a02b0f2c25284668f071e0c7134973821e25ca668ccd10a55402e37c86e10d813d760628f5ca0131b9431148cd811200e409288cca00f033c1d25003a2fa0dfa7facff50e3e1c6467e4ff599f61c6c6864d119a221c4c3888d0c9a23343c38c8d1099ff33fc389871519f533fe687871f19fd3f967e58fe50e263f9e3888d5a9fcb3f2c6ae87191abd3f2e38a871f0e3635c26acc7131ab1329638a871f1ad9323e64787210e3a32463918d5a991f324438d8719191d3246650871f1921324e652871b0e3a1c446494ca5994a1c5c3918d5e994b329438a8c909f8300cc1394fb1819e3d727cbc035004a04aa7c9c4db00713e0e36f85d30c453dee2538f5c9ee71b7c3114f6182a6389a7aec273006e2df27a8c53f0a82331a79fc6bb0d5e148a787c1b1020205aa354c8752316207c17e86a909d53b961eb85f69dc716847714d019a02341a771c40722213ae69088e809a0319a46804eb79d6e0d4c1a38b2e9d6f2d0c1a48bf69d6b198c3388cce9d53198c3388d4e9d3f198c3388d029d33043c4dc4e8b80720bcc73bc4dd0d81341608789a28e17039c385482da4263bf23c1c82d0f0521563308d048bfb101c2fe46399096215431c4ca399461c843918e769947328c38a8713191d328e651871f19251d8e3b18cd29d0f0d2c92c4e8587fe3a0e10785f69cf306ac0684bed8e322faa5f4cbe90e261c645f64e779aba1c5c6474e69821e26ba4dfc34b06ae26fa717cfb10b6e3f92705c1f104e52fa65f5871117d1381629e853f0a6232e26f7c53d0a6229620edc1ab03b537ae71786389bd306ac0eb4d3181c234c2419c58d10651d7e070875e989f0384627425f8482097a6f0c0e72321377e06e81be9b8f125490f486f835221ba30dc4a90c352a6e24b8a9a84a70384129431b8cae0c6a446c0f511193616120908e95cf069c573498d8b0a2632622c041244d2be606d8d84930f036c6e3487f81ca21fa43cc49910f121c6155887090db00f443649618b12498a194c1f306510176075805c92b301144b049558b2639e24a8c1ad028521860da8c4484c30404130469f81aa218212dc07d0df61bf40408deb22c637a403f8de125ae377c12d8def0d6a1ab434f493d8dfa1bfc49ac1b302d9096603588cf04b2241248dc653130d245e30483189227190c57c48ff88d2119c26988cd878a141242dc5fb08151ee60b385790d7e0e22353c07d00fe38ca140c28111a51a7e2fd862302f90a06140865311991a6e2aa85be8c6f07446e042818d3612d438c82810cb6244c315891a8503020403d807f0d3218dc42d87b90d3e0a0234dc07d010201ec03f86530cb619644a88955122e23fc31b8e2d0c721a9c34d82810f661f841bf8721126a24f247fc07b00fe216c3dc8281057a23fa49ac935071e25626c6c6d71aef155c37b4cd193121dea666c71f124932262a584fe86530ca41184c4b83d208c25c1c0ab00dd2c6e35f834292fb1cfc0384977876247ca442c4a70c8a1a42205c40b1109259e37084d90a45240602a812c80f301e47b0902891fb1624280488b81da1712444c6e90dce1082431c76319a2198466b47638cd2198c666475d87120a148b444bb807a12ea3a9c4d30af11cae06d849702a917462ef803889d30e241d344cf8c1a325a25dc0d51635112e83f823f11150f661d18df1073d0f0608091ce875b19542f0845b0c910c6e133829a86331abc35a86bb0223463c117405d850e014c04f404b80960174088843100ce10bc74f42978b26066a02ec05d0097259c02541c5899213a20dcc1e3253504d618a915a80bb0444218805c80f305ec0ba8f5080bb0174088850f25a9017608891ef26623c4a025c11100f206e42148ef700ba012c2f98ec080bb0a5c09a81b900f2019c74c80f3022210a477b81c50ed601a4768886700ba17bc2f98ec103c61ca41df8efb05af11e438342978372109c994811108523bdc433802b003a100c147c4f7245d04d60e2876b0ec606e408884291dee01e40338e9901e6109c03d8003111239a42378134838b06e4088807900ce3a6407981151dfd06e62188110822b06a42888136822301ac25d811525fe01ac08a84bb00d242e407081110e7e47142f990988223) (q (ReplayFast.packedGroup 6 0x188a846c08501064232a06c0830112122aa05cf5f0905502609e8526a80f04f41a15405a78e4f42a01c6b10d66042aa00c6b30a4d4ede90587409c1f0744707535388024eda8b4c1ab2339381602b812a9a3745a468d8d3499e3136c1ea4c798dd24d4a4fbccf113ee381463c53ff93ae1c544e6531b84224c6a9fec35114214fbe0d783a484ff095c13f4897901e225c3ce52fb87fa123286bc3f109aa141273bc6e51ced423605f80c725f53e1e04493ee9eff1bf45624f6d9eda435c7c3827b21293db67b6827704fa3dfa7b6cf6d04f24232562d3c71f1d0e6e4078ac50ff505960b2839a9f1f13647c7526b8e0e49ac0cb53fb84ae0de29fcc1b10285225e8eb889704f2202257cc04915f14fde0f58270a7d31c449f453f585ca0c329f9c1b3233938860198e20a7e3065c6cc819aa7df0f1401c53e9a7d2283294fd29f14054fb623585d7078a17da9f5c0f3026d4fa61ab89d6958b1bec8ea8ac484bb18c412e53e790d614a21e8c3d108c94f961a181b502854d5e67c93d126ad4f8e77e90e5047e42f24fbce0513ed4f862b388eea1df144472f4cf985c63e3a5ebc4e10b0e2f5c2bc846702ca452a67accf521de33e29efc1630af14c6e89493cb26354f7637393c70d814c6e08b830c9d6f00fc038485190a218d264fc3c3279530ce6198257193d361675b8ec11b0a41ea987d31b261d4f6e0ff824aa7b307fc94e53d786864f5608286c0a7a7030c1d153d18dd239da9e7c11700712eae0e28baaa79b0dcc18553cb85ce0ba401c53b787e24eda9e3c2ed278d4f26067841e8a3b147428b86c0a69713645eb4eb7a6963ada9e3c2ef00714ef652b853f14b90b0615682c0a627018c98953b782424d3a68dc59b1a354db6189831105c60dca9a7c93106220b9c01c534b848a08dc76852bfa76e2942908c6e909ba0bbc36051ad813a49d288ad36d152e16845454def9bde4d3a814caa10b2e2a5275bd0ad1b0a3ba26d7c2f50d8133c65058cf114a131e61ac89bc98eb2944511834d13a931ae09f8e4e97e303f407f86c097b30d4c5294bd78b0e15da5eac2df05ba2fc23dcc1030a510e6e2708578868f1c44635402b84ce1ee49e185d50cae099c325864f094e484423283d1078a46b42fb820d03fa00ac01b8daf01121bec9e3868507364ef4116809505b60a7415787070b22323c31592bf0dea0d1c38f820d03fa2f5c75b8c74868f0b6c5ea902917b22ffc63c8347222940a660b8b79198e353c6708cfb1d6e40a295fc6b3041a4afa63acbd7269631ec6008b5318ea33929a5d34b09662ff46678c7516992f5e5ed84b317ad44565ff8c79169e337c63ad115255a0bea5ecc4b518e92f565ea8bd9096a2f9a9e3d3c31b5e328a8d6c6fb05d60e648d68694a77b1c34360439b873603426d7c657277a36bc1338657013a164c14f85f309194ef62c390b49b5f099c2ea86570c9e192c253808908ca00ac1338657277a36ba9e2c71922314f0e32b93c18df64efe2c68706a77b0254167829ca7772a1c533853315294ee65218a3f0a6629129dbca430a6a29129daca7b0a6a2a229d9c4df08cd4ec63898abe8e2f4ec4390871715794ec6527871314a54ebe5408535151d4eae9d58a80a7474e8c54253ad8a8229e29d5ca8f0a6629829d4ca63274f1c4c53353a5996e1c4c65d53a394ca14cc5495011a6fe294274dce9b086240429d0c34913a945e62c69178a73f0dec37746c58d8a1b24696539d8d8a1b2c61344bb84fa12ea9cdc69d1fd94e6606183a4a72f07246e053958786108247cc4a711f14e4e38c8ab4a7231c643888abca71f13242638d1896c3131c5b04b998e3a1c645cc538d8e321c74527538b8e32341a9c4c719174d4d760b3935ca70f1c8453145fd8cc217f29c0d3811a954e168f892de92ef16342e041cf8b1a154494485c1039e25da9c1cabf0e262aea9c0c7131a8d4dfe3908aba99eb13242668cf48d431a8488f45dd8dca1b042e8c5dd0ba14df61f68504a6f70e3c55f5379a58212f29bbc72317354dd6073869d054e49829b9c8730ddd4bb616e834b25d94d7e1b9914ca68f49e427652dfa68e4d7c96f9347871e4b1296fc71f0e2a2af2962d2df258923e604488f89d533aa49a38d5ca6e3052c0ca4e418a9a39029b7c591243d4db62cc859b15112ef63388bbca6d7172c36986610bff08742ff53698d4218ca9b3c03709c54d9620a8690a6c71b5c95f53619bda10929afcaa70e262aaa69bcd370e2634ca886c37306193e561ee910d08e63e529aec195032e013c0954c7598ea1c84663535b8e422a9a9a7d34f14ad4d469a88a5ca6b3197c831535789b644a29aac4db20154d4e26d86c0a6a314cc545534f8a6e29e29a6c11d04220c42876c2dd03fe43b2432c5cb07ba21929a5c4b7096631da9a4d33d00a606629a3c6611aa545be1ee916ea68b1c6c9935343a5d22aa29a0c38f191d4cfe1c98c8ea67b06540cc80e901454cee264911ea673008c01b8402a34f174c8d3533787de17da99ac53f0a822972999c2bd04fd4cb616e86cb063d38161aa8357138114f65548a650a7a2a12678c35313a922b604180890911012e02588ac995732ac702931b150932ae6559333265932ae6788cfd0a7632aa999c5350a8232c2998ca670e222992996ccc90a663482995c4692653129c83153278e322f9a990c5cb0cc2) (ReplayFast.packedGroup 6 0x1a74073849300ca1d8440d84c30b6a3cc2a77cf1b254b069c7984e319c624a92932c60b24c953b6313865b261153ae21f84ce812b02540cd53bd885210c4783453d8a7a4cd69de93350a8629f29bbc30b231201540934fa1a6ee2eda7a4cf491f4153a628c85150d813cee4f9871113e13cde79b827b04ee3cea79bcf3704f23ff24b2c965150d539e29086c093cb04fc4ecc6e90a4d267e4f2899f021e27629efc58727bd539623b84711e5904b6027812ca9c7204c6ce8450a9c30c544384dd980ae04b20aec1a522a648843c581371bb20572a6fc9bd138e043c4ce54dd81c210ec2618dad00e1536e92591a5053d536600b84089d3306cc1c449659d3228322b6c4c912ca15b2a6bc9cd138206ec4ce52ed820e05a2813ca670e2a29727d4c34913853e9e9588f4c9efb13440dc4f4f8d964bb27a3c1210b224c2a491c4c70a6a13aa490c65929ad247e12b80890106021c042808d1efa3d1c2248153126d23862c487068e6b2484470891f1246112439a407980f23ea239ac0890106021439a8fa7204e05ec7a74fa78112020c04287351f4d535e2c783fd28194f662c691589c8b0fdc64448ab8b1215547224355913a0d5445553698aaa23f24a0c71d0e32250281cc6910e1d407622493690ad9229613d82791f79214632b88a48f6709fc12b88510f653eb62e584cd0e613e7604180870cb60a727a9d0391f3923ae7a9901d02f23eb2472c8e50e4623aa3b4d3d90ed209fa7d2c65911593d560bc8f549e9b3d347d24e6782620c82732ce6529ae398413b8e66a9af09e413d8ebe9ddf031c44d839e9dbb16042be49959d9a18c476e494392861c844ca4ebd810e02147774e659cca3af413e8ede9ce739cc77a827d1d9553567af8488a9a700dc01a82f48c7f163c1fe863f1c71177e37c86df0bbd534604380891b213a0e32d84011d050c6e133831b299f0a7ca66c0eb0141532e2ec82071c71532638d8719182d531e2db81a30385531638f8aa8a987129c34a54c193ea52fe50b810f134152f638d89cca97703cc0d481369c2b05cc70a47c78f8e1f4aa5cc73d109d52dea4e8aa28d9f1b3c6ef54b594121c4c50654b38e3228223f9d2070fe5385606d8ddf08e63852a58c0e11c1152be29f8aa6a22b27fc4d5810f14f140a688a9029155537860738de0a95b0b7c12b837ea957163c3b645ff8da617fa9edd2ad27b5211e42387c4a953188c60583370d81529e2bf87250a59529691f826ca9471b7c342870ea943013c053549f865a302aa4ecaa70c4a1c6455450eb886e43aaa02c58f07fa13fa64ad405007130b626c83d0972f2e5c64a825718593fde0d2819f034e3fda850c05f2141526e380829b0735428603080651d391ef60d2819f1d210b1e24984972141080606f82a303ca010413b8245058e1ef4100549980be037c151815ea92f1c140cb54958dfa524e2c18706a92316042c6816aa91f1c1414e548da3ea16242a4805709fd50ae17083789233133448c506d8dfe41b41c4502180ae04927a4d42b1e9205e4810548b81f603fc2bc54898b221412644c4d1191150ae0bd8f489e8b05ec0ba8f4490b7128442d502381aa01ca7dcc6d31f5f0874a154f5b8b1e141a7a5cf4b02f205d47ad4f4b9e9605ec8114fa59f4a3caa7cfcf9f1e413ea67978fa902ee3ee27d2cfb502ee3e927cfcf9f02ee3eba7a4cf5902ea3d22a43c719165d521638c8b38a5234a44068548386120edaa38c04128e152060208070a8ff3884092547d81ee04daa3cd479137151ee5f88124a8f31c4c4da547781ee0572a3ac56902d551ce91f826a85130a243834bc98e221c645e45471848a01baa37c93d0f3151b601e8070a8d72994a34c71914c5519e2878a58a8cb02344f84bc997920234676546380b20fc401c51c180fe01f47a34de1854e47046f0545f806e00d4a2f5461936e1c644da545f85ea30aa340c1a10d022cca6bfc7f90ea92bce0728d7e95b72b6c564821d15e551760f8822ca7f304049fc545b894a0f2c212545985c60d9402a830c94a7294c55581bb13712c7e2218b1ea86f194ca1b54578b0215e2a2ac0f90289514e0da8146a8a3043c92c51b981be46e4039544f82424622a00c6bf28011db637d876ca89b163c246544b86ca4622a24c3651ba94bf637e92fca88f01647c35445835605a28dec1af2379053e02f814ea887463c11854418c2a374aa1fc21327ea09aaa1ec03f01ea05d406e943b82ba4edc0385439862e0904586519b835214349f55041893e466a6efc499077e10220fcd1d504d607e432445b38b66068c6ef4d75835235d281fc6450d253fc681f8ff10a224102a1bc5d50c951d4e2c18752a86b037c03954338e8a01c2a18c64508cd50be0a992c6837b03740de928700e150b62888868a8570b8418f54298d8213cc188542790ea207c8b654258cb618fc2fb54238c3e08ba627c493189d37861538de09d0b19747424f7b8c8a3dea71cc6591c71263632a898ca843160488d41658b0e05927dbc5831f6d4c6607c89509c77162471d448781ba4c62242c4870e0a1212a0fc1a127d5382621b804300e11e7e3cf874500de001c1114869989e10c48a98869002e00147044e5f80fa397aa0ec5810b85506e02b916b024d506608792a6a82f015c201541585d20c32a09c1d328230e54068540f84e60a7a572c64b15ca)))) (q (q (ReplayFast.packedGroup 6 0x3ccc05580f1006601b46c98f3129c602c41d391bd074609cc18a82ef1e3a0ea41d786430b6e4f5c1a086811e3102c61568f33094e3cb42548f2b077e3cc401382a91e460a9479280bb016a02c40788035004200b41bb82f3070a3c6c2b58ae70ef21df410b84550c5e1d7478f81e30e59538e1568f33094e3cb42548f2b077e3cc41548f23054a3c9405a80b101e200cc344826d04e60a141bb83851e3e3c6c0f18ae70ef21cb639680411cb5538638686430d8147368318372997f129c32092368b4b109c2d88495043e206c42184bd08de44bc21f85691e5210342d344179ebe396c2d88495043e10fc7948e09081a1cfc3a488391036169c3e1856908de44ba206c06b084e16c410f81a9034e068c78c8f1b1e3a02140808e090e92206c20684a5242e3c9439c8509082e129402185b1092a087c70494dd0e7e1d2434e883910363ccc3e1869508de1c2489785690b491ce603681428b47017c24a821f2a5107d60a18f1883e750d46c98f3103e607d4a748f2f0b623ccc0f88f23055601fc24b821f006e168c20f9441084e3ca472d805f0e72473426c918f0a423c640d495288e73125c79694e5081a18c41de94e28b473ccc79182ab00fe087c25284151e5a19443188e5b0b62125c02f843b198a2f14701886319ae32fc26185a30e7150d601b842528b6531c210848f1e5a3ccc79894351e4207c47918631088210fc7978e5b1e5247e42d883bd29c61f0aa1acf31091e50d26dac1a31b6950d62138441087e3cbc72d8f2923f216c41de80430f8634c4409823b1b3a3c7c22881eb0c623c8a900c39305b1397e6bc8f2e9b4708fca1a44a3848e3c7a206c21f1e5a539424884bc86670374038425d89420194155807f04ba068c78e821b25850976218821f09420194155807f02be201c3b091530e7e201412e840d0bf63c848d282331e3e0c54020807306663c6428894d91ae9103603f82ab09420974032821f255e47443b08805086201b46d19521081a3c6428483331e4253840a3425d80ca087c3b08805086201b46c985f92a42103478c85090286051c1778105234d086e1d4821f07663c740d192011af904e6155825c80db396c10d8427043e04e4795806d1e42033c21d84371e5e3ca46e98e1d0c1a142428d8f311e663c6425182ad1cbe549210dd50d0435547e7048f288437396ca8f821a9b1f1c8443f421b835e3c7410f81391e5601b479080cf04363ccc3068dd31e5254b41548f23110a3cc470494e50b6e363aa97c81b097954b606781391e56086c799860d1ba63ca410f806d1e42018c0ce9529a49a4a14704421b843e086c0368f2100c60674156924d190a4a14a93c23b1c12476e78f88818be63ca210fc0e11cb5086e72d952700da3c8410f821b23b62202a93c5f902723cac06795271ba63ca2a93c06d1e42018c0ce80431c12549c39f821d1582201c03e800f1e362ccc0d88f18827354a409c552b88523682a94d0af035e3c7424980e510d2396a251c49f1e56128c24d8f331e5a0f2c26751dba3b601daa93c06d1e42018c0ce92232a3f01f4a9251c3a47e09ca6d8c27316fa0ddc6d850c981be396a440c1b50366547c78c406d836a01b21cbc615045d01b61cb806d1e310e5e0d78f1c80db396c03680dd072e3ccc12a81e91e3e0104037873f158206740d990c9238604da1cbce5b01ba01b40ce95151102549c001800500822b4c78f82a705563c941cb8f22aa4f01b406e8881179654960d98f1aaa471dcc402840c80db396c03691a504663c7c123832d1e4d01b60368139836a3c62036c60f1e66185479584a11cb604e40368f308273396c061822d03d23c7c1228f2505b2396c1238f27048a0ebc792406d9e56144479985f9033a0c5409c8773100a5484207806d0026005c56982a71e4a0e4495d55218a221032440c31528ba3c8c155807f045a07a478f82331cb6220425086151e55547e5828f1aaa3b0a1416a551b862a08b21cbd1af072e4832a8cc0e1029d545e8578f18a193183c28480372192531e2548424a3c30aac79982a31e4a183ca874333a34a08cc1998f1e838303b40e04d7d81c2531a562c3cb011201ac6c9865f0c2a245c925823328b62b148e64229801e00446be413b8452478409d470b8d3a1c2aa8ac4a31e610b0624e82c0aa270cf478c53d582064f52a88c1e5055208ec111550faa1a396c0768f1d2a1e3c84a898f2b2a2208baa89c0ed1e3a396c06990af10d154460698e5b01da3c74a878f2103e607d401b81a1018a364c20f842529d2109c2848f2f29023cc42dc873f0e8a2b0441c878b027216ac98e83150e120ea49cc550f80fe0aa411d88812a1b125479855078a121444a834bad8352069c0d18f191e362eb478e550b9582542c18a833d02723c62a85c60f046936d624a8db4aa1318bc1394333848e08ec79383331e4146c661591b0a8e301a46c9947100de3c7c01d81e9008600e46158f2885933c9412280e7054e1a7492582c904ee3c8aa78d4f10985541e0a48f18aa0b127c798550381c201caa80c4311cb553c621884a10ede1034a78859d1e614ae606292b8a65f01fc99754ff862a53f679194fba2b63c6aa7cce5b01ce0ab411f94f78862216aa7ac2a500c619ac957926103c2079c42082751e4619f48aa826b0c5e0e048a248bf8006004445f54f3a8ba3c8aa78c013054e) (q (ReplayFast.packedGroup 6 0x42410b4255aa2a1a02113c4a51e6215ac7964217884e2c42058c1011e364a94016802700da02c406882271e3a085c79981c11e4a1a7424b85b501a6095479081011e3601f424c94f4844f085c799951502023c6c0cf849908aa3cb410b8f330b6a00b4013806d0162034406982551e42018c03e80ab01e200d4019815f255e48844208227265e1a0c791862f1b61126624c8f2b0162040478d807d015617e46e98f311e52168c72d422782023c6c0cf807d015600b4013806d0162034406982551e42018c3b0881b09323cac10b8f33006a1c2411385f90cd2107c213887f1e61089e12a8f2100c6040478d807d015600b4013806d01620344069815f2442126479584551e5a16d4082810301e200d46c98227265e0c5479183a706ee05842b48b7d0c8e1b0429086110849126610b8f330b6a00b4013806d0162034412a8f210156126222ac2171e6616d4016802700da02c406882551e4202ac22a8f2b0933034ca80885b1cb5115622a80b1020a040c01a8d930932109436f915e8933115438482171e661274016802700da02c406880d304aa3c8403181011e3601f405585091e62069c2b5815f107e16b222ac2171e661274016802700da02c406880d304aa3c8403181011e3601f405580f108aa04f41d38f3106ee069c4068ae688ab126479582171e6612742da802d004e01b405880d101a6095479081011e3602ac0788035084a17e422a4499842e3ccc12a8f210bf6126210bc21701621a546c9806d0202040c082861909d23cb410b85f90c2e126479544e98c82191427486c08c33085c05881050206364c9328696893316d4016802700da02c406880d304aa3c840808f1b015603c424c84559e62018c03e81a7044e057c18a9221074e0ddc57342178b6a00b4013806d0162034406982551e42018c0808f1b00fa041408180ab01e200d40198d930e121c343608f31034e1884796849b0ad6057c3b09221107e085c57385ad06ee142422a82731e464cbc2fc869088ab18bc2ed8455298e0efc79545b5805a009c05882551e42040478d807d020a040c05580351b2616d47958b11087e3ca472d823f1e4a485c78e819f0b463cc22dac02d004e01b405880d101a60954790806302023c6c03e80ab01e200d42da8f330bf653e42508f25242e396c78e8241033e3c9c0af92af04a60cbc6dc83af2442210479683772732058438485690d0618bc5be45b5816204140818d9324ca16d479186950206041493294e10d2116d601a810102060414058802d004e01b40688d9304aa3c84932861901a6018c78d807d0156094427486c11e62069c3b082170b6a3cb4310c6410c4113a6386834109d116d61df856b08aa18bc34840b184aa3c8403181011e3601f408180ab091e087c058877d0cca3cac4378f33094e3cc479681a70ad65404916815f102220fc2da84c3158b1c4c2d4486fa9f23c9472d82411e4e0e246dc46658efa0954790821f01623c8c0f381011e3602ac07884a509523cc47968f33034e15ac318866506ee396c120823f1e4e36e4792477d843e02c479181011e3604143be8f2b094a12a4798857f1e5a3ccc2b5863112362db23bec2551e42087c0588f23091e018c0808f1b00fa02ac078806d0efa3ccc2538f311e5a069c2b5815f255e488441f91d115ce2c341bb8315074e1c24633477d891e040478d80ab1e6217ec0d3932e8163040478d92a5091e031412a8f2100c6040478d807d0156057c3b09221042e02c4799877d094a3cac79894f91e4a0b6410d8e5a8efb040478d807d0156123c12a8f2100c6057c9108761042e02c407880331e5a246c139837715ce3cc2058c48f01e200cc25484a71e563cc4796856b15ce0efc058462196fa119c2c285788c33364c798849f09363cac79694c7197e539a12ac33d04a902d630c86210d8102c622a83772a1102ae0588033045a02d479580b1017602dc05580f100660c5419e8f19045e17e472d8e0d16663ca48a985f30e8a3c7c21894808ceb01045e540b5816a02c46c986751e5a1df44378f328efb00d401991df0c3e1904177877c90df19d479680b100422b123bed3d1298d1cb61c28f1a8ceb02c422380330cea1a06a118f328ceb02d432f891a84ab00cc11640b5816200cc11680b1016a3ccc1558f231c160e1478d8035005a009c01082f306ee03c418a833d1e32042c27082551e56458c7988f2d15ce1de45a38b0484ab00d40168027004202c405a8f3305563c8c70582f3070a0cf408584e107160a9c79282551e5a2dcc5be4255806a00b40138021016202d479982ab1e46382c1798385067a042c26e84e11e320c5478d80f11e6215ac288886f0cea345a05ac0b100660952058c0ab01e200d40108027005a3c8415682a505523ccc7928f230162396c05a837705e60e1478d86810eba3c7c3488f310e5a13845be8f2d238a4edc573472d9b264992340cf311e420aa479182ad1e661914796862f016a0e1478d8377054a3c9401680b11cb6009c90b8f1d017602dc07880350b6e15ac57387790efa4a1410b884308aa169c00483bf0a123cac9098427066502d679082a51e4a01b401680b11cb6009c90b8f1d01a20aa479182ad1e6602ec05580350066364c139826b0c860b3c1cf83a305de4f44a7086851e620414a638f19285a3caa058cf2105523c8c1528f25055a) (ReplayFast.packedGroup 6 0x1cc79086150c4101ce72d807304823c9c9708f2480e73c94014806b00e601b40568f1f01623c8c887879b24ae04e410d81f51e59086e0568f1f01623c8c7928073221e1e6c92b8139005201ac036844701a2241c303860d0ca23ccc31889088273079c154807f1e4a00a472d805f091e12942548f311e5a3ccc09c821b25dd02c6a8e8f24815b3c94014806b00e6396c03680ad0e7e47aca8891771e463ccc2548d9a815b396c10f91c4805302b4795807300da00a479680b11e46021c57f8f2105b2396c25688050e9210c410f83af1e4e090403b40b19e5601cc16c80b104ba3c82058c2d904a23cac0398e5b00523cb425687fd1b3a02b40368069122e4a440588aff0ca20e2c7998085055618c443c8f1b04a6055c49b402985b202b4036808915fe3c84795807305123ccc068802904ba3c8c322903f071e09ca12ec4931cb610c410f82a904ba102a144ce5b055a104412ec2410b4502b6795828905b20b540398e5b0752097479083b31e3a1a0479980ad1e6220043c58d7c8d03396c156841104763c7c14286831e45104672d821f29ed02b672d84a70159097616a870529b6183c799848f1cb6087c798825d1e46517419e83b31e3250b478e428985120b5472d841105b20a4c78f82470b470ebc79344119b261c1a144c0731e56396c10f84310512129c79684ad100a1d2403b42899e56396c6c98f331e6209741448f22881b10c4a81407380e60b620fac08901a101ce16a86811e4217e434b80731e5607d4791807f05523cc421f8f2908823cbc72d840d0b4507d621f806b002201b41428d9b00b6104420a9435229501ce34b84270d023c8410f85f91cb6004403685fb09263ccc79887391e4622141428f2d1e3e08ec02080730e7e481c0fa8dde8e733cc472d805f0e711a5e3408f2104ea396c02f86971e5610c42498f310e5a3c7c1428f230e7301fc154821a8e5b08ec0f180412a06080c3ca87468d2f17e43408f2100da3d7c34b872d09523cca396cf311e5a12440408e5b00be0ab410d469780d60344018841e8d0317e49258f230d023ccc3108f2b1cb61a0e12e8f308d0308cc16a920129b6195c347466b80221ce2332c5b71e6113a6249842918c102ae7958f21054a019410f848f002201b4a7c8f33094e3cb47988081077e540405592af100e49348e8873f248a1024a83831509d2396a055c01100da06a478c80ab1cb6377c401880523a21d242d284e88c8f3ccc2538f2d1e6254041df808100ca087c247801100da07c479182a30c8e493492284092a0e1444a894647975a06a4a8946218c4212a40f9c1f3072d188630c806d24fd186611991a51e3e492c791950f2a2516d602080d3066601cc78e824501da3c922d6c23f219231322d2c315028111561e190c909861a74a758f32881f1d247af945b0a12169479842558baa17da114cf2324323c6a0fac5090a2207d210bc01100da050205ac3c329d502c6307927e815700440368d9e80270e5c795822f0bf2183c7999515043e3832008c0111e5654147988033042e3c84a8d82171e4202c478c81a900223cac28880b51e36042408380ab01e200cc6c98d750ee6201410f927b00fe02040098f231e5a103c1c285f91c1608c4323833f0d81085e12a80111e56085c79985fb01623c640d48511015603c410f822924f5095622a8f25042e02c478c806d062a0c5c79383af239a0e9210bc255043e085a22ac0b11e3206a40088f2b0a2202ac07890c908aa3ccc62d8255806601fc0408f231e5a0954322827288ab0044a7c8f2a84ab02d4396421781623c6405581a900223cac28880f118b502d60588f1900fa004479580ab043e124c8778f30815b12b4796401181623c6424c80b11e3202b410b8f21062e3c9c72d950d016a17e418a8061015600d40108027005a01b46c980111e4a0ebc1d2839f043e1c2436f82f304aa08ec78f86070c1a1b0479981091e3601f495788410d0618bc3ae4255806a00b4013802101623c6405680ab016a17e4a868e5b062a01b418b8f2700223c941d7839f05e6087c9978f2322b63c6c085807d09ba19ac64281e3084e3c7c95c841c802302c478c8e5b2a1a02d42fc80ab01e200d4864823f002212a43cf9153026e142420e8427117e3212008c0ab2192543405a85f91cb608fc9978f23015a0c54799825529ea004403e83a929f5095634e8f3280234324a7a82cd00224c8c3df42178c2a02d6798821f01623c640d484951cb600d405a841f084e109428480b11e3202ac078813718b6454c0019432816b02c478c80ab01e2123c2528f311e5a06a4040821f18b6087c0588f1900c2123c79881a9015612947968081100e1cfc01a85090a1a1084797843d1e52382472d40ad815a3cc40588f19091e06a410f80f101561294796808115a502b6798821f006a02b420f85f9083a137428480b11e3202ac0788d930352125493d807d04523c6c7908107016902b622a91530e8a396c0568f21042e3c948648e0928823ca210bc03304aa085a056ce5b08aa454c3a2877123a2109c05585210b5a3c9405682168b5b10fca8f44e989d201ca290c23f1b4613a6003822088ab02c478c8455093306a4798445581623c640788b32842f02c478c80ab01e200d4013802d00da364c06880d301da396c78e81a116662b4c8a9807d00061d1478d8071020e))) (q (ReplayFast.packedGroup 6 0x3c8c78f8f27075e019a007c0050176396c007832d0026128c7934029800a02ec00a8e5b01da3c941528f210052003c12280131e3d00a6002801501da3c941518f23054e3ccc1528f21016e006478c80291e5601cc39f90af2a1501ce00a8e5b01da3c940148f2b0862034c03b4029800a0a8c79182a71e660a9479080b7002a034c06280bf1cb600446c9861f15e20cdc19f93610a1251c4a85873e800b54340024013802a07a411786e7018202fc72d80111b26001e19b8012800b005406080bf1cb600446c980071e420014007832d066e0cfc79382471e3e07a4009c02900263ca2007c0191e3200540698e5b046646bc78f82451e4a03b430a8f1d1e56545c43440058156001c790800f00323c6400a80d31cb6017c911800500822b4c78f8315235d003e008806d1b2601fc040807d1e463cb478d81f1070a4554705919d0cae15cc3834007801e006478c801501a601cc79280af0752001c39f87450e8e04cc3c592351e3a0b340d08678800f003c00a80d31cb601bc0558003000d04ce8f58ac100323c6400a8e5b00220ec40e68f272872365411440af801e006478c80af0932001a055c0190155001e0398f25001e006478c801501a6031472d805f100e493491193130e7e4a34003850900ee088c21384070bf2108c79540af80323c6400a80d31cb601fc03e80af1e463c6c09a91dc80e7003c00c8f19002a034c72d80ed1e3a068412f91dd1e4e0c541d7807300fe01f4a7e407380323c6400a80ed1e3a068406980c51cb6017c40392230e7e001402180771af2316c79484311e5e142470e8f2a801f006478c801501a6396c02f823f047609047928f1f1e4e03b41d78f1d0342003c403873f00e5003e00c8f19002a03b478e81a100fe01f4a7f800e80e7005406980731cb500a60f491b0801f005400c8f1901a6396c0078b330be6454c79487451c1100660148f21042e396c00c8241065e3c9a033c28505a500660148f21042e0c5403391eb161a3c8c09983a9029e19ac00a801901da3c7419783851e4e4fd40c989f72512535a0a7c0291e42019c8f58217062a2c347918839002a00640768f1d0cd614240698e5b241a3c7c6eb950d016e4f4c3848f310b6e16aa099c0291e42019c8f58217062a2c34791866b0dd2005400c80ed1e3a396c6c989c1059e04cc135947303c2145c1108f2f016e1d7a099c38b042d019e00a80190cd6364c0338f210c321b940998f2f0a2e463c1168067067a3c82099c66b002a396c00c80671e421864372873f01a6030405f80111b2610ec2da8e091e3e3ca48d781e9067646c2033c73f002a034c72d952700cd01ce704888080cf005433580d31cb635e4797851b1e5610c403b40198cd60064795851b1e5e396c21d866b00323cac798851b1e5e396c79280291e4208fc00a80d30b5a205424a85b1097a130c22a91f90d3a3ca47968f3303e6183420740198cd61424033873f240e540479280291e420a9472d823f23d600440368493081200642d2822080cf004403681411e4a00a4790866b0a120c5479882a51cb608fc24f9501081a14840048de70f4500a60368011067a050200ac01100da005479881a91e32050c00a80671e5600a479881a91e32106c0a7402980ce3cac72d802900e63c8411f8015044e3c64036806b1b363c8c0fa821f0e7e47ac58681331391089e0fa866a843f07d40338f2b1cb600a40398f21047e43240f980771e52109c10dc3c3083907d60338f2b00d6396c01480731e4208fc864806d1b363c8c0fa85f9221e47ac39f821b0a36397a10dc0ab002907d600a80ab029f1424a8680671e5601cc79080292192396c28d8f2f1e6210ec2d884170b5a3cb440a84bd08aa47e200ad50d00ce3cac035802900e63c841528e5b047e4324036821b1e4600547948043086e07d40a7401584363c8ca8680671e5601ac01480731e420a9472d90c900be01b41e18015249a07d60408f2d094a366a00ac21b1e46019c795806b00da366c0fa928d2a1a019c7958e5b005201cc790823f219212a42528f331e5a1a740408015084217e4a7a40159cb6017c01490c92a1a01cc79082a500ce3cac2528f2d01024b64905823f1e6248b43dd84a91e661a7416683a904363c8c036821f0e120e941d1831506ee0e141108f1b002a089c0b0421f8a1200a40398f21054a432472d805f2a1a019c79584a51e5a02043b087ed108608fc2548f330d3a498413a8f3104363c8c6c98dc70cfe3cbc31785150a32529210dd50d00ce3cac01480731e420a9472d823f2192017c036807f265e49342fc928503e63ca41e181f51ebe325c7968f330c6237841d48d4083eb396c01480731e42109c2d641f3808610dca8140b18c1a483a055c4991e31019e202802900e63c841528e5b047e432403680ab0862124c0f98f23010e03440338f190932221c05841f380e63c8472d8029047e101405581f309323c646e5808529dd07ce0398f2100fe124c72d843100520a9411f90c90163017c72440ad85c60d9c18640738052396c0398f2b015a17e43078f33016207cc12282491e3e28c479341f39cb6103409cc0430082476a058c69d0926396c21890c90e7e1d24903881b29e102b60398f2b00520abc72d806d234a3c7c0208245081a1d1c91a82c9045e191c93f40738c2a07cc30a806d095249fa014cf250052) (q (ReplayFast.packedGroup 6 0x138426f80389edf04c40d08ff7035240aa15fcb8b164a0afc5a24f5b892e1a742614f3989ea450a6ecc5cb0cc24072480c9011bb217da79bc47f1c3514ee29d8a909a1b44646ad8d2b0a623432747c4071e991ef63de8ea303423a3a754cea91aa93cce29a8a829e63129ca184c0f80fa303a797c50d14ed3cb60d9838325d932ee2cc859719753cae96e86ee9e5313642934f27936a043c5044f259f9e1a747ea4b0b96161c4c5834f23942e288c29a8a188e17125c38548a5914a001278fcf1f03253c860c9819b0b0e4fca78fd26d18c13c7603f82a3249921be9878a6490d321bc434424fa55a093a319c4cd02a618ca78dc0c5019e075278cc4a7185d3c1698c85c69e0709940fd4ee98c3e188a758d4050d7638e2756c3f50c593a9e93c91809adf46ec9288d6e9ceb05bc0b68f0f021200d4067841f0a59397e38f8db09cb70db45804e4d8d0a3842724d3c70072178c7f74e09894e11926f7c6bd0d76379e09e810a9b131e245a38a7694f703546c44a0194f6043c5004de189a244726ebc6071ba537463908c689b8f2a144db810f141536e635e87be9b4713646d1432b865614a26d8ca4f13a60d4c5044ae198822b840878bce9b4715dc26c911b0e4a14926cfc6a50aed366e93c82fe9b271acc35c86bf238535f638d87191a3d35e608181448cd719ac2be4d758e3e33aa6a5cd1b1a9535c60cf943c8b6b010c2da4d6f869a3ee26b4c6ff2935357e03f94989a8316042df4bd780662f5a48bc589122d348e249952a9987197497e4cbf8b1e4df244bd209112d32f606a946c995f00f48114c9f894e40fa644c50b2081321e2a58e4c90af162c42b49498b062522208c18b0821121e0c18486990b01ec8e04c6789a25232630c1b1238d316e24f90ee989b0bbc9eb4c45892e4dd25ebc02117ad0b0603182c087371bfc1cd4bad8dfa3e3a1aac35511b5200e40193a2971b0d2c9d04b6d8bae48e259ec34b26592c6e1e183cd0a092c366578cc30b3632f257fce7527d51226561848895e3192425480d095cf03a470d4ad380aa461253bc1a528f928c63229166931b1ac458d41e183c210bc9de41e183c210d421d8f0283c3078488449838b12155c2df49818cba438249bc6e120ce4d9429149198b223222115c22b03f5245e2ab85009213162c8ac4907821a4dc245fc5d31c71221e26885229103150459e4879a1b63e4413c90e690df21bc6b286711ad521be33186691ac521a66b48d710cc235ba17ac10305e9216e22e857709c2049c02b804f1319203634a86489007200c29d93ac9007295c29a8a588ffb37bc9a88a7c8e5f01fc39746478c8e3cdc79c47ed9c4224023f3c5d303711efe08883428f770d9c6ea47b386d61a8618586b30ded095632986bf09aa135c894825509ea0c42319c4490d4218ca3d1c15323751e7e17193568f37194c12a47958c4e46923bec2e10f811dc626c89808ebf124c25f475d8e222e323a3c6ed1fc91ce69318abc8d2f4e1c51f4683834206fa340c60f046519fe36f868b0e1d19e60358c9e8cd715dc0b7466588e63c12323c08b1e6e3fec13e90048c6b284c1a68a3e8c4300f402380491d85187e6f6841c8c3b008c01981268c3326c453f810f1409180e07480a48bff12342c28b7d090916d621c85b3250e0cca2d6c49b23cd16ae02a80510331169612b93208b4703fc7c945219f5e52e42ff44ef8c6a1f9c1bc44a3929e0834057449981f605aa243c0fb035605aa208c0e9081f013c050440b88162afc20785890a9a348c38f8d2c881f163c53b8589081e3f942ac8a66881f2ae42c18589081e104222ac08d04ae08747b744179bda1082208c52f0a122a848148ab3099a24648f28512881f16243128fe488171bb42c48fe487a70834099c70502660cfe4c183108677193c14f84a7190d0b3668d8d5e859300dc13542899dd210dc86f4285850a0a24758823b20b90a2612282371d5d0a1682a8ead047e414a133c65704ce0a7a12fd49122b109761e9846a84534f2c1884227a8b25122111c65d0541087e10f827904f611dc848421f843e09f423b90d2843f11dc8454217a78a2aa45428531152507d6203860283c34ef421b8f0a829f01ec151827924c104e62689404826b043c95a84ee82670fc420084fd269d03be17481171ca902ee1f98f5a815f196c2fb40ab8cae1922039c257285501b62b2850080cf082c0918310805319748d640198cc2172c3d940159d4e40d411d902e802711f48f7401181ca3742007c4850cba458c2c2848c800f1a3c34a84a70c9d0016003831500263c8400c8f19000a00548d78f1f23c253ca003c029002a03bc0098f21000a006478c8015018202fc72d80111b2618640078f2323c20aac78f8f33235e07a430e8006801f004c790800f00323c6472d8029002a034c008806d03e2019c78d8bcb0076010478f8a31050a50fa033c385243245548ce85870129004e72d80291e3a001405b8011054a0aa47928f2300263c6c1c29219241a05cc78f8665090d004e00c8f1900263c9c18b8015001e396c06981391795004e00c8f191cb600a400a80d300263c7c8e287410f22010400282a51e4a0ebc1548f23001e004403682d304ea311417b836d062a2f2c78d8385243249b48ce4013800a0a9479283af0552019c791400f800a396c0078f21054a0aa411d82411e4a) (ReplayFast.packedGroup 6 0x18e617086388d931b243658c089b3f16046cf5357a6ae0a6a83fc10f20fd367e3578d9ea82303a414e50358412445a44ac5910242435c44a850109ae44a2801c2e1200537862e986e509a215246338de107e240d29cec37b2739150e2a18aa6a8130fc417392b0a7bf281c5c78073179d4f7638e89c0a7af196448452fd8cb24bf29eac4dd22514f4602b8126a79f517c20153cb8252001242bc85723cd41d61718209042241d29b0c5ed26c14f1e387858109be38a42bb4d9f8d76367c38753c5853e0a6c075840ea77b50dc6c893b78d1211929d9cbf1024d4eb626e9364a747445c27f53a189be15da81ec25702a640f29ccd4af150548ee91d8b22a6fb275c9bac71313a51d7638c875c91a3196c46853719a9e14fc68153678bae17649585075a22e469a817c543205d413e37d85d524213e667cc904f02ee41d29b2c6e928114d8627886c0a6af412414e5353a252175c3cf456d8b4215b29a8ca7f0a6a2a329a7d29900394cbe2c08706a65b0084051532389a214b20b1c1c70b0e058c629532189b24f7a0fcc1f90c994c6e26985830afb19ac07d857ca5bb4b741a15313a22e1b02392d34b0e4a494a986c6c10e061402982c6fd09a61b02977d325112d4b8638d949ca5bb0b8c197814301f20c32958c12325614b261e19212a58303ec0b746c586f61b1295cc71b1a9d4ad638d8af48a732a9c29c8a909c931bec7244ffba6ee187409e8ffaa563046c01c52af81f20d0a956cc4d27c9366e263810f1b3613aa952d1d10d8106e62d181b8a543136c2ee529b81f6049a88dc4c9268e4a9a658c5491bc1149688d84d90a4a4d2a2cccb0d0b321684658510d8242443447e45258ace0984295852508323d7a948c09d0b26065a8e0c68701a138468e08e10a51b0b8412b9002a47f48fc1384b119bda2c42943c35313f118e612b8638a00711242668153200615c2940d295060149e65098351138549b626885dca4c71afc88e43d9835e0f627c5c1ad028d3e2678d869096972d3438f8b4a9cdf39bc23984711f1139be87a84771f151996332847108ee39ba930c3931dde479a4a6c94d033149468ce8196a48f0b6414c5239836a14b2886c12122193ba635d86bf1dd1443635f910ca38f471c4d252358c3a0c427c8c0eb0149007600e8f909cf3007473c4ffb803a3fea270c01d09c1137e00e84de98f3007463c5035803a40d2724c01d1c912b4e00e8ad295e300745784255803a09521e9c01d07a508a600e82288947007425145a3803a168a351c01d0d45174600e85d08bbb00742ee4133803a04ca916c01d288d485600e9214a42f00749ee494f803a253a745c01d1d15482600e9462a3cf0074a0851e5803a504a7c3c01d1f0d3dfe00e8f7ea3c3007498d479f803a1e7a8efc01d2795477600e9352a3b700749a751d1803a4f1a179c01d05e5233600e88cc921f00744874e25803a38924adc01d12b5387e00e8e1ea2530074894512b803a44aa068c01d01a100e600e8038a22f007488b51cd90a621228e3c10f13f14716a2b93b30af547065618622a37b095c27751b194ba1c7c5314df99bf215ea8d6c71f1961461632e9158a2ef125425e515f8e32419a8aac01d0cfe50426b7c1531add443e2e5928095cb176c572476d8b261db2884c5510b7d43be32e809d053d438e08191ce99ab1c6466a50e180664d9a86dc6b11b7e0f42865c68920c5428e653872118dd4216200893f0a093ffe05388c900a21e6a7e3c7750d813e9e0dd8a5c8eeb00743ba4da78ac61b8488d82611b4d25368b4819a925b007408e93ce921703e40a148d7a7aa050a332c6651cd517f62e585fc87770eec1f048d1841a0a82465c6592241231e8bd942e911f223c188489f824223b435f9488912b048447686bf0a01097e8518f1304764332066c24704824212035c6570c9501a67e38e7f04763ef2025c58922b1007644a801d11ad009e2ad9186803b4a8400e804b068a156c7d3401da542012c013801d0dda1c64485401d84be00740138393113d007646b825f062a1894025834511a24a24066806b00d24ac4463801d2592232c34886612195242e982890b07260d44496404b809625327d3d13704bd012e315804a9cb3160c72c48dd84763ffa013c02711a1229e2498408911f1afc282475b8cb637ca12fc8d10e262372111c09d0445096632d93be815302a403840cb82425224060c6bf0619009e39088a6803b194c89b8557003a175412c80cb018201ac013915904be4efc3ad85bd0b1617dc44790491f4d007612c8027003a4efc0934ebf847a3afa869c6d90ded1a6e2c4869aa19316242df4f738d0a3dca857c53522d942461228ed8a1171c941c59174870f1b041c39472a0cf1c6c663505d894e1c3a82ad4730c9d410638f8c68a07f042499e50358dfe4a6c7454f5388e61a7a475c8eb1ea53d0e31890e29cf3021473c48eb91d605ec0ba8f42a05f356c7a88cfaa057023400250238e1e0e9a7c9cf93098132562148c948fe711dc0248429077613a43f983e2a03b548c09b49439282250a802c0c71d7a0e8a7fdc6e90a524c3435b86bf18f13fde3158fe499df198c6774fcf85720b0c5e34faf892211cc25e8f93a582024a7c8d1170a0932561dd8f9098f331e464a4c5b80fa316a7c8c0650942491a61cc71918713e3e388871919d9138637e86c109bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44021bcc37925fe3c021bcc6631d3e19c42998d2480e71a840398a650d4201cc1bc89112761285ea2593770dce2fc2488c3790d4201cc9eb85fc8d9b2d542248b708bfb12d453a43798d422aec039c3790d9a4e9c03943798c4a01cc366891106d653cc6ac8d9310ce232c4f583790e262a521bcc3790bf927ae3898a2492231c4c54346cd80e653cc1c786cd0c4a211652f8a1313862a3c51446cd80e61b34422836b071e53cc3128d5910c921161b5838f29e618946ac93d70bfa0de425a8a148bfb12d4515437985c2211412b83790bfa1f92422c9bb151e27aa2fec821108a17f2432ca8d13ce286451785cb0cc23022366c6cd00e521262c091c48d9b0e3ca798a17145a271c3128a8f14fd01ce5318865152253cc1b58abd14421b344248d590fc6364c4f7807314711b3636690730c4a2aba432ca6315062a44a79838f098e28e451082e10daa18949eb8aaf10ca29ca350c6a106d62aec1b594c48d4353d466d8fe50ffa157c37b86a10d661b64186868f1222218c8824cdba9ea3f943fe855f0dee1a8435986d9061a1a3c48891051d6a336aa7ac55f29ea44dca6254f5a26e2aeaa2cc4b319d54bfe21c843321f64e548804d7ba5fe35ea887c2e1221d2a3e2e586610a4129365268aad151d2ae6185830d00aa44ea556cab7156a0dac556852f226e53d2556c36b0c52516455a91370d1e44145568669157151662ad945915693316662871f19a52a3e5269501151e2adaa38c5f328e12a3e297836b249e1bdc9d586ad21fa2a3c53085371549540652680b9156d498e2f885ef24c60c2aa7fcd6b29fb1c7c6ab40b981722ad2a7dc5f3105953e695484fb07a553de37f82e5229a4fd42f484f30d8102e605c94598e3e2a926acd2a9041a335ea2c83128ec71c7c6ac40b986d64a2405c87b31c8644dc37b86b30db20c34347910521fa24443b18cd6a1fb0dac37b86b10b1248bc88e491180aa049c01a842121fa3bf42f9891081732ad431280b914c212d453842cb876e48741d340b98aae53cc1b5858b0cb24f5c383868f059602e472354f58e262ae2a79c36b28960b8c36e93770c3a03fc07c886706861b04817c609045d32b67a8902f19594ade37e92b6a997253c8e88feea98f18fc49083fd0b1e196486b848d00a20074a65809f018a2df48b85337873a1b8c2c083990e1e37e42538467238a00d40b452838a6a531a645c55d2179320e2c0915898f713649414c77810e020c14f4c33841a19741888c330d7a4cda619c20d13360c4411486bd1d090cfe8c081c5021a0f5c19f44cb899630ca440cc8318ee31ec4408c8aa85b172c264942ca9e3172c2648730a9df160c72252b78cb64adaa75c6fd256d539e9a5901512cd531e10694c722d9538e86b888f0802476a770cefb1e0218c477054e1841a266c954830b07d60fec8ef54db98561b02a63c92307ae043405786bd1ca952e61fe8e5887a70f4c4cd820d0946395486b840123bd0bc61788263295f0e2474c8498a94b0fbc8ef549b8cb24c22a4cc99b041a03bc72a86bd05ce243c057543da87a298aa48c9a90a6a26aaa46c20d07ee128aa3ed471255151ce2e98f7ca8e3502418549558be62552a11c41926bb159c29152c384124f327a3c56728453c9e96182228197032c7a383f123c12f5e5eb935c9b2750cc172914d27ea4514108929a9a0b0fc48ef4c7f9a0a290a08fc2311b09046608f8119129d30a66c9829a972b3c9c54145a5972a320c63f85a518514fc69ec8c8ea2df1acca11841323bd17f68b78a730bfa29ba9b3ce3912424d9c31f44a39262128c05786bd00cd1a8e46a86a2a4c30e3c9304f5b81ce3d6a8eed1dd113f3d1c44f48959e8e22524b5c6fb12d53ce61e38f38a4471b841924bd7806a2f5a6f1c70327e137361c08d929af30ce46bc4cbf89aa32fa17cc19f1bc6068417c8dcc88db1c04236829e86770cec32545218da61482745c05f2445216e37f8e8a829f161442d40d981b2053a9bbc2e326ed057607b815c8e170a9c38540118346004218dc6570635518e9a88ab0a3af475ca394255a9a209521e9c99b07a5128e4cd84a28bfb1b442fe51e1a3c2504aa2cc0571b515156a2a9415028919de0908676a3bb3d1c8ee5447945a14d45174ee98d623ba2a20d01526414c6e98d8467019e04bc3a953138e323cca615c6bf1e5a515a2e8c6df0df217421a7c719069d13d63608c2b09ea505a1fcc3f912c140be376902e8ba31744989543f9d7a0b949fa811b24d950f62a08a82a6d338ec6474297a2c614b204bc097052d0fe61fc83e92562445c9b4543983a2163470780fb032d40fe38287010d822fc481f54359506248c5485059a0b21b02a19c2092379058e0618162a06b1c6c60b489f8242227ca448211206944362aa917922191a8e33f86a2a28f28841a889d297ef0a448a34b438a9e50c21a7c34f16860d445fb543187621712696cd2d099a3522799cf3315214ad660b853f1809497e38c92b4a03f1c6c5f34f9f8d222f127aac2dd17e52d462a58e4a9643172c92f4acb95962c840468b509e8b3e7c7a28f55203d50be2e5942d889218e2364c6c70d9150ae79681b3186704bc18649bf937e26f25cecc3317394c8699084d902ca423aa11c6bf0a45504e1858313023a477a496c92d062148d61b993f493b7276c50a51bd85ce48d2604c2e12379) (q (ReplayFast.packedGroup 6 0x8f411f8ee082a305448688f4321cd054612081508ccb4f8c332823d04823bc2332ced9049242ca2fec5fd1db102e676c8431218d01ce76b885c807701cc1d48a71007619943d9862d289201cc66b914d062636a401280b903c2107406290b08ccb199401d807327560ea450b862d042208342f489b314e30d149c98a4c936723bc46580a713a2364c44d92310cfe1b7c9d9942b23ca01e44d94a17807601cc1b586f70d661b641868055024e17cc01a842103c22982332c0730cca27b655b89e38e362a924e8c365142d199601d807306d6454437b91370d660c3402a81271ab217cc6c980350596278c53040b999aa334a01dc0730a5e158c2af86ed06d602e483b9449237a335c185914d06261ae46d480250076013c53890790462232c210866505960c2c35986b9229a1afc91f83a905ee0ecc7658e6513d91996615932b13a2199453050798c4a158a83bca710ac60dac10885f10c4a364c2b1836b21523c041db505986d6512c17183430c3a414e312822e94e3158c1b58d588ccb3b9c3328a70a05b1c645c24f75806a009409345c187661702614c7050b7d11fe057865b08fe1c1a265c10d060a416223fd40f00a611fca668c291bc901ce26588bb00e61bb431690531eea074c8aa9390a01f07849984f75a0a601cc37685630b893bd603c81e113493ad638c89d29c0f381c11f85fda18a10b486344cb80e61bb42b18d5909960c4c6d4802500ae4c2438285bf151e10740f09468899701cca198d591b2609c4376862d0ba6158c40188ef142e226c2f985f10422403c816905311961c1c0e981cb0c06160426591af22aa457493884691d6a3dd4376862d0ac6200c47793b31dea18449f185fd24f1414e03986ed25c218b2816c3b7201f01cc10885f31ab2364c376862d0ba6158c401925b076640b27bad00f208a1c444eb824106a2276c7ba502d91de285c8078a1728560b2c03c86df2765403e4d089a5105a0d444ce4ef59dea521a801c71918013bd638c923b16ce2dbc5668b3920062d4a76fcee706b61f7c3a28edf29623a6a76fc7df0e8a1f743c4931d29624c7a766d45505c62ae2586cb8b0e3e2dea4f1d157083a07820efc39105c61b9c96e407393c601cc1a281df062636a42b1805725461c142df934283bf278c31685d300e60d1410681df0ac6200c6c988ef142e226c9a183b703a645549c1461f8c2237b48a5861e8bfb092470341df93c617c42f9925b161a077c53285fd15752c3631685f915761c7ca5b49e3875201cc1a282f71dbe0c2c3d98dd5229a0c4c35c82e70c4a08c458682731ab2157c6d48691119600ec02b804f018a129c16a8ecb1cca19944f14ecb9c863b0e1248247048241e2586c3a900e60d1418582e71baa08c43d986b90d7e0c4c8a682f71e5a37346ac855f1b52232c012803b00ae013c21092a30e0a170c1d990630af249c45be8b0d1cca39844ca866504722c5a586cb0d1c85398e11c8ecd04f6398a730cec51d96398475d8ec30bf61fca665c2470482414c7b1907d205a05dc4c34cbb9d8a10a47614b0d848e090484390770c6242022ccc599161a32ec6654edf8c4a403a0a8c1511dea18c476f50b181924554938500f80e60d142f9820d0be208446c9900f215321941d982cb05aa1b5c1ca80c520e71a44811500f868a364c1db88651e0244dc93884231e2307849d44f018abe074c2de809f112e1c1a773c2411daf10dc21890c29cdb00fc01e80049cd739ac2148e6c916342a445890b09d6b3b9c78a86311e213abe21181e09d473bac2148eec932b265476b4e9181ba070a723c4371d35390e1b187df0e8a03840374d9581ae070a66dc05700b20c4a604ce911d5e3654751486380e60a4c4318cdb1c863022447d11d0d761adc358888e9c8714bc2e3c5890762171a45dc3651d7a22ea6bdc589061217c428286b70e0d336e0398293181218b42e988630b12336c6bd8ac30c22185444786b70e024c9428293090762520a447c5890e0e17c44478305285216fa6bdcd7b1beb220c21488ce9af707842e985890e0e17c4447830528521b7c9c14cdb8b1217bc1f884010be61c1c51584fb11dd3026431858910ce1c1c46592f50bde17c454383131586048c0538e6f14e92a8e780843721f52a1e6bd93028a6f2aa429b8a9294570d948ed8e531175218e9c186f91576444c2cdc6591be90a4e1b582930a5e1ecc37b91370d5a1b6487e868f06f2298c4318a6714b229742cd910686f308342f981e1151e108a149c36b14560de414986f7226e1b643479105108b218c531429394561894422868f14c6218c8d6836b1c8e2194a2a8aa3201e45349fa84f90e0e2a1c8ab8a8f05260eda551c36b28aa403c9388a87a20e108c2889100908b0e4c1c78625108a298a515c36b0aae390c87e437986d60de4a7d87b286f30de4312836b14560dac43291f729f20b2a515c6ff229a4fd427c8b6490cb0daca2482e30dba0e448d292dc86f30de443284b9293921961bc836b07260e3c33894f910ca28ac5438691151f03148ab928e950f4404203891094571984488c71f15450de61b58393071e18941bc46a1a5620c321bcd4f906f119c6907906286f3288451c89ef155e0b8412b85cb26b213ba039c0730a5e200c8a887b306d6515437b91370d661b649dd830d0d1e0154093803508420de475a900f28ce) (ReplayFast.packedGroup 6 0x3d123fcc71916fd1f7e45d84010be60fc49588a2a8e6701241b5803b11761ccc984870529c6048c88b84ff0aca0ec42e14797979251823c9c049068a0ea44318a4c8e67012418488bb06d600ec1088d7b222e1594281468799b602241e286868ae71c7c612435b8ae62a9c25a8a6c80930d6c024831300765344a38879a8c3f2b0c907891a86b717cc01d80490df60d6c32988e10c5a33542b281e123610de6a2e8681286d0d6e1bc820d0076515402486fb295646bc31286531ffe1c1ca4a8589151e0d6c89b8eaf0b3227845098a551e8226921adc04900760de4106862504121bec32987070b122a3c21194ab1ffe46bc376945507520bdc37894f704d60d6a2fac2bd02a63fc21add1b1150e01d4039835b062e276c7354397a3ee0b2a1bcc04900760de417186fb0c5a09548d3437985c6512c37d91870dba13cc102c5d50d8101260249449062600ec53d80c1061650240249449040a0de41db81cb229a00ec18586bf223a29ec06081d30aae18b48aa83a686f3081401d85890766170a1aece471da10aa693c8a6483bf0c5c03ace9b086e0e5a024c5f300760814024807481833af444d4075a23a162435b8b64809300ec102855714f6162406082930236048c0ef9455041217c48d790b50e0e52549fb889b02de096c3cc88830f3a1eb413787ff10121a1c03a804901b6003407b82a903ce0ee439941df8be218b438385f903be220c3ce87f30c2a233a149d25b2455081601d837906160c4c53d9449229a226ca04837906161afc01d82050f6613fc3829308840b0de4185803b05ce0c4c0918a7b2892453444d86870aca0a4c37683b904e2515427283a905ee2a3c2fa80a70c4a108c118820513c20d7473283e59d86270a1aeca8f1bb63cb43488b4b1996398c730420580e60d6c65d8e6b0472078c31082050f261e5c3ef87f906ba0c5c74d847707c917d61bc936700750e5e2148e9c86b701cc773835a86f30de41cb862c86f317d41cb913706f2409a2fac03b14f60824108861f09ee13ec2fa83f1216a512c44d86868c3f0e5c01d8a7b0aca2a3c211861e90cb3af4450461f8422082454786f10be217a4a7b94950c3e0d7c0d7886520e5187e92d925d0d0e445c1ea944d08d10e5e2f983968a6f14dc43743979c8629ec1cb820900760d8c09187d9014e0c1c08d90d311ce187c0f0886f0cca270a30fc8970c3d1f663ec8921222d239e2e98fb70c2a184c0f0886f11de1b0488b8ebd1242239a1cbca7b007649741cb805904120fc434343979c8600ec53d90d324b60d8c0918fb70412174c183811b0bf20e5c73881e110de23bc4e88ecb0dbe16644e18ecda20609048664ecb8d820b5405f91169ce32b0c992861e872f08248d7839705aa078405f886f11de41d2721c6250ac9327e039823d1dce3a8a53dc03b041a196c53d42938dda00ec1d4829314992b9638989d694f70c2c173914d281e29ec6e6829a94f70c2c18981230d7a38e4a6647db8e32451a350d157076d1a1e8ef86a08ae712cc25c8a72818303042824537a61e14da1b1c0c10a050d6e1b187df0e8a0d6c7218a7b0fb510ae76a842b1da511e63cd8f871b21035e21d84351da500ee73888030ac6035c01d86fb0c5a1754329879b19aa335c64f8573076a1c1c23c83110d7e1acc765905515ca262c3434ecb9866393657388d088f31bec604941b0c1611e43244c9f8df6394c604941b0c160b5c32445738ae63932343c60f0d0a327c62e89ba8ae7035c01d8e710f36262c1e2862d19aa194c2ea88030ac646f4a2486fb045a1c1c23c941b06221acc311868708ca15cc7654e4d9ce2158c2e28e4c9d9701e4a304e4d807639c4329862d1c9a3f92738c0d700760dac66b879a9c8f10c485c4d9584723b6a2d0c9ab135a16844dc4d93800e192a4e8cf071e161fcc73840d78076035c1b5862d19aa2744a354cd595863216306891a93a3035c1b585631365035e2f485f30422035c01d86fb27ea274431693b30c221b7c2b1900e93a3035c9fa85e90be6084401d86fb071e189409393b3006a1bc42108f108fbb3c242148f0c8fb7010c18b8f3c8f7b3ad44ea464d8c961934044877481af035c1d880d70f7a158c2f8820d041200ec2ea862d0766200c3ed826b0c951f6e342860f0cca285a3dec0d706d606bc3de9187226e0e9a3dec0d70766083410885f11e01035e01d86fb01ae0d7c2b1862d10061754a19820d042217cc4e883b7061209ac6c8943715861a141d380c30366027c77a435f86d60eda06bc03b241a035c2b185f31b222b0c0f0946a81af0dac06b9187226e083416540d786d650ac76686ed241a496c01d86fb07520bdc2af86f10b5e083416a9059018a46bc10885f30bd218949d9842301ae270c4d28a5f1426086610e8f4481af2a1c3ee87bd214232140398a870fba39ac45b80d70fb6070c1b1835f0f0a0c5c10c80111d4126ee7b689ba98bb31749758ec7047e425262ed0b32122420a604c05727651bae38686ea94e33b1c218909e942f1d744ea49b38be607824a5d15f14c9251e7cc89a490bb217476c49338862426248ac6c10bae2b4a473c94b128a24cc48a88e7123e251a42ec43721890d6e1208c5d06b61f7c3a28a7b086e3de23eec07310ba0c5c72347db8f7a1f6c3ee8ac10f123654604485d80e6090476f8c5d01aa03747ab415182a2))) (q (ReplayFast.packedGroup 6 0x14dc10094492896089c17186e904f62c049d98ab9068618248d2427b8a6e080437482e3044e512c00a827b0fbe20b62b393b3157244fa3efc2e31fde046c5b6427b8c5a14dc10082272896005413d82e328e509ee093802d13b5080600a853704f61b6c9278b01040214543ef882d1ebe17a42f886c10e0e1654796857e905b14dc92786db0f26106430682e50e1e47dc17282cb074e082c06391de8fbf14dc00a86db160245341898da9004a133c38792710c4a107a18bc5e92765080629b827b002a080418b835f035e075c05f86770db644ac29643178a6e2c046ac85370db6497489585e90d820ba491c908e84031f7c13d4075950e01cc03a8a6f04020c5c58747df802a14dc189830b0d7e1b6c3d9d2390eee14b22eec5671b52009420f82a98bba149a13dc62d0f66005429b86e504f60c4c18686bf05d20b9c53642419cba09047a2427b937614dc2e9827b00aa0c1c104820d24ba171a13dc5370dca005418586bf18161ecc173914d0ace14f4a0d8da91ab2013c13587df055209ea3efc0d7105a1f7c11c82411d8d1ece3168015137629ec18683130a6e0f4c10887b294f700544dd8537024650fc53d8b15860e51ca53dc01506160b9c29b8a7b08324ac4578c99b113529ee18581230a6e1b94268852329f21ece92e87b2937726ec3164a2b8e322c8a4ddc01513760c341898a2b05d20b9c35f86b314d929be64f8a8694db005429b85670a4610646ac8211018200e24ddc62d0a6e1b9451580150ace14f4a0d92a90ba603049d9912b00aa013c29186c10f3618546e6866513751ece8ef82e923561eca515c0150d4200545158313041a03043168015061a0ba4189853722521ecc3ac83b6945700545368a2b060e0b9c29b92b10c5a1af435984d10832148c27d8cf10f3611a4796875294570054185820d145529b605f80c703ae0eda515c11b024614dc060926d0c59276e17185671ff527462f48fee8cf3336c33c485d942a087453740d781ae21723d3ca6d0e3629d233bc77b282a050221ac677087610d47754677a1d63bc21b2c6770a7a23ba00ac01506ca1bec1d7880f07621edc37f86f922ba1e9c399c1a31209005639992f300291cce00a86370e6526c608b811d060a25ae4a786c08e670dac3994015875e00524a5c4fb2835218e4318e5c8d9b1b345c347938c0e53a200ac01506ca08441068793112e46cc04f48c1a0164d549ea488f8baa194c5784793802a08241088537060622ec1b587930c5921be10487938ba6171a323c21d136101267a68e5d085a3d2c002804902ee3e8a2e3ce77254200e223fcf5f192e246a146c437086243a2099d4e523f23fa2024cfb3085a3ed200ac133002a162c4b588cb0cb24d9c85a91bd04e635a200ac3b1002a394c29b81330b8e0dac31683110d7e1ae417480490a9246f437285d308fe09c41b2822d239e3cb4146860d178a191c46487931e751fce73d82371cf91e4e732886f142d191e46085f680931b941b286530f361c1c2c094a324e2473c6178c850a5900561b581330b8e18b42e985370dca15248de8365068a0434182941b0f3617dca7687010d824ecca7484c509b2145c027804925820ec400a42019cca10dc21890e921ba080484e401584e2152428483a9045a40248ae946b0a5e00544f8939f10ea207c2759388802b16bc73286471ede1ef4142844b085a3a446c480148b8f171c29b831105d2473ca0045c78266171c1b5862d0ba6506c61485f6826722ec1b5853702664d9c2b3853d237a23bca4d83ef07fe477c01c831101f244fc73b862c8bbb033c3bb413386d6177445d87930ace04cca7147df8fbe12cc25c8b528fbf2de425a8b4e8f671acc20c93228f270dac2ee83110f6614f435986b90d7e527c62e87928f67177418886bf117604cc280479789fe1c142fb45dd86d617742b3927302461e5c25180a68f2f0dac2ee8567024624c429b84d1060a22ec3cb45dda5ca0d9429b85dd237a506c11687b3009e029c89f80ae8f670dac29e8c5d11de506c8de92e5060a22ec29b913f0f3602bc31686e503721b0401284d908d601241358f6d162e2c647ca8b148bbb0c1445d836b06ca14dc268893102461ecc20791b30bb91ece09189310a6e134418288bb06d61e5e44b85dd8bba18b229bc03b0c6e00ec3cb836b0a6e032c2af4797807614dc2b1856503a216442e14537807614dc1b587b322a21bdc89b91790d5a1acc18681210ffa4bcc2f891af0e0e161c1ad902913863b347894793a97a2752399c35b28d5184e4e985df8e3e273229bc03b112a14da13dcefd213643647c690bd04f61cb229bd179195623bc979946b007645e41ad42c799b232a425b8cc880930b948a2838d093100ee024836b0a6e0b1c4a590c9007514de024836b058e18b439982090076008c01b8a2b05ce13cc2ef9330858f1ccc104803b00921ccc01b802314560b1c27d84fd06d617bc2e3853726210b1e024836b00760b1c39980370c5a0784909888f206e3f92163c04906d61e6c3c9803b26ce1ccc011862d29da029c98487010bf2179401b8a2b05ce13cca1492650bbe184c308875d0fbe01cc16a80d3058e1e5c73542c784761e5c1638f691c1a3d9a3efc7df0862112a3efc0731cd6398411b8eeb0fe63bb2399c04900761f7c39948e794c6295425b8a5c90df5184431c8eb0476) (q (ReplayFast.packedGroup 6 0x165c6ec4c858e423262640cd6b19d630946958bc7160e351c9468c68983b19843194c0b992232825fbc4dd239d2f265e386498e422e6a2d1c0390b4603e4293446188c21a2432448e78cae1404327864b004a4eda206c35b11cd0106020840c96970fc49584b158fbe4c52587c26b27792bc6027812694db1604a454775899a29b2164c775059200e2552c8d5278d16962d28c8094f70e746f885811c5237e2536c1530ae1285e26883050236048c3ba900a93b71b1c36589958e3230724b1d1451242126245bc8b7086e4c7a490c26d1d3123fea4581268a731c6429c48e99e662aea458cf5f1a3a1922456ccef19d121e68098ea1085a4062432cab71576198c55f41bb837626da1fcc12307f10b362f182cc90ab048c9d147df88023412326c3ff29490b363ba82cd010e1932343c94d0146030c8ce41df83be3a7c68042cb8bc20b2616482ca8c77031434a42cd8d1e190c31d82cc8cd7009401b80890f62138437d846883bf343c42a8d0a80e72a1c0ef80728a03533c14d42c7a2260b1a22fc79b0ca63e1c82a4457997e160c22b866b08be23fa1b1c30d0d7a1acc35c86bf0a020d8c382868720a91ef6555871f15790fe688b83f883772aa40dd8a508cef06b433b47b38dfa4cba3cbc9af0e2a26e233cc6bd0d7e50243cb46519f4e28fa29bd40108410d9617291df05920d9222bc0350b06118c3354299a3ce115c24240ab8bc200dc8f382990d1211840554299871e479c135868908c20a6226fc71b154d11e63708dbe87cb2f1426f925308c619048ef900a86cb1af416591de86bf343c29f8d5c85ef09ac6c942cd8bc219348a586948597116c6e142998bc2194214bc715182d09ee68d82cd1a96165c69742018e364aaa060c713144101d629384410a59005614c82a10cae470a006c00d0c6e01d4a248537001a0054a2782010182512c13d86fd0df60834312873b234a4c941c88d990766387c234427b912e062c1af420180ea5124106800d00ea512c08b8537002a513ca24935324ba08041af85f12261080637482e30ace17a42f9862d19f222bc0f086150a3e0d0a03ac00d0c6e005403a86b90616083429b8015001a01d435c830d06161bf435686f90df61bfc35b82cb038e19dc0c5829704f503062b3836480eb003400a853700ea0834954899b22560c4c185941307861acc3d940758182003400a91e10bae009401a8537225601d417292a10d821b6c31640758182003400a91e10bae00dc29b912b0f7a1b6c31286c1288619e41db81c7039a19dc1358075062617cc100927112c61a547af9437031b1f7c43240758182003400a91e1004a1ef49798679076e0734051803704d614dc0e386770c4a44ac36d94430bae1b0401a83a905ee0c1c0c684790e0e17bc10092710d2a22b41f28075202a1f7e3ef8ca487cb21144f08e7307ca21e2456c8e700ea4054432caa50fbf05449be4679801a4bcc00a80c123c2009401a867906262fdc1d98f208cf31ef4060800d002a478401b826b0a6e18942eb8025006a19e41d9873b0d2214dc00a86db0e1e0b2a3dec0c1001a00548f085372256032c31686e5284519e63298479286e0c1c43788c1000d089e3308b2084031af435f91e72652488c1ea41e9943a1c7c510400d802a07a435c830b041a00540f486b906160c34381800d0526225c8fd85c283d3003400a853704021ba417182272896512433c834303d208bc2e98f7d276519e629b944905c62ae465885ed1fdd0806100820d001a005429b80c10f7a0edc0e981cb0cee19e49fa830d0d7e1acc2969215244649c23dec679002a0c34100800d0a6e496c8d792891e5a0ecc3bbc7bd1376518233cc20100aa0c1c060800d002a14dc4378397a51218b2100c201002a0c4c97a8d5909fa128a100c01506160b9c35986bf062645340068537251203041cb83b7181650ac135877b284214b433c88cb0f3644bc316860d001a14dc5e28015251208040a88a16872f005418586bd0d661afc189914d001a14dc1d982d50596030c71d8bc50eee4ecc2968025099d080600a8537001a4a24918400d802a080435c830b061a083437c86fb0dfe0a4c9fb8a8f0f3a2024349814d120a00341558397112e47ec3db439781b624f412d946f0e6605dc2db88e91ae509ee4718897235e02f2100c0150a6e09ec36d8b010402512c11382e30c3a4ecc55c902f0685080600a853704f62c0410085f319ad080600a827b0a6e2c046ac8a8f0fbe219489582010cb21b6c95182110bd21b0417291df072e0b2481c882d88b636423efc62504f714dc13d82272896512410080150dd20b8c41684d10236248448a45dd81060224242415182a222c44958249132909ee316820104f6177445680150a6e10645368313061a0ba489445dd810e020c75e889b291e1f7a13dc8ad040200544ed827b06260c3492d82e90cf212141e5912884f7080413d88ad13b629b47af85dd24b612141e1841f041a1cea2eec0150a6e0c2c35f86b30bb929b6456827b0402005429b8a7b0dca29b253dc015061619e4a4d4a6d860e44ac48a86c101f2159c89f48ad93b622b431649db9d7a2bc2456c53704f600544ed830d0616015430e88ac93b714dc3728f46937709047a448ad8dca168c9ae47df9d7a1f7c44d427b840218b429b827b26cd1f7e32e88ac84f72c547284201802a) (ReplayFast.packedGroup 6 0x1f7c606481d85c208742e587430cc22aea34dc69b04170a64105800d007601b410694e10ac2085c11983af18b91a6e37c806d025e00ec105800d0532207489186c90cb60834a7087b3068a22ec34d88c71e461bbc43a881f25060cfc60348c7918e518c9da84c90eed231e106865b0dde21d443d881f109a4a0c19f8d1526d6346234dd3130e321b243778875105e33dc57e869a9177083432d86c9275e1bbc43a881f15020cfc9418d16903b511c40e484b8e322fca40ec6c90cb60834a7087b3068a1bbc43a887b103e213440e884b25060cfc621484b98822fbc9b58c3c903b30fc9418c4685332754a5e948700da082c097803b0d920034816865b29c21ecc1a2948505321e8c3bb87f88f4713245b047778b961df438c88751e664e7a14cc71916b9082e647803b025e01b437c9123053230ac2c0837306160c3410588fe85334e340558cf505322ab43d185cb0eee30345fa87df95be30946018c1d18251dde49d82e10eed1e8e6428d648eef08742e58743109619843f287a287d70dcc6ac4299a71a18ca01dc03b00d908a638c8d4e8077266c1e9948d041a00ec1b9947c825f01b432b8299190604bc32b899b041a175422f879b0c5a0fec1f585010452477c132810d09c21b0c9a182170c5a53841a28b8a853304bc03682990da91dd68208c568dab195c22f859522b117d638c871b18a914c638c8c4088bf08342be44558e3230121b2c71916a50a660368e2b041a17543cd88e704ca0a6400694e1088617141da8e4c853308343cd899b05320ba4487862c853308349e6412f825e01b20fdc50d064504bea46820d00760dcc097830a815702ac60686d1183d02ae36986d51a4d01b603682e905ce1acc45b800d1136243c0fd8211225202ac1b29039018a027c14c40ab88aa02ac9a14455840202ae22a80ab00da30ac4984455916e226c036800d0d7e0ba4173890f12c230ac48f80ab83f641840368303060e22dc359889b1e5a35e417491290df21afca2186bd0ca62474055945b08c611541008b0d0bea26ec4db4455a0c2074c3bb41fb976e01b417481fb116e003444d8c2b0d7e0b9c48789610d7a17dc32c89a287f34f5c6474293a972531a0fdc2e905ce1af435986bf0df21e6c22f83fb0c5904bea6887df0f3501b60fd8a9300da04bc18581fd07f2043497e92050526115440e8d0d0eea14c240ecff529fe43dc3ba84eb1a8e356c6348d2b160e231c40e44558d921c6c38c89e31fea53245bd8c551a9e4e3c88742938df2175445d8af717e107ee54983f914e604bc036830b052601540fe91af0df22c3c0fd8b4527ee115458645319a52355c2988d0888ab2934a7f8775178e31a46b28c2508aa2c1a0fdc5950e0e194c64081fb29f92e2e3778875103e2dee6be89231fe92d16185820911361754270826b15ed2a4e37c859b161e29cc1fc812f00da0c2c902811b00aa226c37c8209222e245457b8a930be25252587c3f904012bde3759436955b4e346118c9d168a2c0a539c3f9191d22eea6882cb225215f21fcc12f00da22dc006889b0616015410483f92536049c45d80ff28ad22ee03688b7001a226c097830b04120fe437c88cb1eea22ec4d1c91f12633204113c227156d247e3ed8a72917717543298219276e2472319c9a3171515f6756879a825f04bc5db41fb9902247c2e58661149a1c7c57b8d2118ae18cc69a412f80da4f5c1b981fb11763dd40068345072a04bc2be8a7316f62ab22bec5810afa47142bd86b120b922ee30e8f7527ae194c3d98b0e83f7003445d83091262048c02583f9129e194c8ea823303f52d166328d431ade358a4d1c721168901b64d1806d06222efc5dbc20126851dd638f8775176d2efe2f887b2949b35d467149a3810a00bc04180bf018e228411881d506e6224e44c89bb112501b6186834506e60c440fe806d134648141008a4d18be2efa526cabb13e229340064c5f861a0dcc00683f50ac23644a2d8444977f27c455d800d03fa1be42ca87070ca62936556871f0ee9268e036830d06e60ea41a286f91196268c5398a4d16f73204113c9b7156228ec5118a9f044e27c2539ca730e3223a2539c6c90dde21d441787190d364e4c54e844914e52bf6683844919b9268e37c88cb0622082410c9205277a364438687b08d372a0c54e8a391ec226d210cc26b286d01b637c859b061a0dcc036800d0d360c441a2820904220fdc88b85030a5e0864549477596f6354462b8019857a006210cc6c90dde21d441787190e36497c4f18d7d19c234cc62a81531b9d01b6188830d06e652ac830800d0d36481462583450df209542ea83f7277a36443608503006a111ca2d86c30a5e05140b7806d157617d438f8b7b1832354410c8af68beb2aec4f88ddb0e3e2dec6908c571a6a17d457b406d8dde21d441787190e36497c6be8d330eea315200ec2090422007488b83f700d922de9c6901080e722dc0398a10916f0a3445b83ab150d0a361468ea2932326d439089a292e3136480549578df24bca49dcdd118611e8e5838c69184a1e8c6a3422785c2054c11343d99e361a441ec457d8afa119c067812f0af10d8e2a58dfd06c5247e62f8afd1a4e34f460f8ce7251a2efa48ed2050c9d23d64c888f5127624744ab891f12e1325e390871f1491324630e896295272aec53a8ab115262a7c5548ab7099a)))) (q (q (ReplayFast.packedGroup 6 0x16ac1f546c986ca137c30e8f75024e015c31c8271003a51241698561073a4cdc0b486c787d64e341054685810e020c05f92468cef19743ab829f01d60b6226fc01d0726323c2c484df0b7d18e6a6891290f35137e00e8393191e1be400e82e306ca13cc8d384de8c0b00b401884e288ab3db422a45d1803a0b8c72a45cf9a821aec86d8c290c9d0f661ec85c48b9b436c6c845ab87ca31722b9d4d10155149635d82e3045e4ab226fc5550c5911565cc8bc887f3085c0ec8c5d29ae0fe482d906504ee41a21fccb130e3a2c921f5d3dd05310f9695f872111d10d9600e944b116d048654f844914e9007600e838f06e63af409083e50df20d9408b86e105ca4f34895891486cb00741b2934087cb00749fa838f06e50d961b28121003a3af433b8e3b07d50d961b28121003a38ec37082e50df216046a084d9125e1b042e98da686cb00740908ebd0cee0b941b294af24690d9600e812105ca3af433b8bc51226402c1b9912a824300741c7812086b31c644ea433f88963b5411b8eec85e3176c7084121991e0cfc09085f119050aee7e78ca104ab3f3c4634121991e00741728121279a17c49ec412187f2007415d8255067e015409086f90dbe0bc41ac93b30c0a40da1acc2e51d7a019c08d85d084ab0954090433fa6be007212ac01d04aa4d7a15dd2350039095600e86df05ca1be42e982090d820564313868482b345144908ad0825f31f464e84491919048600e8373229a083400e8373229a0b949fa94af03d6015437c89630baa04849d982550d810486647801d05ca0dcc9fa94af229a01542f981eb12c6194c16980a7021a012c7ba86eb1236119478d85c50a5e048463a863313e22aec15e8a7521be11dc7c04121a7ba0d649cf8875103e1c64a1a401d803a4bf409040cb8b564cf2055c68901a100ee17392c2803b00ec090858725ee00ec090801d01561a8c03680ca815704bc00ec33f0d9a1be401d81210b0e1c1c44d8159003a194c15d8b0d0eea0f942b983e51fea02aca7f871f1aca0d9469543e5815630646a88cfd1aae34841b2c4c710390cfe01d86cd1136056400e81210df2161c3838653057617d438c91470e361b2468f8c1719f6353c6aa84c70eed0aee37094412695032e01d8373019604842c3908d23c2137c370932108261492090c121157604840ac94c4824300ec4ab8120849b1c649cc41598d9a18dc01d41218d9a003431386cd001a00ec090865b22b25264a708191075e2342090c12106ca00ec36688a1003a24ea090c36500761b34450801d001a109c1bc8121297a17d41f2871927320564125c71b1769056695c871b1a66305c4bc8975043a0d4426486c70ca64e7c43a887b103e20bc3be87a5038a0cfc8c084550b9a173c02681fd02b21ca4125824d0e820aec03844558ca617542648571067e111c48e43e580761b341b288a1003a3fd2090c5d5001a0f94077820d29321e6c1828f03121d0076006812123ba164444a854b00390d9601d86cd114219dc006910d0df24efc32986c90cb616340e883650f4611543fc89950c724d441a8939f10ea207c4178719271e34ec67284eb120e447a3fcc7191ac118e638c8d0288ab115431c8a1f2006172c7918719172630448a38257089237ac9cf463986a24e4c38c938f0eed115622a871919b9115622a938b0e32172c6798cf70c722e9a3d1cc39114219dc37c93bf0ca6196c1b2853110961be49df86530b1a07441a8871918c631446248535273e21d440f882f1246241c99d4365a90a1fe41b286c9113e521c3d186c914561c645c2942f16dd227e5ad8b1916562d645ab85cb0c73112426686388dab47740658895113e0c0c9b046cd8d9a00ea26fc561042e137a366cc8f272e0e7a26fd19118ea302c1b982d31f420af4872435986b24ff21f2d4e10c59089e37c91c2807722dc0068627007622dc450867709be22dc01d800d07ca369447386e10df2249c36682730daa1c6411348e78ee2247a26fc4df15751b561068d59075e1d5a366c8b7001a0f941fa92fd0076228433b8da50baa1b543cd82cb0422477c46043e5916e003401d86e10df2239c49386270462228447f83e5123e09cc2ca893525ea25ac36689a31aca35ac6a38bc7184a31a4583821d02a640c24d1c9a30e3e30624d1c6cd0e3e355c6a88ce31a6a112445d46cd97022cc459d8b8716be2dc43668b250da6172c264863892d722dc37c803b0dc2003431388a111fe239c1f2891f0b2a4bd449dc719126340d4365871b13c63fd45da8d4f18aa34cca168ce0924f00bc10488ff2379247e37084d9178a1a4491184a7294d0f9600686f90ca61754383859509b2402c17382e91e5a0f9448782110f3523fe00684d10a96321c091811b22de25aa473c67713363bba33bc00d0a9e1b845a185c5225619dc29348c7857a2e6a3efc251088e36421b1c4d10baa534458a900b0f360c1c18183630c591a6e29785be8d0b1a1466a83791f0500ee01d806d116d1996332830318b9192613592052379082e34d820b0c911a6e5e38c69160e35ac6508d4704ae054c15c903a84170af43908ae9186232741058c8c85330b4c5928b8716762b3c15f8b710417095c0a9903a825f4e34036c627001900ee105869b025e0a6401d806d0df2448c3ef8ab69177249c8e6936a8fbf28ec32d87b319ea02ac55885cb103a) (q (ReplayFast.packedGroup 6 0x14a421f844307ae047c10f86ed0e361c641708ff51fca497c5f385a506fe446426489671a650b8638c87110d961e6c294843f0886189c1fd83d70ca61754a68811f043e16ac1bc82670a021ecc1288265121e0b84191837f16120c6c5778535284e1bba1bfc10f268e5142191c4c509924e3c1bf8d4885c30b743658d0316ba2bb48ff8c4119ee087418d815319e60b8426687e50fd221dc3ea88350dde0c8c286856e86f314a42d587190f36110c31383d706f2047c9c68fff0b8213b45668ad715f607fc10e943120f513b608794510f9a20942768d410c67132454e45c19a062d7466e8ba715da08740ff808d1ec516ae38c879b087e110c1fd83d70ca61754a68811f043e1bb45f48ad917be16ac13385010f662f3c128826517ca243c0a9831b05c22f843f28821215d16ae5ed8ad91ffe2e3c04685aa8a531bb431685290e221c64a518c268a531bb4316811f043e1b2ca5187190dda34449988be90a8214a208fc11f0401089e1c786e1044d0afe38d8719176905c6365929521d9047e9c6821f0e3205c41fb88ab0aaa1e6c4b0939d021a131426b8627057e047c2c485c0823f1bb48a38371024a008c08f42bf965e2ca45bf8b8505ba3a1c2e58d1282e3162415f865b25ea1ecc35b86fb0d6a4fb484280af0a0246cca2e8e1b264a05c215fc7db057d18164df835109970d5c4fa42bf8e32087c37682bf0ba64e744e9837110ce18143e7887d0dde132c63391f50dca51ea302c9ef141243b451045eb8cb60a822e7d17d2635150e2a190668a531c442948b09184e21d408790168a770b741a5853b05f916ae0948b9500091696a64834b273e21d492f918b06961bb4a288ff48a7746349cf45298e221bbc613834b17d51496976857889bf1c64265c53b14c5117e38d929e88ab036c7c943f98206402a1f5c2ad0e550c6e26e837e84cf0c6c029826686ff1b843dc900a85c338cc1bf82e117990f96374832f0a510f66306912f12350d9635e85d70bb224b21b1d3bf1fc90c66376801d0eb90afe376862c843f1bb410f42bb83522bfa115c01d2705087e00e9383037300749c8414f803a3f92097c6fb1f8d01e68fe801d80f24cfc00e40cb8df2499203cc01d073201e49ec85f10196189c03c801d05c60c449ec86530dc6196c8ea80cb0ba608ac1c9934d0df21b540978943037104be2b191f0819700741cc80cb12ae01e2065c01d0726323c0978209041a1be403c801d0dc60b8c9a6858d27b217ac360903f01960c2410f85248197032c985814e8197032c4a680510d0d04be00e8399003a01e4097865b28924fc212ac2bb057d04be00e845f00f21634097821f925e18b2097c01d0dc601e49ec865323aa512416986f925e616341718311023a045c18588ed065a4c1c5528365136200e44a783631e721ec406280a30b7e14bc18c863326fe328463e8b9b025e095410f8f8486cb18142f286c086c70074371807927b2194c81c4319868a4e7c43a8853103e1be4265871d0b490a66870918e84172cfc3908b4c829f253c2704079803a0e6403c820d041501e60a7831904160a6400e83930dc60b8c37c82110ba6189c43793b3010a020c05f80c703aa0d8c29e856700f223921b1c01d05c61be41058319029e084443794d10dc60a642e993b30726469c26c93d71282137a14cc01d05c61be4a39420b8632053c00e86e305c61be4a39820b0b563952105c14f003a0b8c18c86f9234e136426e816f0c4e51cc2e994490dc60a6430e83eb18120f9413885f70e0a37541a2820b0a5e16fc29e420b85a6082c9cf8875103e1c7438c888086330d8c8d2831906c60d9430e822e86cb00741b1832d1c7d0c661b1814f003a0b8c37c83191fdd0d8e1b1820d06ca115430e83d906c60074a24865b0cee173c13983f88cef196c30e85d184e64f122e7c61d04e61b2222ac01d029e51249b443d986c60074a248685029e37541b28a1708a90d8e1b2814f003a1b8c17186f906c60c241a189d115710d8e1b1801d0726173c1ec8c8e8b9f053c00e83930ced0d8e1b2814f003a1b8c37c836307d50d962e8801d28960d9436385cf191e19262c585be8b9f00740a7944b191e4624324832f13b214ac2e792231f3d1b1e00e814f289619de33b8c8e89bf007437c88f526a6137c3cf46778a9e18b226fcdef073a05b21b2c299029e007417186f913a10a6600e944b26d9053e00e839906ca007437182e30df2137c0a7829900aa0c249d98ab90c1241c222fd449191d0f9632c845e85330074a248c8f27ae0f92105c20b053116ae32d845f8ba630242fb43e5803a51240a7836509be0b8ca518c8f1eea1be499b9143234d053e26f8365003a1b8c17186f9029e01541848127157203fc3df414f86ca137c30e801d28920f940a7845f04e619da1fcc29f01320b620a7c36509be1874117801d28920b4c1f2836509be18740a7827127ae15841fc414f87ca00741b284df1eea1b8c17186f9029e450c10243e587ca0d9426f861d0b5609cc36346c98cb60a6a363c65b278916ae00e836508ab1b8c37c83eb8baa30243cd43e586ca137c30e822f06ca528400e944909be1b8c1f580ff23ae16ac36382d307ca1152363c0fb05a6158453686c68b570074371836507d61be42ea8bf087d700741b284df024e015ca2482d30c3a3dd431c82710d920fe41ce8d4102d2) (ReplayFast.packedGroup 6 0x89c125919c8c6711e442b45cf85be3d522e3c4d31b3e536a2e0d4b306ae3ad22d5c4cd1bb10c6e18d814086bf1bec1af45a587fa1f622cad4d1111d15be37c8df288c3178423044a3841a128a2a1c93d0ccd0e1e94b83868a8303946da453f8a0a016c9a7453b8e22259208fc541023d14d68f285c48a631bec32b88e08a530a9c9cd4525a9a61ec2276c71917290d1e5d684d9068d132e7c393a0874f04f43df437f81b63eba015c02b27190d7ea68879b209e0afa1a3c3390a590cee0ef854110890c8e2698e591bfe15e2190c6bb0d6a36e2170c4d126ca0afe20083f129950a0e9ca91ef0955099e26985830a4a4c12125d32d02c5089e0e8858d18a5087e5f8890083f7173c72c402b805607161c993908343171c01c86bf083214b20c4c38b04e5058e0e8858d28724942015c21f0c0a00ac38c8a2081c717541ec8f72811b4ce417b402b811a00aca5e408d81c60234297810ba2f24e32071c08d0b1a1b2c37788730fa2042c32d93d902c606249c693ed03a21c1c85a86b5015e45740a6822722f20b7459e886711c61fec3db8321075e2c7c040849d0342203c2fc80e28313042c9e1808c82c7099c085c71902c60234085938d0d961bbc43a918b0056087c5948b85224e07443f1858d032a052c59194ad071e2ce20b1c71902c602340c4810b271a074436586ef10ea087c5048711105e462c2c68d6d1a9233b492c810d23ea0654696922682c71b2c37788750e3202349c681d1231600ac10f8b29038a058c1d341c5a24e4b320c4c08d02164e340e886cb0dde21d4417881f0b1a062438c86ed23fe1c449188f8f05c235220c4c21f0d961bbc085808d271a0744265858d10ea1c643f193df0fc6462c92c810d032a052c8dd83468217194c9e0808c8137110c2df402b811a00ac04d810b0b2205c4722853882e31c642a1410b8136023401581fb0d961bbc43987d102160cec3ad41198b2202bc08c9424821705c415f409b811a4e3401581fb043e1bb40e8837124aa45e4297886702e237cc3ad82d501d650e4a4b8711050627ca015c71900560c8c04d852f011a4e340fd82dd0dda45e465691190c4e3fd4365853f1aaa34cc6a784c9043a172c3a1865f178a3aa204dc719011a00ac9c6824b0cb607ec19186cb0dde21cc3e8833b277e21d440f82dd06be1d1c8ac81c507ae02bc35d86bd0bb2174ca0788a10312064404d8e6702150716376871b1fea0714699435f871e1d1a19dcb3d10ce4a2c51b880e8057092c04693c3049a0c8c046824b0cb617543cd833b005607ec38c86cb0dde21d440f87e304a20f5c6c38c51038a3102191c24b04cf4adc046409b8cb617644a7809b281d092e38c832304ce0dfc29481fb0dda092c49881710c4e32b2133c323011a0dfc9c681fb06be099c0b8435f83a2163434d86cb0dde21d440f882f0e3213b2191c37f03f60234191853102e214bc388871906be539c88c4531857e0c8e0468323271914a6046938d25be099c9c6838f03f605c48cc44ed97862e845d382e1175d132e96f81d10b1a2f5a1bfc08d06f21e6c1eb81fb099609341bf44cb8ca653aa1bfc6cb0dde05c443a881f06fe1c7c5d381c5175d0dfe5d58ba486f3194c9e041fb811a087c37681fb0b220de432d915917d10de610f81fb268a02342c8938d043e1bb40e8837124aa0b540759439032e1c445f68283871e0c8c9f942278cb6087c37693d917d107ee10f9345043e07ec503808d271a1b2c11382678a5e45e2113c6ef10ea20bc40f808d03a2163410f832304ce0a0c170822686470744a0e42e1a676241c8c042838e322f92133c71917b507ee32986fb011a087c0fd8df3044f1c645ef41fb8df6194c04693bf043e07ec29f932683f7087c04686fb0ca64efc3cd83d70d961bbc43a881f038a53ac5f2871f17c50236046821f137e07ec046821f099507ee046834b043e0d444de411f821e3cd435486ee811b1c64510811f0e32099c9c6821f0dda089c5ae8bdf19ba47fc7fa808d0cb61ecc67b8afd03f6340c313943d172a14ea0fdc2dd1a0e1b2c10e85cb050633cc26681fb0e624dca141c38f178a14c432f852083f713343e08ddd0fa607ea046caed1a0e2e9c876808d03fe1f2c3b3828304ae0e3c6204227843e1c6450482670e322ad49c682670e320b844da8711044e1b2ca2887cf10fa1bbc297810f0f9a209449187c522f60b74191862706f20dfc2948bc50b7e24dc38284ed0d763b92294cb6717524e3c69281ff07f7172c7a7437f9ace35242e584c90d550de62978d408647150429786ed194e4cc46a08cc1071e132488f8153186d089e36594510f9e21f43778541064635b41138cd286471b2ca2887cf10fa1bbc2a0865b0f660c8c3e286ed0c5a089c6b394f11a91089e32d87b328a21f3c16e8227015e172431986aa844f196c3d983d707f60dfc28084c5044e4e3a191c5d30c4e02bc66083d709920dfa170c71904ce047c9c6821f24be407c3769451021e1c6c3e587cd0e2235745bc8ce11aaa1d9c41285a516f63d441708bb5011a07fc1418257071e3152170c65b22b2189c2ca838f123d099e10f86050f360f5c329811f043e0b8438c8bcd15ba3014087871b182e0c8c13387b317e6446c60843238e320b843cd821f179a14a456e871b182e30045978443271a3ffc5c981ff011a50c47b242e18f36))) (q (ReplayFast.packedGroup 6 0x922163c02b058d10b63cd940e874f1ba48e883a700710f7e32d820f08024c221edc7dd086210dc88543478cb6176410385f6853b45f489241f983f22aa2124d41126ad0466374829c800f0ff408c4005800a1bb44fb839327d2001600382490dc600141a289f70dee156c6d88019068e0d4e25a8322868f09249eb8006864727143ae89fa85af27244ff83531489092600282418efa1d0a066c9cf14960d4c50240058726001202dc2ef08b500169c18007072618dc003869b02520e2c3128249000a0c8c0668e2120c20e448d2816900b5033634d8129004e18941c5834525121b7416b921d0e763e442118247019a17942f786cd02d2090438989b90092299a120c9b50092298a066c2471f22487409487b302da1b2412085a101990c8e1248007004e0bde4e189c5096a274a16bc345076d00161248007230e189434d85bd048e376c0028b6504cf04a424586c6800b461c2de81cb0d360d149448b650716180c09486250dba0d1418a87070ca617942f791d511ae1b34a22848b0d1e099c00288a50c422b2c5938bbd0859092612480068507162c2e142679e4a2cdc7ea42498cb2162c312869b048e1c1a09cc5490271090e36e8d76831b2f7461d8ce7174633a416f8b20814b02944f84007831a07e4003418d8e36001a052ca750252371c052902b136d001e0038aa90e3e06320fdc9c306ae27e20fcca0306ae27320efc5d51b25063655d8007800e1caa06fc775138d023628e92ac80331ddc4e140078c4a00648c38345071646a471085e90be217cc315800707260edc8d2921d241a1cec6c9841f01a203ac2ff8467264a02348f18f2102d2016c9ff408d8e0e1534a4a81fa80b70904a3c4007803218ac2f985f10bd238848d4838b068a0c541c991a5011a478c02d94eb22d236dc9028d93000e037c235818c81bf164c979940b1b02220c40492410ffe1e6412d88cf0f42077c422887107be0f6c0f380f5095d016e00c862b068a0e4c8d285f30be246a41c591571bb6481434a86cb083e50dc2ff846700b502368d2862b0be217a471091a9230e1b742a69495084225449f2926705da1c1c17b81fa80b74ffc5378151198900661a28019072218ac02d83b705aa03ac20685930cb249aa02dcddb003207348c3805b0c56157c1c883930dba034404694eb269617941a3408d871618ac0469187068a0e6c97981cd0d1e157c36e81f904860c8490885f722d21c1406f80a3004608bc30440df833204ac01180de8487146c2f0825d095507e6315933901bf08bc121408d8ca61db43cd85d50119016e00c8391230e15642c8805b1bb60b54075926b0cb2103202dc05b0b220e2c1a2839107260edc0e680d101be1bf4278832281bf0d141c591870d1e15642a683910dba037c1908e39050617dc38086cd233a07e42798111048708e49be41f98b22522499e8687004608ba06fc90b0c7e19d202dc6fb09e21e6a00cc62b068a0e4c8c386dd07162a3c1c880d101be376c07582430abe04a4123805b0642484400c816909b204449ff88630f2d00660fc93ff24fa2af400c8a0c848f04a43d08d8112ca2e54331854284870d141c8838b230e1b742a682430cee0c841334243868a18ac36e8243064238e42064243868a0e441c58393151e461c2a6862b0846034406f80eb0d2a0cf40a1890b006600d431f826b08ca50dc99284f10a7e07ee3d1840a81bf0e4c06f812927fe1e1c36341f98ca61e6c40682d703f1016e09e85e10bce016c4a740dfa30e0d141db8a8f0722389444b862b07260e2c1d486ed062a166c2a684f108461e6c0fd816d0d5640a406f8249048e090c77946ab87261b549be419598c2242c0ca40cd8d5603346ca46c9845e438408846c78d8e1b2200cc7630e3e2ee462c8d5303fe00623d1c68f0e2a1c4c6638d371a9e3aa47718d1e8f0f49f44b243ff87de0ffc8e844f1a30e179c278460984724ffa278c6dd080213c41f892a4836f1b9c3044181836e06023a3c74728951df63898db08eef4a1c51f477593fa0d4c521475d86a629023a3c2e30dba00347bb86290dd51ce639c83930e551d0e4eb8bd914191ce639c87130e3e2aaa398d1a527c91cae72f8729939a29241a98a028e3b1c8c4e046eb845e4abc9f246d5867a08e2366c6dd006608bc6264249a12e092476446cb87223892364cfbd049239ea363c243048e39fa355c0cd1d9108e611c8ec31d7e3aea11cc2430472091c767451d8a3a0d0a2f0c5170fe10bde1c582f6885b3a3406a8fab1f362f2c746436198da1c4c634429d85de501a06fc68f01be211443c829d06c248a4582429da09a412c2168eaa83d70a7415081eb031107e634a81f908ca00dc2f082f68ceb164463081431216135c9a4948888b311646fc40df9e2e429c80d905121e2037c33a46a98d6a4c948b1878720111a6e2ab91868d0f1b74342c6bb0d7e4ab233bd3f90ea50d1e7af83468cab04f472442c7858e356ca2c8cd88c1341c407c93e4891725943898b9488b713746f343ed8dce0b8c9bb8ab901fe41c430786150c1252a437f92bd00150bc632b885123820bc2162c58f105a0fb422d828b0915065e04e86550b263c9c8778223225a065c13280fb05b249d4162848c8ccf199c7f981a9208d199e0d281a720190f06702848c875b1ab43834269875a472c134803884974b941e08194844f) (q (ReplayFast.packedGroup 6 0x1afc0b18ae7226a00520b1c3d31ca600340b18053299a05ba0c4c33f2125058e006816282df046462e93b902de4bc43908188832700342f98e530bde053c9df82d31a8208cc338811918ba064c0b78a3e83274bc40c4872114220874525418994420874557416f8e422bac6678bfd186e35bc660414f829e30cc206414f8466003416985f3029e0ff4206416382c6218c4c84163938627244e78e8f1339053e3fe8c5d023104e60068d828233270408bc72113a501b6907870e80931ac4342402d8d1e09ec4349106804f42e424f90be80332e544b286690c31001600280c700321be437f80890746009c00683451baa020c3ca92ee804f001408b80050032022404192ef000a00bc8294019800a00640168027003a4012013c625000a534406490050442007200cc02d000a0d54312802d000a0d541a28db1004e4a24315872909720062013c02d000a0d5405f80c9018e49fca688691068a4a4c343802721fe418c1d1402d800a00b4312806d022d00b6002802d068a0124006811916d64ddc2aa858924c61c1a08cc049000a0e4c1a2802f0e8e25ec4bf4049800a012408bc89911b60d5c44e4049822e001405f801f0192031c93f8085010600b41a2862b25122c0409581191f3a01241d98192809300141a28048823302fc06480c724fe007c0178139121a240c25c88fa822f001405f801f0192031c93f8089005e02141a29293131a045c76e8119113204e444c802d003e2dac09294d10cb63e743838db70b161cd41ab88da82730b54109823882330014016801f022e2dac09280c9018e02fc93f8345252626341c98031084a18ac48b88b5113204640b784f1115d046605f801f005e0b541098266822f0e4c0fc8345000a032406380bf24fe4a4c0248089010a26341c9857f0062109431591870abe37cc2f7902907b622ba024c0bf003e031c041802d010a04940eb8892800b0d1400282e3009204646ea86b7061a045c37f86f90e06082409c814f0c4e00341f691e1083231ac1d1414f9696152442a4139822e04643138625027214f49f04139800a045c08c83450df2189c006862501be513c0ec87b705a6294c407871104a9046608b8049000a0d142e9879f1ba9045e1a280050092462406f81170dfe1bec8ea811905a61bec37c868f1012203c0a6813907561edc47b889682731be437d86ff173a2e5c3348b408233375406f86ff0df647542848315001a469421381190ffe20248948d810772104c46784a10812490c4384117868a00140248163019b462402a8209095e1e7a024c049000a189400e8717009201b40024049800a01241a28dd50be20d146ea82e32312045c39886dd0dc61ab41b14049800a01240dc80cd02720012066c049068a00140b180cd0be2037c104801d029e1ecc1c592c104d6077c434868f23462c2c1b09231207a4e0203cc00d00f1058e00283451ba904e6024807881bf08346ea4049800a0d1402440cd800a0b8c1a2830c80931b7417191890dd608246ea40278d5e0c82002c005004e18ac4fb40278e7200141c9802727d24e0a002c005019a0d1439c928913ee196c3d983930092037c92a93c3277e1aa435b8615067a393a06fc049068a1ce4066928913ee00141c9865b0ba60e2c06f812902c606241a39309041e016c26d8419131204a41a292890272178472741638252196c2c58707027312ac3d040df8cb604e465891f518ce14c42f9812500661742066c0490dce1ce400283450c4a27dc32d839307161ecc066858d24aa07449e193bf0722058c0ca842d0d720a441a1802b0c1e21940a640cd809218944fb800507261ce432d80cd1006158c06f81892612083c0db85c507221b9c0e983b301420bc40f541b78c2a07840fd41898be600ac9c140df8cb6162c98840cd93ee196c3d9834507161b9c2c4853111c20f7c35b86b9127a1e6406680df0a0220242f9850522fa06dc235860f11c6053400582490c6253343db93e9160605dc3ce40df8d724b5c139803327c9033635c865b117e0ff414981b7091a183c148800a80931ce41a283970c5a001432d8739068a1b741218049278609649ec868f0d6a1ae406f80cd1b621d0c334814c81bf196c2c690b5256e49540e88391106606542168291068617dc99c822e80931ce4002865b009236c400c818901be0d4c1ce858b091a1c9c04c932901a1037e37c80cd05ae1b441a287390486037c6d886dd0dee14bc1eb85e722da208c25a884d20c60c8c32f86cd07fe07d410a93e483130904024c3450e72090c09486dd0dee14bc002865b07260e2c3d9816f068e08bc1c8816d08b606240fe820f0bd2091c3838687255a16f416d91d1076e0a44024945b03c6122c09941e3934e29ac5348d9b13f5012609483d5088e012452b8a5b14ce29648e3856c809301242d083da83130d1c32d85f70406062435e94cd00424f920b7c65b0f660e2c1a2824302521b7437b8275062a17cc22d933922d608bc0b782470e0e16f41db82cf1c36078ca3c445b8486162c22d44f19dce4be20c4c3470cb60a6c3cd818883f707ec532442d8cba02742c9926a84431a4483141e39cba39b40f142038cb610b20f1c9bb1cba3d1447581e304061e3c3c891eb0e822e0c11041f99f9607e202dd1d1007231e449e805a895f1aec35a85d7074d12ae29d8dc688b7091c89c42498766) (ReplayFast.packedGroup 6 0x1bec47c411d8dfa1bec38185f30906458c920893d04b611bc077cdf50e15027632d87030be61bf437d80cf013a00d45be8482813b196c38185f3281a00ec37c8207013a06bc0778391028a170c7fb40ef8be606bc06780c30e06503424184471b96496c37f819d0df20e8418a893d04b62b1ca378809101e24143d6849501660a8c72b409d8be61c0c32d848c807700ec896929101f6260495b93f28077001c4aa8f26800f255400340298dfe3ec48cf4007807600a42c9809d0446001c077811c807700a42c991850076065e315800c823b44b494880fb013a164c32d83c081df196c38383b50d6e1ab435a86b908da38041858235006638140cc4029811200a201dc09d0cb6083461980ef11a243bc1b285f7023a0fd41f7800d0c5a00e40cb8f2716e60b64131803b03e21a4c6f192751eba485c7bf8ee885e350643e2917b0fc2389c3ef8e3285830014511424189a219544ec42358bee1c04360414f85821bdc30581090b7e4b4c38286af046a053c34a85c50766401a11ac68f046a364a0a7c2c10212053c105937c829f053c2f981e102120b0437b860b0b7e162c2c685c505ae0904a6185f31cde2952160c1090b7e16342e286250d2a0ec478d414f8b7e1c0c17885c4821304242df85810b16163438187051306171436b81af226e44d417883b10c4a0c0c1cc8327065e04a478d852b0d2238942ea86c121c20f440a782a10be607849c382c08607171489b83b102124d8a160cc6f17a231c41608ae2821316fc38185c522a2042436b9137002a0bc418185228213454408443038a5613743ac4109801a042217ad1c714ad05be0b78c5c85e302c4267924f0db600d426d8527035a0cd40a042c1821e04ca156c4fb1c0908f60118dc8845b01fc6d940b9a5e202e20e6c1cd01a1051601b822d004a051437e86fb006a00dc16082ad10ce1ffc93b814d0df21bec37f8037101e08f417888e304e620243188b850e262e22178c14d0ffe1bf435a86ad0df21bec2239163158e188c2fd8b34855b1be437d86ff22ba0bc40a280250dfa1bec01a8037055a0b061609324855b0bc43ff814d055a018c0a286f90df61bfc01b880f05ea238c1d082730762127400688091ad21edc93781e70c6246a439982750e5d0bd637e86fb004a00d401b82c085e300dc11642c1a2c63e1c6fa4145806e08b437c86fb0dfe45743ff82d710ce1bf435a86ad0df21bec37f8035006e053442285f90c46101420c83cb158e4c941d0827327e60ec40a2880f101249a416042d785ae00344fc8fa9000a284a16bd387000a18d459f429385262f4c00682d718e50ae61b3801485270b5c63993a505260e4c5fd4293996e0bd45cf82b905260bc465942f5996e0a4c6598303196a172c17a8c35057219842908b4886070b5c63993a505ea0e5432d8c3505ba0ae41498cb316923ee43e9918b0fc60bec6c381fd04a250dc14d82cf0ae50bd616b8c73071e4e92178cb4905b70af410e93db21d90b5e3908cb6850b0af414242b9969200141a48bfa852732dc312871919710a160ff876884f710c412a426994e210ec2178ec484cf082c4ea4207841e081c01c42559cda01c2121c2430d81092651287151439091e0a18f7f0281090e0f682f4820f1b040f781072459037606e8076848303a48244239800a0d3c63a42158d02418a105c2391b09080e02c8053281d07ee77d8eff0ad63a920fcc23b1df107d69b5884724b107ae23b913309d1078e0da839e83bf124423887c2837310a43af41b7870646fa0cacac1240e144424f94d90229062687081ee8233062408c89de82df05bc0ca81b7046e0cfc2878e94836f3b142878e92832b112c122823f1ff1062615e82b9149d05be0c4850f1ffa237474b41638e262a420acc71316d104e6a22945682330ae416189ee802b00341b98625002904269f785c4802b003400a80c78dfe1be41d04015802a031c75e800d073d02be32389a0802b00341b986f502b20054006813902b20424057800d05a6225400685ef0be64efc18887fd0652199408c415982122254057800d06e6015c18286f325e6379209cce5505ca0e82084c0af0be6003400a8163015e015c006837302121bcc2f393b2821313f491740af801a0dcc37a80af002a00349c283a0815f00341b986f502de0c0c0068373032a04e40b782110412064c18180af002a00341b981590baa194c37986c109c21c1c1d083a50186033c34a809f036e162c13481d90ffa16640848946836f0f44406419583c21bcc20b4159827202bc0b7800d06060824108801506e61bcc2f486c109c205641d04193a22e140a0b7c139002a00340b1ce53074104e600a800d06e60c2409c83650dea17dc38285bf25be0e8209cc00d06e61bd40b783090f360c1400683730de6105c34781e1108a04e413a84a3068e1ff41188f15214a1cb48674139801a04e430e87fd0462058a09cc79b0b363edc2cc813882df0c243cd90c902de448c2e28411226a23420b7c305001a350464883a082c70764169816318ba535a0b1c2d3050a082a09cca6114be296452d8a630b56295200ac015001a0dcc09c8671001a078434b414f84d61732057ce55041a1af40574015801a0dcc36b85e70be60054182805709ea2fc49b39316802b00341b98233027217cc2f786d70ce2394c0a78d41277e24d40c98e552246))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc15e84be813342fc24a8013033a42e404c8f710292417c0768ed1215a00f403190bb08e607941bf82b11a61018e768803d01da42b403184950026034c03284bd1a62204c105874d0d3e09d413c80ee80cb03b4856807b00ca125406980c5018602fc237847703d61a9485b90ab078a30bc15184670c5e05343d592570f5e4a1496c885f0082069c80080592066040412341f383e63b420a4c1491da107ae23784771e620f1485b41498346125400980d3018a07cc40a883d097a130c237847308ee42ec85b8c2f0ad22b12031c4950026034c7688063217611cc10384bc80c7430403190ad1da203b482f8065002605240f5887f040f07cc40a41eb80c642b4076905f03463b4424a801301a60314336866f03d642dc0f98815107a12f42d4846f0ad230ba0f9c013250a32f20a4ced120be01ec00980110e7e32f2031c07b00ca125400980d3018a030c70c82af054e3d6c40a881310224a143a68807181e01040d490331da20794800803d21760404031846f08ee05049fc90b7068230b40f7922c8133067485c8065217e004c07580e9215a417c04c90bb0102052486082a70d3a15020a4d0bb077e3b4485f801303e6052485b41f38086077c23888150fee0f8a0a4d0bb01d2417c0d180eb215a3b44062814921560a8c12985f91b221a420a4d0bb01d63b440a485f300833b44105804120f505261df8495002603140618e190e7e481c25684090bf21424288863b0d224004386864311ad0266074905f034603ac8568065092a004c06980990e7e1d24942920710363c740a484bd1eb642ac1dc846f1e62430204cc0e920be068c07590ad00ca125400980d3018a026425e8f5b08de430410390ab1e3a07cc9228148840f1a9479888850c1619aa0f9c0e920be3b4400980090665052600980eb215a3d6c860849501a612f423786a501d2417c0d18ed1018a030c70c84090ede142428885f92002221431d90ab0e12357c41f85a90ad20f4423286c1006a1b8c0a4409981d2417c768801301a62054922800301d642b476880c5054e0a8c86090ab0c8a026423386a5077219ac3b7870d0d19026607590ad054642ac15390c101323b420ced0bf092a081c11190bb079608947b880eb1da242b415382a3033a430485588151e624a1404cc09908fa28c485b820b03e5089600982250e9e4a1404e4225a17e081c76882232176125411b90ad01da089211bc3cb00260a9c151819d218242ac40a8f31250a11bc65782b10d3d089611190bb016e125400980d3018a386482f82250e7e1d143a488390f16206c25e84c308de11dc89790b70ad2169c2d485090cde516c70e90c10c2e42f42ba85b302ee40ca112c0131979088e24a80130446205494287f7044a42b40758235813a3dc2112c2a71da2430400980b5216e010c23883bd07c5088e00980d3097a11cc2388f71216e03ac85682a70449081e85f8495002601847b880eb01d23b4485682071eb6067486090bb016a077c85b42079da2417c00980d30005067600980d3097a11bc0ce400380be205440892850022000c038419da25e004c7ad90c10c1a1a94a2d89710c75018685f84950026034c062807b033a400403081a9100e1d844088843097a11bc23b8473216e42ec89785690b4e142428681c19c3a42f20ced0bf092a034c06280bf033a417c0e08ed1215a017c1118c0f040e40ca112c0b52181081e0808ed1007a42b400980d3197a1d043a4874d1036081c03142238026034c40884bd040f3d6c23b90c1016a42da0f2ced1007a017c85684950026034c239837f097a34c413a82791022082c8558c0f240a0e14819419d80f642fc0ce81070021067600980d30e7e51b4768410780be3b42009c013217a036621d8ed080270d7406280d90c1a004a06cc35d01a6031470c90bf02ae42dc6e983c31c3a375c2fc87930c22142428d8515200206a406c90ad01d603b47b8905f0b6e06747e48057020d06760bd8dbd283d041e06180bf020d036606180bf01b23dc4029810785e6474481140d9a1821a7415382af217e06a4030849701a6031470c807b10be210433e862f1b9a42ac49580d9246e041c1054157886e3b420a6c5f3232641ea08ec5f320f503be51890aa81cf377c059c50b217d027665e8ed080c7024c048827902e648648554047834642fa009ced106ba10dc6e990b680171c0c32d800b002617cc145848c80271bfc37d800b1c1600ec49e825b0dfa1ae435a86ad0d6e11bc32d8275046a0fd41f7946f0ff61ffc031801305421e7499280471ef624140a681a707d5004e37f86fb1c161ffc03186fd08de09d4009828711c6203c24880e7046e0a9404e814d099e233c48283bf0b5a069c112409d8d3a31145b781571671002e35a8e850dfa1be437d86ff0076196c13a800b053e465c3ab801323f64c9440488e30ff602cc0f88861239207944f4814d0f5a18c415580610e5d002e381865b0be6123404e80990cb61c0c2f9940d0906002c0a684a72429002e01d925b0cbe002c37e86fb0e0617cc32d848322c6111c01d925b08de197c35686b50c46490449e825b0dfe51bc4078ac70ffe03bc34e87370bf62f0204ec03b0cb6027404c86fd0df61c0c2f9848322c6496c49e825b033a053400587a9023a38dc6fb82f91c6a385c2fd80e5192904760a6811d03e31ccc3db419d8dfa) (q (ReplayFast.packedGroup 6 0x20140c58749197a3dc2074c46f029203fc85c80570126004c6ef8409217600244c5847b1f0e01c47b885d90e8203a43a69033012229dc0b9913b2001052607f90b901f203ec80090330292142453b9153189e3b420a4c09301f2400407f90b90292157c85e41498a1e0a4c2198ed081ff015c0498e190786100c237815f206603fc9e8803301e203f407c90010292174c73b8bf10db232ac6454149834a0f0c7af8421083e347423f90bb0a12123c85f8a770ad61dac9058d9d02c2114c1bb8273125503fe04980570786100c2c98fa50292024c2f380ff01fa015c1e184030cb238645f88611016a108445890c10a32402c36d90bd067621a20a4c09300ae0f0c0a4415f8126015c04280fb07864f440a4d1e1025503a607d818303b6003448040d98a1a42fa049c0e9217a036407490bd012604b685f85b114b9024e07490bd0126057c85b8fb7025a42e40598148825b3b44a588749103604b40ef90bb28b644bc306846f2182125c3e1414981d2057c85b8427217a139476881492961057e049842701d242f427283f3087e3b4485c815f1ee2104482f85b901662a2a0afc0b3197a05260a48744812703a404990b90a12109c85e84e51da2313c0a4c82b0a8a04b62d890be8127369421384e5002610fc76890b71f6e246402194b1225e103c3a090bb1cde1fd404940e989ca13ec85b812d01d211bc7688157008652c43a087f50776110485c412d825a11bc206412d89f642dc0ab84e51da2010ca5887410fea0f9a074c40d0ab21e9c27d90b7002611dc7b88411081e417c0b9818720663b440cf80e529621d143c585bb037d0376a588471077a4b8c3a040d3a5aa2a2204cd029217d024e1de83e0811f10cc3678cbc80cb04a409280ff09fd018e768803d00ae142470c83c707920f141e18cf9217642e41ae8e1522c10186024914e80832544800401380c63dc4768805f01d642b485f806120be068c2db8041092a019400980d30186024c855808f0516082c06e873f0e8a1d243c5881b036e070c43f9033056e303a049c05f034616dc24a807f0546357c78e85410f164a140e182c301b9023e03281f7070209aa031d0bf00c2417c2db84950026034c03184bd10261d340478091007a3b42047c08f1f92018482f8041018605cc0bb809880c711dc03190b6811f42fc030905f0b6e125400980d3008a05ec11290b700c64de40484063808203142378473185e42ea030d0bf00ca03140618e2501da3dc485680611f92018c3bc808f04ea09e40a490ab2066069c0fb826b02f203d469c408f80c61d3c06180c51c4a3dc4768803d0082034c6fd8f53012642dc85d846f185d018e06180c51c4a07cc7b84061818603147128f711da200f402090bf00ca1acc35f8013017e386407e84872066069c030806303da0c1c56983b9042617cc13a90b708ee37ec6bf83e280c7030c0628e251ee201ec768803d01da42b485f84950026034c105907b195e546413e8741054e0a8c3a690c121563d4c04981eb2175018607690ad018603147128f711da2004c02a8057041641ec85b8caf04fa4b2c6fd404180ca1afc2b4804100c240cc2bc87050b0a018c7b8817702f2417c7e480ed215a023c02a8057041641ec15090b704fa11dc58b408f80ca15a402080612066018c7b881791f921d4c0b986bd0d6638649d9406380ca1afc2b480610af2161438287530afe40cc0208173017e03a482f81751f9203f402794a1025a0c1c17291df05ce118c2e84061808205cc7968064808342fc24a80650026034c0ce8f71040e417c0768ed1215a01842d88041217a42e403180b72002023ca3b81c12065023e01e805f00f61de491092850ea2057c65782b1011d070607690ad1da2004c0a4886c816f040c28d895080c7010485c90bf0b6242f403281a7035240cc800833923050186103905f01da06747b890bf038202dc03081e52172018c85d41c181a6004c85f8495033a3dc4103905f1da203b48568223044a42dc03285a70a120704800810312a1088e01e883d107620fc942874d102e32bc04782bd0985081e0ce8f71217e1254032801301a6030c2db81a30446400411290b70382169c4218206838342fc06285090a2214340e090b8844b11dc9bc8af8833b0194061819d0447040c91242078f1a06fa0ced0bf01d2417c2db80eb215a3b4400980d3018a400434187890f0a1e349428195103652c485c8f5b216e374c30690c082ab35c4819414980ca1af435986bf04ea09e41c390aa81df124485d4099893240ca032c0c51c3242fc04c85b1217a010485c844100ca02c42118ee9229d019622085190a2a2c42020c0c3018a42fc2db905f1c4a3dc4768803d01da42b400980ef2176010425b847700ca42dc86082a7029246e40a6c5f30415052623b90b7215a09f408e404181de42ec06180c50b6e417c7128f7100f63b4402f80ed215a1254009804104ea09f413c907b215628c48b390c10c5e0a9c34e870b1536167c6a288188083030c06285b720be38947b88ed1007a017c07690ad092a004c069869f0e9e1d549229285103632bc02084bf056a05542ce8d230be642da077c5b720be03b485680c3018a38947b88ed1092a004c1df847301de3d4c3a7874b248a1fbc6ef8597089d03be239801301a609d413e827920f642ac8b3862f08a2202c3f792851022) (ReplayFast.packedGroup 6 0x39e627915301b3045485f4059a17e016421384a51586039c89785690a1200047e48013092a064480082bb0b6e12cc06c905f1ee2061470d40e7884e2b0c28484a508de11f47b880d90322400206cc0011f92004c0d493eb0ed639e43a6895920bd01667688427158614240008fc9007e40cc02c846f08fa06447b880db200205e40af809080b33d7c1e28ac3225e50843a9840300b2189416340b3834e42fa037c1ad0002004c7c5814303ae0774010933d0726161c04c400980120f0c21f8ac32176023c20e848f1da203840008fc9007e16bc0098e190be6036489e881510264a143a6806f0416039c0598f7081cf00047e4845512b209d46ed905e81b300242f983c3087e2b0c85d808f242643049ca841d0cfe033c0098e190d3a42b405980d90b2a00ac31288ac81b3162c244865d05a902ce1e18053236e4484201408f88de11cc20180531ee1009e1e1843f083a42fc06793951da2386485e843b0526143401390008013002485b85af1da200f485d807788822b0a01ed4b11b5a077a004c0011f92002480090b7217a139c06c8a78801300240d690b70b5e386476894b10e92206c0ef90bb28b6009e308860711ad00264bb905f216e42f40008fc909ce00047e493f9135205d48194001800200f407e8009216e009c80080f902ee023c768807715e23dc2047c58919623c12013ced1011e03ec81980272172002485b8e1901de52c424b873f21822b0430d850914ed023e00490b701fa42f404784391da1023e85f808f206603f485e8f2f22a61d14768803d0002004c70c8cbd1ee246d4891840e811f002407e803d0166121c6ff8fb7011d02ce07e85c50001023e094812700aa4532021c195217d009e00490b7092603bc768400981fa42f401e80010b5e004c02b80091e6e13f42c585811ee202cc85c80e7011e42ec78c90bf0b8a009c86080db0a16121c89d90330cce400462d80f700864074408866d0985039e05990b901fa10bc85e40b3800200242c584fd078610fca0b408f9da200f400980091e6e3dc407e90bd0166023a004c009217203f485e803d002610bc07f8815250a039c85d823508fa103a07fc009217203f485e842f092600042d78ed101c2047425e8f7108de32f43a2882b0be600ac059854681cf03f485e842f248a039a004ced100123dc407f83c301fa00f4000807708de11cc85d8089094a44bc21f8dd327a210746f08da280ef03f485e843b197a1d2440d80d5000216bc0ab84bc801303f485e803d002646d4207847d08de42ec2488ed101c210ec08e881510264a146ce948100e201dc83d800924b60a2c22880b502a103fe07e90bd01e203e407d90012066069407f8f7101b204dc3b9881b1da2047601e8013081e03f485e80010b5e038421d806281ff03e480080fb2066069407880fd217a036409b91530e8a3b4421d8cbc81fb00f40008e1901fe04740958187216e13ec1e193d1282e03f42c58659091253542e98e76830f3b440778157892a42fa095c44101fd04760008013007a103c2c591b51c3244e207fc0011da216bc85c80ff06ba124c07080ef216e13ec095846f097a20549429481023904ae07790b701c200f400085af0026386ca0b8f71078a32f485d874908e654ba07fd0b91da2124c07f80ef807a00042d78177296236b43e1406388de11f407784bc807b00f47b8818b1b82000201ec001007a3702023c0d5197a011c3a2403d9da200f40ab90b700ae05cc0008183039207448198187200203e43bd93192842018c0c8809308de11cc8a490bb011211ac897824119a244ac09541919da210ec1ae851b2179061e0c38ed1007a03543a5873f23da024465e90bb08de109c21d835d078a42f48a48ac2830f2b043398b051a7e47620abc17301d3261c76840478f16011c0df4093997a03546e24001800242fa021d2071582102400b8136800303a485b8157217a010c0c381731da2000482f81910a160582000c0930002400407c8157217a16c407490b700ae38643bd9319118a04ac9a98dd4832316cc3c58c4f02c100060ab90bd01d242dc0008042830f055c85e80e9216e015c021809322764004000ced1084e00040b0c43f2171000607081a9000206544be40038346039440a881700064a143c58cbd00ee52047488f71056641ec92d90ac81d3055c85e90bf0b621254074905f1da252c42da874902e6206c0bb87c282bf384c53b415782ae3b440af90b720be0394021842729621d2440d816102ee42fc2db917682ef004c2378477081e3dc20b0c15f216e52c43a2878b20be03940b989871ee2061c819819f037e16dc85f415f8886010a0abc04301d203fe22190b681d33b44009916502e6062c0ab40438126004c07490b701fe3b44021905f0abe1424a58873f240e2b0469190b90a36400453b9033030637a20a4c73f240e009c6d040438292010c0af800d0ca226920afc043012604a2021ced101d242dc0b9804302af261c7b8404382ae05cc0c38191206601f40cf8a6301ca004c70c8ed100be010ca5881bd0e7e1d141d4878b037e12c440382b71b5642b20a4c0e902ae42da07fd0bd012614f492790bd01261ff2074c0ff012603a43fe90bc81ff03a4049855e81d3103476880ff217210c4074905f217e16dc52e40e981fe42e42848c4f22a6038421884930292015c04980e9024e))) (q (ReplayFast.packedGroup 6 0x384860848f00023f2401f80032176020480081a9007a42b4153814d1d1500f60048db720bd004e0008fc91da2017c00b800920be000c85d8013016a430424e80e1008200f428d90bf2002027407981a90ed62d1c8e9822d0e9a0a9c85590ad07660b4413a82871ea63dc201ec03d1da242f421d812c808300f400b80b51da20a4c21d90bd0aca418c2af80031292026201ec03d000601042f79140808300f42c5800920be38640298481031e002482f8e1925ea435201ec03d002e02d48608041052629ac25a8a90808302d41e19289178a106c2f9847f005621a201ec017016a43041e180032176000420e8dd31c0647d49448bc5011e17cc01583d9115a33aa00bc0172172000c85d80011f923b441ae803f01c2011200bc00920be00440d68013002e075c01e80170a12002482f8011035a38640a38049000223f485e800920be06b40018fc9002607540a393f90716461ca2590331dba371ca4893b502a6511a01ec0170a12002482f8011035a000c85d80011f92004c4a88071020a040c0eb9033061a42fc2bf856b06ba296c4d685551401005e284800920be004400190bb00023f240b98ed1007e01040389033217e0d740d3856b01c250ea008d0012172000c85d80011f923b4401f801706ba00446ef4017a00242e428890be8023200440291530e9202a49f54009802642fc0d1805901ca16dc7b8803d216e00442378e1b02e606fc3c4804700b23dc401e90b7002600442378e1b00a6028c0048003217638641e1875b011d004608390bf0b6e039400190bb0936068c040801700223fb43c2844c802f00f485b80172002010c02380b521820a9c02e90ac808f0d7494280e500023f2475b8ed0808701647b8803d216e014c04190bf0b6e03940d18003217600047e480130f1220540df81c3227a05cc0ba82b7013e3cdc81990ad050e0a440808f0f09964a642bb4017a17e16dc07281a3002e42b4023805d2182010c5a387890899010e0008fc901e600f485b8009008642fa02ec0591ee200f485b80531c320aac85589532435011e0008fc901e600f485b800900b23dc485f85b701ca000c85d849b0346130440a8819102e2d1c420878b283e2ccc8cd8115037e070c2848315217a42e40b983a91c3a4e5402e84a9200e17e4860892b0e1219ea00bc0011f9203cc01e90b7001242fc2db80e5000642ec24d81a3010214a48608017098220545a38043a83e045428492c92171005e0008fc901e600f485b90bf0b6e03940d182b7038602d43c490b9168e0452004d0bf0b6e000c85d8009002e42da004c161084e01647b890bf0b6e03940d180032176004c1df803d216e110c85e850b114e2004922878b102a0024579403d800642ec85f85b7002f00f4768400982e6018c70d40038012417c0728017216e42fc0d185b7008606fc0e181731da210dc0018d8e8087005c85b8789250a01da004c047008601bc00b90b71da252c43a4881b0e7e481c94280e100be010c0048f7109d20244800895100e206b4010903300fa02cc2498017216e0224009924d01a2129c860822d0cda0a9c85581b9215a11bc90d40918086010400b90b71da252c439f8ac101b101060008fc901e203cc0204043802e42dc021873f00ef52c476840438a12005c85b8047240e2b0469190b9013a42fa004c043011600047e480131da203540048179206601dc2528e7880ef3b442848017216e000485c898502920952021c0011f92010c81981790011010e0238071200242fc0008fc901e6005c85b804300df01dc85c40438852124c08a85110ee620146d04017808e00047e4806f1ee2005c07390b90012036c0bd817920be40cc768835d04aa1cfc0388043200101c6080895080df011c2218053002611f40509249078a38643ad8402808f42fc2238ed101c2011a02cc0011f9205ec0044047a17a42ec04480011f923b4401f8013087616c424a807129ba1cfc3a492071582206c8cd84bd200211bc0378059216e322485c8047225d01be85d84a70d32430202cd0bd0b623b4421d849500023f2401f80710e92206c25e846f0e7e2b048cd90010112004c61780478ad203440008fc9035a06c40aa905e808b1b3c038400981d217cc04880591da200047e4800901e6400407a903301e203a4045886d084e0d740c883c3083a45d44a88b7307163c7c845400981d2002485e8045008e3b4443685f300b309d400982d50121011e21780592171011600490bd00023f2402290bb08e63b4421d8092801303a406d80011f9201147688047217611cc8f680930e9e109c1ae8765168e0f0c08990bf09ca027400484210c4a1572023ced101d2036c0008fc9008a022c00b80e721720d7413d809310da1cfc2378275158219cc023905f217e0454800895127f200cc082903300de069c0ad945706ee03bc8f740478b76011a074c0e9216d039e21e8ac2813b00047e485090a3652ec80040919da241ec856820b0975005e221850900023f2400b80590a3642fc80081a927d6454c3a2809c802f3b4406d835d2172124c0008fc9008a1424627807106d2488439f8741240e1d342048017217e039c81981a702f22234610809110da056c272856908de09d41bb91ef267203be78c821881cf142485c835d01b600047e4804500e2124c39f92070812005c07390010a2e098470c85e70fe1) (q (ReplayFast.packedGroup 6 0x179c986403b8c4a00ec0698aaf1222461c0e740d380761894546403b8c5603fc070803b0cb6034c9df840c81c303fc0709187020103fe31585f9020e0414979859301fd041e31586b725e604168bc840c82032a4450c80b713cd034e8c386fb0dfa051423580d311c503fe0369187028a1ab41d8824b27cd03e607c913f17e103d6268852681c301b41b5805c80db01b40cb805c811b08741a4800080db01b40469187144102360369137230e27aa036d18721a601b404640db8bfa10ac21c84332185035621080370461023686991371566434c3898aae80db033410e834904660002024c01d273e21d48c58301296500769c8853909be4c4c00a852f01b6042c0244015803a18ac00e806d011a0d9c070801480d301a43f98245047e3eea04dca9d0e42291a046c08d01aa3752046c08d00da1be404d85f1277d026e07a808d00aa01b400e86d71b1a1be418b408d80da007404d800d229a023495d839e811b023406c40f58626035600e806d0136003406a8045041a0b4c08c85f301e901b600e81050dea0074312806c811b085400e407394420d34527406d803a1be4315806d25e61032036c08d0226040400e862b0466041c08286f903b201b417382e905ca1c7407f820d0be608441698045022a17742cd82c90abe01cc00e92230441045600e862b081903fe10582d313364aa4189864d129501b600e862b0226023411981050dae045416981170abe01b408e914d061e13ec10580ff1385047600e86d70df217cc10482110bd21b0426a84d7229618e4110411782260454169808d0466041c08b820b0e39045e2f488c11d7a3bba08ac20d06150236082801d06ce02346ea4113832e0072084c21d0dea0002083d35b003a18ac0068a48811b00741b3862505c61b5c37c82090bd208bc0464105803a44dc1b592c48203078c96793f481ff2a1c00281e303b201ca07ec1af1e7e0c6c29540f5884e03d415c8551086903d621a86f12512109c14682890c4a0014006806d200e108a078c295251d03be16e8bba81d300bc00f821281cf4ca423340e587ba0112070c55102122f12029ca3901c228ec39087130e3e289c51e8a330c56014c022800d145e01740728a2d0a6618941c9862b008a28bc51a84070ce2033450794530466037410e80110dea431a072c05d01c228ec51c87210e261c7c5138a3d14661be42c492f50d3627745078625019a02dc51a40e18e3228e206ec34901990116a348a6514c61c4c3908a67147e18940068a5f00ba033402289e1016e0e4c509404594c61c8451f804514c21c7c52e8379134a003402e871314ce01bc52d82d7071e14c4514803f14ad011606e8a13019a298c02289e128d61c8451f800d00ba02dc3128a5e81bb298c389872114ce0e4c51f404594c61a5c0228393274d0116509865b28d6298c066862f0e261c7c5338a5d00de242402286251176297a06dceb10055036610580cc81ab274c2ef89d301aa045c4e0800d06d6026c57240d586322752066c9d306b218ac17b861326ea4f5c4eb40cb819a174c3cf40b786920b6a014c6fd005102d632e82c48147134c05140b38dca0682054c5db0599028e01a8456813f0c1c33c409d821e01da04dc55b226d026626891f50a92319c8bc91610a4d024e08f8a7c812324cc760407782a638c2016c38f005a321c27c838b005a4b3c2934071857a07fc127923c80df01bc37e88ca80df026c70188d500de19fca5188490366034403b807101264cdc9c6915b0dbe1bf42e38099012200746a085af283a389411c8dc706de009c2b18fe11d023f447eb84271cda09e41bf409b80de19fca5188490dbe024c99b807103660e7c8ad8d9f185641b204cc091003a01bc81b8093185604a426980ca81271a8c03740918c4a01ba047c72118fd01de076941c80df507403b88d500de256c1cc87b30ca629ea037c077011e00746f8865f1a820e64371800500e2160437e84a700de1a2478d8e030af615dc0b285630296061435f809b090a0dd43988e6f25ea00ac0c6408f80ee37c41cc839d11aa160437e808f0d12256c31e8df8811f160403b8df1073229ec34884a70af606142c086fd0e0e37c434884a7221235042ad8671000a01c437a93d70bde2a1c73790a280ef01c42c080770af615dc0d586b1073e1c3c8ad81671b223e2203bc07100ee418c45b40778b021bf471e407191aa01c4a0e867f019e01dc1c9838f0b02074422c8df92652417400e86b102720ec41d9803304623884015826680ef160437e92f480e34794a0e406f894e2522030c0610ab215549a1406586020bfc00282dd1445018e002914680c31c6c38c8555154d017e32c915880bb0164a5a865914121be438f91211405016650489fb0e32282c31584b513f1014e2a89431251101261fb85891156155402a8064808f0bd430c84072229011652d8a6108922952021c121156d010653a9465136d00fe0a982f0807b00342c4855523421c1a013cdc72795005e002860514162e3451140138dda15f40154009887e4e52001c58b005500060048017000210fc85b4001802642f4004842700023f24768803f000642ec27380dc8027002422080168013000c85d8009216e0ef476880e1086e11c49804009802e004c2848027002e0f0c0098509083a484c9ca800920be386401e80b700c23e2a01ed0bf1da2) (ReplayFast.packedGroup 6 0x2b44e8401f803e13443748c8707ee152c48c802d165a149a016c3f7123252346438da5003e020c0568fef0bb2196c051805b0ba20e2c1ba401f810602b47f785d909a21f9c32d80a300b61ba400280df003e369464383f712c23914a7789190f7e097409e81250bd208bc027802b0ba200b4054401f810602b47f785d70bb213443f380a30dd200143df813d016a163c00f83df074d007e32d801f18ee2db42f68086816b4bd4056c0ad0e063914051862c815b02b42a487031c8a002c37e80a30106016c374800509a214242fc8867016a11ac1e590d725ca14b205ac00510ce1bfc18a88e3065e0cb405e87ad0ffe203c15280b524e636641a3879904e604ec0f38808816b0014433832d0ffe238c05e880f054a0cbc3d68081062a1e8472a80f306ea0ec40f8926f24f6126c48240ad800a1344433832f13b1028e268854d01460fc41fb80ad160218941f2832f10d502b632d80a30a9a020c7f785ed18ee0b82051c54d0106487c7258703160202b47f740838d7a0b8c17780831d06028c9b7854d024a392a051d3690106196c65880a30ade3f92051c0830d7a3a0c65882ef05c6016c26881251c9614147f383930815022e17d8a0881070bbc35c808b01060afa045c2ed05d6016c32d85f3281d019e27b92f480b7028c04582ef0cae019c02d86fb1be60492051c05b0116195c35e893e80b7022c02d86bd1d0502163258e090c9d016e1af808b05de0bb435e80850172534402d80a307d22d42051c08b0d7a0bb41778085017247d41758039016a028c06981930a9a3f94316833701c5034e04582ef0df60afa05cc65709a21644a4481991f0e0a2c32740b385f60172042c08b05de0bb417586bd0df61ba42688085007202e409f89e518d602cc2a583c31cb2522473a40b981160bbc17586570df637cc0b440ada5ca44fa054c02b03b20dd40dd800120d6415c759906f1eb208ec23a8b5481171bec2ea8fee80cf022c37d84d119f20b8c03380150cae046c054408b802a47d4056944b192502261b38078810f02240418e6f150e2512036c3930c56323a02bc47923cd00ee26c839318f62f144b3838f04c206d420984150e4a48cc0a084670c820fe2007c62b008a00ec007835a807750c4036400f80da0dac02e86490c56003c02b808700760334010850900da0dac8c387fd011602e431280d31f8a530430c82f5080e087484f80d52105034e0ff899f1fb6091474440b98c4a021c00780210a1201b401d87fd00ae022c066836b230e08cc022873b084609a405c81ff0476267c744408b80421424036836b2352189421080d6801f18ac043808b1986015c01d80210a12461c31285f31896034c148800f01af26cc022400f8c3e003a069c0210a1201b43fe80cd06d6011406d867101a6035c11f843481b71ff40228e071d12011c78540d38a1240a4789408b998600ec0108509230e189431587fd011608cc06680210a1240a412f408b819a0084284806d230e514c3388233075e05ba02bc03b00ad021e01d806d06d6015c09440719c62014a02bc0210a12015c31587fc807701b41b5803b00e208f42d280551d6101c62c783fd0a0d015e47792f280774bcc35b9404806702745194021819a1894315803b00da0dac8c380e100ae043404580210be6392c30c82f52982087406b40218042043436d9187006601c47208e4b1e6e030c0a0810301a501c6019808b00da0dac8c3861905ea530409886db00da0d1410e86d30ffe473c18e84dd02061f5c360884d0b9218042f3840501b500ce36d806d06d60d148c380f50c320174a5f821d05ba1b4c019884f0e7a0c7a019c06d06d61b6c07a8619230e022c02e94bf043a0bd4019865b227e2e542fb936b256622c405c403380da0084086836b230e00cc30c899f00ba52fc05b8b948067392c81288c8804301b41d785eb0db601b41b5918700e2094401080f5133e01740ff80330f9643b4a5f40338ece4ccc5ca402180da473c8c3806d06d61b6c03880ef04c2021c0198021006a040c8a285d510b503be07791cf0066137413886fb040901c636d806d06d60d148c380f904c203fc0778053239e043436d80d3133e0bd4038805c81a713740698e4a81df1afc08194d301de148a07fd0e3071103e636d806d06d60d1407a899f05ea0174038805328021b6c37f838d071244fc36084d915a101c67b682df172a10ec038408ba30e08ca02bd1870466038402b852b0db601b45fb852280af038436d803b00da0dac8c3805722fa04a420f84d10551015e07086db00da015c28f83af011503be9e4814081171e8403491cf0206362a02bc03b01c2015c7af80ef00da0dac1a2918700ba02bc04583b500d207f418087cd0f02060407f408b807603bc07086db0116136c293408ba30e01b41a2836b0db6015c057808b008a107c29b80cf0a4e3ca45688389075e01a421a92db047e3972045cf5f01f2022c07fc133090a217207cc05d00a64a9c3e687811e5205fc0a98a99043a286a02bc6db00da0dac6e983c30192015c2f983af00d1015e11e80570b4503be07086db007601b41b580ef0ffe03fc07c902081ff39f47e6843b008903be06b804481c301b41b58345230e2a3402e8a190da608740778a8d230e01b450c821d007626ac1b5805d021a043c53c80e108424e5489240e1a30e0a4c11980b881a7)))) (q (q (ReplayFast.packedGroup 6 0x19a03cd33500e900fe01581fd0dda4d144f694c907f600fa033c18900f236ba024c0930091019600e87191412173c033809900ca0d2c03e8c0480cf282400e80671e562b82049c63701250126051802b03fa024c37086b1002a02942c485f30a0a04340318048814b028c37086ed002a005c01581fd002a0074276806681471be44658092813328241a58adc81270e3c04986df00264814386943681271b8c00a845f002a00ec37086df0dc6007436186ef10e61bb438d8719268a27b4a64803f1afa3eb4699402d805a118401c408b802a4e7c43a871923160102044c0150df214945be404180822822040d4c90e361c649a2925f0696024c5314075802a0dec040405f802a117a01dc05f007617c4a75403b80be022403786ed007615842b384d9071e0e4c37080150df217a412180748077005404481290dda00ec04585c11fc601341b8408b811201bc045403b80de1bb499a803b042d022e00a871b268a39a453e405f8056161402f40898df202242cd802a811344442c192f7002a1be42f885f31be651fc72c408788be010e00a8043273d021603980cc809f4d5c13980230142013a041c07322fd015602a80150df247ca040c05d1e5617d203cd1a91c42138a026c1c5271900de32c92fa8053011400dc0890052006c0028a868037006c014c0790be61eea00dc08305c60034002801b10ce02046f6401b80520f341e583b9004a00d4018803705c60054198832d065e37b409786ff04de220c3d687ff23d24c949e9919504e61e6440788091ad203dc0f383090f42485402687b724de241400d817502b9020e044800510ce003400a80830842107c06480cf019645341d14083800a219c44482e3229e181c30a8c4d20e206d428f814281031b74308862c80fb043c75382fe80e7020402e807306a2009c0cb807d011501ce03982c100c71c640314073811600540028083010a309c039800f0ab60a5a042c0990115020e002808b002a021c002808101060b5c007855b0e261c7c04240878e421c4c5fc408186ae0202041c0a3010e1c2404194b48147109c04cc00d010e00143898072810f0014043808b8b82020402e4087802a2892042c05d002a306a040c081000a020c04282d70df20d245108087096a232c50a4087800a07a2042c345010644dc1a480050ab607a2041c349000a28941a48005018102061a482c080ff1bd4543407b9542005402e800f154218941c98a991396286c11980dd021101de2ab800e80d71bd4007405380a62a72021c71b10ea462c0214065800a0d2c608405380a61c6401340538e42296c523800f0ab61c7c54b404b872a0b3ca6880ab00d61abc387404380ba2f5405940418b9e022a01fc71b0451009e9a1803f0456012c03f808100ca010c02989f1008201dc6e38129014a009c06280a701d611a40118fd91f8609b413b8fd280ef2aec03f8a7500ee22ac25a804480ef1624115806500fe00fc040807b00a601044f8804300960174a508f6b03fe2752029c03f00fe0194021804b00ee014a03dc46b006e00d401284d5119901de2c4865b25ea4fb4471405380ca2a7c04089b7045601746e3801700ee01ec0294081a6fe18dc528407fa7ae4e0a032c06f2705012e55d806500fe1f143f08081157608ac041865b0e262afc02593d91b8d020e115805d05be00fc55b93fb13e101fe0fe822b00ba01fc0298017253901fe03285f10dfe08ac85a93bf0b12371a032c1fd0456017403f87c900c901fe115807f0cb6005c03d808300a5002e00588ca810708ac02e87b3153e2aec03b8713136e4f6455f407f957601fc040c05326fe2944389937a80ff27c43da803f156e2aec0fe827f057a275201fd2e9155200fc03f86530df608ac465870700823ffc2c48026807f01fc4db807b00a6194c115805d002e14c43d98a85007e2a7a03fcabb06f2531203dd37f14a20e3c9c1406180c202ea033c71914121b14940403d8902525c0cd80fb055900a603d807f12da00f400a892500521c6c140897900964f644ae806711e101fe014803d00de01ec38d897880f71c64014c02900f622a203ec0150e2d01ee39088d280cf01f4040807b0f0500f646f871311a500a6033803d0106020403f93c3010a1bfc12d880911c63f04014403d80ce00f4007855b001a021c02e800f0a5e0a043d9889112e622f2043c067007a003c2ab88b28107020c042c281277d020e03f825b252e202201ec28100ce01f404087b312de020c41a80870ae2257c2668589007a25a41d680988107264c041898f010201fc3f48859014638b449c838f1331020e04282810df6020c479806700fa020403d87070f6616244b7878312bd028e03e807f06f9021e033807d010220d471387b312dd0216494801513321c4c4c940838c6e019e03388c311b2020c00a80848107003c297807d117a020c459854d0ab222e402284cd0b2e4b1c41888290a2618940be408380ba020403e8e27106e1fac35392df1145019e0338082810b1c5446f408391861c7c4cb871512f1019e4618067002a3332033c28129d6224437e949300ce043c459406780fa01ec0bf877f0fc21a9c1c788a280b701749538052809f4b9c150402d806e195c2f182650109007e056801f005a196c63b805b027a0afc027405b810602b47f7913f00ce007c016865b009f028c984402d8106) (q (ReplayFast.packedGroup 6 0x6c2ac801f010a008456184230842033c01a947500250036011800f0ab2007c312800d003645f421086f5010a008200dc023001e15642c880850dea00ac3128031003e008456184230842006c58d8041076e1d6c39d40418046007c2ac80211586060c00940318046164400785ef0e0e1bd4015c08510cd006e015801a805f01cc4e9402d807e4612014c0c5017e010c04b40138026012c0fd402180423bdc02690f2804301140258ef8803f008c36d854d0c4a00a400f8e4b110e374c20083f10be603248ed401f8052189431586db0a9a008400f84d10246046c44380c716da1b04173809f0062326a014c54d0042396c00fc0230c5615340108029003e32c49b7829d005a133c8318ca2803f008c2a6862b0c4a4eb400f802105a6134420083f10bce17cc1cd94cb005e326c020924e8087071c0e64039807200640114039808600340278039000a122a027c10d00460744707858d010a01ac43383b70e0e03ac078404380ee008a00dc0430035011e023803f003501162148044809b10c4022404b886e0112024c4070089000e2bf8002808f117400140438b06000a01ec073050900862848020806701cc0fa40158dae005437c852501cd009e25980448047008c013402b89a6000a012c7710005007672c8002803715dc0014011801e0114382870103a200f400840198ab6003a00bc553001d004602586f51b821bc42a88557084e00140088017001a006c1d04017884e02c40948625010a3ae400c8aa2802743e487a856b208500462a884270022189421040118aa2170c2c587031b82155c1e683cf1bda43fc79686f50c4a3dd401284271586108c06a80c50142033404289bb0055001601980430aa20014a2986d70aae156c03780150df218949ca801700260e3c31b945f0252232c6cb8010802701bc01985570dae00142a88625002e010c00a801d06da0b4c0094043806602142ad8042800b00cc2a886d720c60e4c2ab801d00de1be400286f50be60b4c06c860f0d910016019855b000a010e022855120c602c403f401d803a00ce3158042805b07842228044803b15442ad801d0c4a19c200ec01d0ab6011404285f300fd0076019801d01da0a0c02485510aae156c019801d01d603b406280c3002a011c10d8ac3083a00d47cb802d0b1a0252016c08500de05ac37a802c808f01242ad8045002a007404285510aae030c37c807f267245ac156862504b208bc0a18011810a011437a8feb01220044a6f804703f10126019888b003b00cc00e800f05b1007601986d70ab6155c02280490e0a162c831804d219612a40428b73240201fc1c7801d2672080a026c70518ee479c95d80d08097021403f40499b6e170a019c0490e0a162c2c68589053600cc025800f009a492c00a8059019a01a40478b94809b0054094404b8c52010a019c0490b1216348318625002a02142ad80450252154403786d70df21b2437a80330416537a024c6f9227216fc2ad85572212012499c8625045e1bd406c4049808a021403f86710dea185406c4043829e418a020c6e906561b02011c023272100fe2c28002807b4efc0e8803c8007026c0208027000600fa020ca9d0e2601ea01fc711154100ee53e8e6900b900e62768dc6806f08ec00040338dea02c47f5402d9e9200ae73789a68047000c9c640178df20a64118400b871e002c1d8862b001e0e4c11992030df2005c38385f101b1005e2de840c802717cc06c400b835e418c1c9868b2406002c31481d30819002e0688f9d24c1000e37680170006002ca51862c8007013400992f704020e3c02f8002803b005437c93ce802f0e4c1c78017003a004c97b820100c6000a00bc017001608042a785c48017004c37c820104b2002c32d81d307260e3c901804e802f004c97b82010006083c2c486f904b2002c32d803b002a53441c78393004616f40e581d3002e05b402b812928a6500c01691e680470e4c376801506e2004c97b820100060edc167951d0095005ea6882011b7e14d2009c39300560e3c9eb803b0026255c00a8049002e02248b88023084e014c2e080150dda1c6c92f8ff500664d12011c02b071e004c01d8049002e02248b8801500564f5c4ab8080802f00ac9eb8957002a1cec96886a080270e4c1c780172946004a00bd4a313b600542e080490056534400b86f90076008c0c48633002a528c0fe9345002a1c644e980410b9e1f3c3e3887d273e4dc404192b48047005c2ea94a30056012437c802312ae0054376862d28f6018200bc02b29a200fc00b858f222e014401b40178baa012401d80670baa00ac4ab80150df2012432c821f007e528c11881fd059600ec49a94d10c66137401c805100861bb41b88017000209343099045015d010e37680150a5e005c021403f8baa012400a86f91c461b02015c03f00aa38ec00e838f072600ac031c1fd00c6022a02ac03f00760e3c1c9802b03fa012437c8065018a033c192822700aa017c07e85bd16c9019601f838f0726226c8f2803f071e0e4c015805f83fa00542e2852f0b82022a02ac01506f6019201fc03b00aa0e3c0159205002a46a49de81fd00da017c03c842700a6189c01f84c90e3629f202ac38f005600540fe804900da021c00a8e2101d21be4297801d09a207bc02a92090a0501b6015838f03fa001403a806d02e1019e00a8e210df2) (ReplayFast.packedGroup 4 0x340028a7d003e043c007852f002a01cc1c78a3328321f3441284eb098a04d41eb809d00060394312879b0726011c8d28bff011a337a00ac02300060014006838f1466007c0038a7d001e14bc564810f010a027409a94190f9a209427584c716c6005c01280e5169d000e00a8029010a000a014c023000a001c5644015804600140038073000618941c9823315b60002001c02300520014006838f1466007c53e800f0a5e043c04e9419005a1f3441284eb0726131471880150296000a014c023000a003400f800714fa18940148ad5176a2ecc58e8bb1021e00cc1c98b908053008c002838f003e18948ea80291aaa35345bb80b707263052014c023000a00341c78a33003e001c53e801b04ae00a457a89d3021e01cc0ff8fd10fda4222014c02304ae0b7c002803d16ea19842e584ee800f008c00380290df24bcc0054029800e074493e800703a21ef2003c6370022001c20640118c56008a003c023076e007c003801100324b7c018814b05aa0214015802880630edc003917305a9004600892df000e0edc00f873b05aa48740428e1f0052052c015c10d00e10046011801b00560044890401f8036017200ece81009a3f7a00dc1970045004e38f803a801b008c00786f50046003c042800d10ce0a3a006c023001a0074312800f0dea))) (q (ReplayFast.packedGroup 3 0xc67f4013804618ac001801302c62a52009c0230026006c0068003000e003c2a887870046001c00d800d0252021400780111d0236ec36d804b003a3f7428a85f31f7e044401b401393a6008c001800f002615449ff401380060562008c6250045002e003801b001a00e400940038022005c00180270016009400a800d1505005600b801f071e00541c985ce802b008c00f8015021e003c297907f05fa0f5c3e68825230200fc312865928160082005c017005e008c00f8015002e003466e810f0016000c003801b025238ba012c073002e274a00ac015002f1c7c0014015800e26d2001c023000a001c4d780110046) (q (ReplayFast.packedGroup 2 0x40058b94800303340118013002a131c00d80850022000c003801f001e14bc00484eb104e1f3c02d838b0466000405794510491002601180130a12006c0428007001a04a400880191d02002400e40158046004c284801b010a001c0068129002229fc00a801900923a047ef80098012012c7ee4015801a) (ReplayFast.packedGroup 1 0xc0028001154e1c8c0034005800a008a000c001192d001e0008a4e80071c5c000c023001e1bd4003801b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40324 : (runProg 6 (evenMask 217) (s40324,get4 s40324 0) p40324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h40 h64 h68 h76 h84 h87 h94 h95 h104 h111 h114 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s40324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7217,(R u1 Z3 1)⟩,⟨Z885,(R (R Z4791 u12 12) u76 76),Z885,Z885⟩,⟨(R u114 Z1758 114),(R Z5461 u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2637 u52 52),Z6348,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7495,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4864 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5613,Z1969,Z1969⟩,⟨Z2850,(R Z6738 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R Z4162 u84 84),Z7753,(R u65 Z424 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5051 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2185 u122 122),Z5779,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3197 126),(R Z6847 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4695,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u95 Z1484 95),(R Z5185 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2377 126),(R Z5984 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,Z6982,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3710,Z7297,(R u65 Z21 65)⟩,⟨Z938,(R (R (R Z4810 u12 12) u76 76) u120 120),Z938,Z938⟩,⟨Z1815,(R Z5503 u120 120),Z1815,Z1815⟩,⟨Z2659,(R Z6440 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z295,(R (R Z3992 u12 12) u76 76),Z7551,Z295⟩,⟨(R Z1128 u94 94),(R (R Z4882 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5650 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R (R Z6761 u68 68) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z485,Z4284,Z485,Z485⟩,⟨(R Z1364 u31 31),(R Z5069 u84 84),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2235,Z5800,Z2235,Z2235⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6888,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4736 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 (R Z1601 u87 87) 95),(R Z5265 u120 120),(R u95 (R Z1601 u87 87) 95),(R u95 (R Z1601 u87 87) 95)⟩,⟨Z2413,Z6060,Z2413,Z2413⟩,⟨Z3505,Z7058,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7350 u111 111),(R u1 Z38 1)⟩,⟨Z978,(R (R Z4827 u12 12) u76 76),Z978,Z978⟩,⟨(R u116 Z1852 116),(R Z5548 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2757,Z6548,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4022 u12 12) u76 76),Z7596,(R u71 Z319 71)⟩,⟨Z1198,(R Z4905 u84 84),Z1198,Z1198⟩,⟨(R u40 Z2054 40),(R Z5684 u120 120),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6796 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4460 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1386 95),(R Z5123 u84 84),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2256,(R Z5832 u120 120),Z2256,Z2256⟩,⟨Z3352,(R Z6914 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z782,(R (R (R Z4755 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨Z1680,Z5306,Z1680,Z1680⟩,⟨(R (R Z2503 u111 111) u128 128),Z6168,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3548,Z7088,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,Z7416,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z4845 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1909,Z5580,Z1909,Z1909⟩,⟨Z2826,(R Z6717 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4060,Z7690,(R u40 (R u7 Z341 7) 40)⟩,⟨(R u57 Z1248 57),(R Z4976 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5735 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),(R Z6819 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z625,Z4590,Z625,Z625⟩,⟨(R Z1419 u12 12),(R Z5157 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R Z2291 u76 76),(R Z5863 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3390,Z6942,Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4772 u12 12) u76 76),Z811,Z811⟩,⟨Z1734,(R Z5387 u120 120),Z1734,Z1734⟩,⟨(R u121 Z2550 121),Z6248,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7250,(R u1 Z7 1)⟩,⟨(R u114 Z899 114),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨(R u116 Z2643 116),Z6364,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3931,Z7502,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R (R Z4868 u12 12) u76 76),Z1106,Z1106⟩,⟨(R Z1974 u104 104),Z5628,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2865,(R Z6744 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),Z7799,(R u65 Z431 65)⟩,⟨Z1328,(R Z5055 u120 120),Z1328,Z1328⟩,⟨Z2189,Z5784,Z2189,Z2189⟩,⟨Z3211,(R (R Z6860 u68 68) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨(R Z1498 u94 94),(R Z5189 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6004 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,Z6993,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7303,(R u65 Z26 65)⟩,⟨Z943,(R (R Z4814 u12 12) u76 76),Z943,Z943⟩,⟨(R u40 Z1819 40),Z5511,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2700 116),Z6464,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3999 u12 12) u76 76),Z7567,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5661,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z6772 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4307,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1369,(R (R Z5085 u84 84) u120 120),Z1369,Z1369⟩,⟨Z2239,Z5812,Z2239,Z2239⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4741 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5282 u120 120),Z1606,Z1606⟩,⟨Z2425,(R Z6092 u111 111),Z2425,Z2425⟩,⟨Z3519,Z7064,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z7370,(R u1 Z42 1)⟩,⟨Z987,(R (R Z4831 u12 12) u76 76),Z987,Z987⟩,⟨Z1879,(R Z5556 u120 120),Z1879,Z1879⟩,⟨Z2766,Z6604,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4032 u12 12) u76 76),(R Z7615 u111 111),(R u71 Z326 71)⟩,⟨Z1205,(R Z4914 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z5691,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),(R (R Z6803 u68 68) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,Z4495,Z545,Z545⟩,⟨Z1396,(R Z5129 u84 84),Z1396,Z1396⟩,⟨Z2269,(R Z5836 u120 120),Z2269,Z2269⟩,⟨Z3359,Z6922,Z3359,Z3359⟩⟩,⟨⟨Z788,(R (R (R Z4759 u12 12) u76 76) u84 84),Z788,Z788⟩,⟨(R u65 Z1695 65),(R Z5311 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3566,Z7097,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,Z7440,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R (R Z4849 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1921,(R Z5584 u120 120),Z1921,Z1921⟩,⟨Z2830,(R Z6721 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),Z4093,Z7705,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z4989,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5748,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z6829 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z646,Z4615,Z646,Z646⟩,⟨Z1427,(R Z5164 u84 84),Z1427,Z1427⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨Z3422,Z6952,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4776 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R Z5415 u120 120),Z1740,Z1740⟩,⟨(R u116 (R u114 Z2590 114) 116),Z6268,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3595,Z7146,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7265,(R u1 Z13 1)⟩,⟨(R u114 Z910 114),(R (R Z4800 u12 12) u76 76),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1792,(R Z5485 u120 120),Z1792,Z1792⟩,⟨(R u116 Z2647 116),(R Z6392 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z269,(R (R Z3975 u12 12) u76 76),Z7514,Z269⟩,⟨Z1114,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1114,Z1114⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5636,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6749 u68 68),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),Z4201,(R Z7831 u111 111),(R Z461 u12 12)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5059 u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2207,Z5788,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6870 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z696,Z4716,Z696,Z696⟩,⟨(R u95 Z1585 95),Z5215,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u126 Z2393 126),(R Z6028 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7000,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7320,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z4818 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1825 40),Z5519,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4008 u12 12) u76 76),Z7582,(R u7 Z309 7)⟩,⟨Z1183,(R (R Z4896 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u40 Z2038 40),Z5673,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z2956 121),(R Z6782 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4364,Z493,Z493⟩,⟨(R u95 Z1374 95),(R Z5100 u84 84),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2243,Z5819,Z2243,Z2243⟩,⟨Z3323,(R Z6898 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4746 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1638 95),Z5293,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u40 Z2459 40),Z6112,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3525,Z7072,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,(R Z7396 u111 111),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z4836 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1894,(R Z5563 u120 120),Z1894,Z1894⟩,⟨Z2771,Z6652,Z2771,Z2771⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4038 u12 12) u76 76) u120 120),Z7633,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4924,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u121 Z2112 121),Z5701,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z6808 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z606,Z4539,Z606,Z606⟩,⟨Z1403,(R Z5144 u84 84),Z1403,Z1403⟩,⟨Z2274,Z5845,Z2274,Z2274⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩,⟨⟨Z800,(R (R (R Z4764 u12 12) u76 76) u84 84),Z800,Z800⟩,⟨(R u65 Z1703 65),Z5340,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z6204,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z7108,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3854,Z7461,(R Z163 u12 12)⟩,⟨Z1074,(R (R Z4855 u12 12) u76 76),Z1074,Z1074⟩,⟨(R u40 Z1925 40),Z5588,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2836,(R Z6727 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z387,(R Z4111 u120 120),(R Z7731 u111 111),Z387⟩,⟨(R u121 Z1279 121),Z5035,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z5754,Z2164,Z2164⟩,⟨(R u116 Z3105 116),(R Z6835 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5170 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5872 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,Z6961,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4782 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1746 114),Z5424,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u116 (R u114 Z2599 114) 116),Z6296,(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,⟨Z3627,Z7177,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R Z7275 u111 111),(R u1 Z17 1)⟩,⟨Z922,(R (R Z4804 u12 12) u76 76),Z922,Z922⟩,⟨Z1805,Z5492,Z1805,Z1805⟩,⟨Z2655,Z6412,Z2655,Z2655⟩⟩,⟨⟨Z289,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7524,Z289⟩,⟨(R Z1123 u94 94),(R (R Z4878 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u40 Z2886 40) 64),(R Z6754 u68 68),(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨Z473,Z4221,Z473,Z473⟩,⟨Z1355,(R Z5063 u84 84),Z1355,Z1355⟩,⟨Z2223,(R Z5793 u120 120),Z2223,Z2223⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6884,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4731,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u95 Z1592 95),(R Z5244 u120 120),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2404,Z6044,Z2404,Z2404⟩,⟨Z3498,(R Z7031 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R Z7329 u111 111),(R u65 Z34 65)⟩,⟨Z972,(R (R (R Z4823 u12 12) u76 76) u120 120),Z972,Z972⟩,⟨Z1833,(R Z5539 u120 120),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4015 u12 12) u76 76),Z7590,(R u7 Z315 7)⟩,⟨Z1193,(R (R Z4900 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u40 Z2047 40),Z5678,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2960 121),(R Z6789 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4415,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1379 95),(R (R Z5112 u84 84) u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨Z3328,Z6905,Z3328,Z3328⟩⟩,⟨⟨Z761,(R (R Z4750 u12 12) u76 76),Z761,Z761⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R u40 Z2472 40),Z6128,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3534,Z7078,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3808,Z7404,(R u65 Z71 65)⟩,⟨Z1038,(R (R Z4840 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1899,Z5571,Z1899,Z1899⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6708 u111 111),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4043 u12 12) u76 76),Z7648,(R u7 Z337 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4949 u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2121 121),(R Z5705 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z6814 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z618,Z4551,Z618,Z618⟩,⟨Z1412,(R Z5149 u84 84),Z1412,Z1412⟩,⟨Z2282,Z5849,Z2282,Z2282⟩,⟨Z3384,Z6936,Z3384,Z3384⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4768 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1713,Z5366,Z1713,Z1713⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6232,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3579,Z7122,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z7490,Z194⟩,⟨Z1079,(R (R Z4859 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1955,Z5601,Z1955,Z1955⟩,⟨Z2840,(R Z6733 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),(R Z4123 u84 84),(R Z7745 u111 111),(R u65 Z415 65)⟩,⟨Z1302,Z5047,Z1302,Z1302⟩,⟨Z2175,Z5766,Z2175,Z2175⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6841 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z657,(R Z4663 u120 120),Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5175 u84 84) u120 120),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2344 u111 111),(R Z5968 u68 68),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3445,Z6974,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4787 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,Z5442,Z1753,Z1753⟩,⟨Z2613,Z6312,Z2613,Z2613⟩,⟨Z3641,Z7202,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7220,(R u1 Z4 1)⟩,⟨(R Z887 u50 50),(R (R Z4792 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1760,Z5462,Z1760,Z1760⟩,⟨(R Z2638 u52 52),Z6352,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7497,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4865 u12 12) u76 76) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),(R Z5614 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2851,(R Z6740 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z427 65),(R Z4164 u84 84),(R Z7763 u111 111),(R u65 Z427 65)⟩,⟨Z1316,Z5052,Z1316,Z1316⟩,⟨(R Z2186 u122 122),(R Z5780 u120 120),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3198 126),(R Z6856 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z679,(R Z4699 u120 120),Z679,Z679⟩,⟨(R u95 Z1485 95),(R Z5186 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2380 126),(R Z5988 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,Z6985,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3712,Z7299,(R u65 Z22 65)⟩,⟨Z940,(R (R Z4811 u12 12) u76 76),Z940,Z940⟩,⟨Z1816,Z5504,Z1816,Z1816⟩,⟨Z2665,Z6448,Z2665,Z2665⟩⟩,⟨⟨Z296,(R (R Z3995 u12 12) u76 76),(R Z7561 u111 111),Z296⟩,⟨(R u7 Z1132 7),(R (R Z4884 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z5651 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z6764 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,Z4300,Z486,Z486⟩,⟨Z1365,(R (R Z5070 u84 84) u120 120),Z1365,Z1365⟩,⟨(R Z2236 u111 111),Z5801,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6889,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4738 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 (R Z1603 u87 87) 95),Z5266,(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,⟨Z2417,Z6064,Z2417,Z2417⟩,⟨Z3506,Z7060,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,Z7354,(R u1 Z39 1)⟩,⟨Z981,(R (R Z4828 u12 12) u76 76),Z981,Z981⟩,⟨(R u116 Z1858 116),Z5551,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2758,Z6556,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4023 u12 12) u76 76),Z7605,(R u71 Z320 71)⟩,⟨Z1200,(R Z4907 u84 84),Z1200,Z1200⟩,⟨(R u40 Z2055 40),Z5686,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3018,(R Z6798 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z541 u76 76),Z4464,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,(R (R Z5124 u84 84) u120 120),Z1391,Z1391⟩,⟨Z2259,Z5833,Z2259,Z2259⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5307 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6172,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3550,Z7089,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,Z7427,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R (R Z4846 u12 12) u76 76) u120 120),Z1054,Z1054⟩,⟨Z1914,(R Z5581 u120 120),Z1914,Z1914⟩,⟨Z2827,(R Z6718 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),Z4068,Z7691,(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z4979,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z5736,Z2131,Z2131⟩,⟨(R u121 Z3057 121),(R Z6821 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z629,Z4594,Z629,Z629⟩,⟨(R Z1420 u12 12),(R Z5158 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R Z2292 u76 76),Z5864,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3413,Z6946,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4773 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u50 50),Z5390,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 Z2551 121),Z6252,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7133,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,Z7253,(R u1 Z10 1)⟩,⟨Z907,(R (R Z4797 u12 12) u76 76),Z907,Z907⟩,⟨Z1788,(R Z5478 u120 120),Z1788,Z1788⟩,⟨(R u116 Z2644 116),Z6372,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z247,Z3939,Z7504,Z247⟩,⟨Z1108,(R (R Z4869 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1975,(R Z5629 u120 120),Z1975,Z1975⟩,⟨Z2868,(R (R Z6745 u68 68) u111 111),Z2868,Z2868⟩⟩,⟨⟨Z436,(R (R Z4178 u84 84) u120 120),(R Z7800 u111 111),Z436⟩,⟨(R (R Z1336 u94 94) u122 122),Z5056,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2194,Z5785,Z2194,Z2194⟩,⟨(R u64 Z3219 64),(R Z6865 u68 68),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z689,Z4707,Z689,Z689⟩,⟨(R u95 Z1580 95),(R (R Z5190 u84 84) u120 120),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2388 126),(R Z6008 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,Z6995,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R Z7304 u111 111),(R u65 Z27 65)⟩,⟨Z958,(R (R Z4815 u12 12) u76 76),Z958,Z958⟩,⟨Z1820,Z5512,Z1820,Z1820⟩,⟨(R u116 (R u114 Z2706 114) 116),Z6468,(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4000 u12 12) u76 76),Z7568,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z4888 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5665,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6776 u68 68) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),Z4308,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1370,(R Z5092 u84 84),Z1370,Z1370⟩,⟨(R Z2240 u111 111),(R Z5814 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3320,Z6894,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4742 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1623,Z5285,Z1623,Z1623⟩,⟨Z2426,Z6100,Z2426,Z2426⟩,⟨Z3521,Z7067,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R Z7374 u111 111),(R u1 Z43 1)⟩,⟨(R Z992 u52 52),(R (R Z4833 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1883,Z5558,Z1883,Z1883⟩,⟨Z2767,Z6628,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4034 u12 12) u76 76),Z7617,(R u71 Z327 71)⟩,⟨Z1206,(R Z4917 u84 84),Z1206,Z1206⟩,⟨(R u57 Z2091 57),Z5692,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),(R Z6805 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,Z4500,Z599,Z599⟩,⟨Z1398,(R Z5131 u84 84),Z1398,Z1398⟩,⟨Z2270,Z5837,Z2270,Z2270⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩,⟨⟨Z794,(R (R (R Z4760 u12 12) u76 76) u84 84),Z794,Z794⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6188,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7100,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,Z7445,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u87 87),(R (R Z4850 u12 12) u76 76),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1922,(R Z5585 u120 120),Z1922,Z1922⟩,⟨Z2831,(R Z6723 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),Z4096,Z7708,(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R Z4999 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5750 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3069,(R Z6831 u68 68),Z3069,Z3069⟩⟩,⟨⟨Z647,Z4631,Z647,Z647⟩,⟨Z1433,(R Z5165 u84 84),Z1433,Z1433⟩,⟨Z2310,(R Z5869 u120 120),Z2310,Z2310⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4779 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1741 114),(R Z5416 u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2593 114),Z6272,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3596,Z7154,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7269 u111 111),(R u1 Z14 1)⟩,⟨(R Z911 u84 84),(R (R Z4801 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1793,Z5486,Z1793,Z1793⟩,⟨(R u116 Z2648 116),Z6400,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z270,(R (R Z3976 u12 12) u76 76),Z7515,Z270⟩,⟨Z1115,(R (R Z4874 u12 12) u76 76),Z1115,Z1115⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5637,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z2875 u87 87) u120 120),(R Z6750 u68 68),(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩⟩,⟨⟨(R Z462 u12 12),Z4207,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5060 u84 84),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2210,Z5789,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6878 u68 68) u111 111),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4723 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1586 95),(R Z5219 u120 120),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u126 Z2394 126),Z6032,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3493,Z7009,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7322,(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4819 u12 12) u76 76),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6496,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4011 u12 12) u76 76),Z7584,(R u7 Z311 7)⟩,⟨Z1187,(R (R Z4897 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u40 Z2041 40),Z5675,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2957 121),(R Z6783 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,Z4376,Z512,Z512⟩,⟨Z1375,(R Z5108 u84 84),Z1375,Z1375⟩,⟨Z2244,(R Z5820 u120 120),Z2244,Z2244⟩,⟨Z3324,Z6900,Z3324,Z3324⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4747 u12 12) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1640 95),Z5294,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2461,Z6116,Z2461,Z2461⟩,⟨Z3527,Z7074,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,Z7398,(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4837 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1895,Z5565,Z1895,Z1895⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z6664 u111 111),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z334,(R (R (R Z4039 u12 12) u76 76) u120 120),Z7635,Z334⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z4929,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5702 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z6810 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R Z4542 u120 120),Z609,Z609⟩,⟨Z1405,(R (R Z5145 u84 84) u120 120),Z1405,Z1405⟩,⟨Z2276,Z5846,Z2276,Z2276⟩,⟨Z3378,Z6932,Z3378,Z3378⟩⟩,⟨⟨Z804,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5354,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6208,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3574,Z7112,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z7470,Z164⟩,⟨(R Z1075 u87 87),(R (R (R Z4856 u12 12) u76 76) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u40 Z1928 40),Z5589,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2837,(R Z6730 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),Z4115,Z7741,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5037,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R Z5758 u120 120),Z2166,Z2166⟩,⟨(R u116 Z3106 116),(R (R Z6836 u68 68) u111 111),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5171 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,(R Z5956 u68 68),Z2330,Z2330⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4783 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,(R Z5428 u120 120),Z1749,Z1749⟩,⟨(R u116 (R u114 Z2602 114) 116),Z6300,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3632,Z7178,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z7291 u111 111),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4805 u12 12) u76 76),Z924,Z924⟩,⟨Z1808,Z5493,Z1808,Z1808⟩,⟨Z2656,Z6420,Z2656,Z2656⟩⟩,⟨⟨Z290,(R (R Z3984 u12 12) u76 76),Z7527,Z290⟩,⟨(R Z1124 u94 94),(R (R Z4879 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5647 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),(R Z6756 u68 68),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z476,Z4247,Z476,Z476⟩,⟨Z1361,(R Z5065 u84 84),Z1361,Z1361⟩,⟨Z2224,Z5794,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6885,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4732,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u95 Z1595 95),Z5245,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2407,Z6048,Z2407,Z2407⟩,⟨Z3500,Z7052,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3752,Z7332,Z35⟩,⟨Z973,(R (R Z4824 u12 12) u76 76),Z973,Z973⟩,⟨(R u40 Z1836 40),Z5540,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2746,(R Z6524 u111 111),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4016 u12 12) u76 76),Z7591,(R u7 Z316 7)⟩,⟨Z1194,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1194,Z1194⟩,⟨(R u40 Z2049 40),Z5679,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u121 Z2961 121),(R Z6793 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4416,Z519,Z519⟩,⟨Z1381,(R Z5113 u84 84),Z1381,Z1381⟩,⟨Z2250,(R Z5829 u120 120),Z2250,Z2250⟩,⟨Z3331,Z6906,Z3331,Z3331⟩⟩,⟨⟨Z774,(R (R (R Z4751 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨(R u1 Z1663 1),Z5303,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6132,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3809,Z7407,(R Z87 u68 68)⟩,⟨Z1044,(R (R Z4841 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1903,Z5577,Z1903,Z1903⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6713 u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4044 u12 12) u76 76),Z7651,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1235,Z4959,Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5706 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R (R Z6815 u68 68) u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z620,Z4571,Z620,Z620⟩,⟨(R Z1415 u12 12),(R Z5153 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2285,(R Z5850 u120 120),Z2285,Z2285⟩,⟨Z3385,Z6938,Z3385,Z3385⟩⟩,⟨⟨Z808,(R (R Z4769 u12 12) u76 76),Z808,Z808⟩,⟨Z1714,(R Z5370 u120 120),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z6236,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3581,Z7124,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z7491,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4860 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1956,(R Z5605 u120 120),Z1956,Z1956⟩,⟨Z2846,(R Z6734 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u84 84),Z7747,(R u65 Z418 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5048 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R Z5771 u120 120),Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6842 u68 68),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z663,(R Z4664 u120 120),Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5176 u84 84),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u111 111),(R Z5972 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3446,Z6975,Z3446,Z3446⟩⟩,⟨⟨Z859,(R (R Z4788 u12 12) u76 76),Z859,Z859⟩,⟨(R u114 Z1754 114),Z5445,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2632,Z6324,Z2632,Z2632⟩,⟨Z3642,Z7203,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7227,(R u1 Z5 1)⟩,⟨(R Z888 u50 50),(R (R Z4794 u12 12) u76 76),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1765,(R Z5470 u120 120),Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z6356,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R Z7498 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z4866 u12 12) u76 76),Z1103,Z1103⟩,⟨(R Z1972 u104 104),Z5617,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2862,(R Z6741 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u84 84),Z7765,(R u65 Z428 65)⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨(R Z2187 u122 122),Z5782,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3207 126),(R Z6857 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,(R Z4700 u120 120),Z680,Z680⟩,⟨(R u95 Z1487 95),(R (R Z5187 u84 84) u120 120),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2382 126),(R Z5992 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,Z6986,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,Z7300,(R u65 Z23 65)⟩,⟨Z941,(R (R Z4812 u12 12) u76 76),Z941,Z941⟩,⟨Z1817,(R Z5506 u120 120),Z1817,Z1817⟩,⟨(R u116 (R u114 Z2694 114) 116),Z6452,(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩⟩,⟨⟨Z297,(R (R Z3996 u12 12) u76 76),Z7563,Z297⟩,⟨(R u7 Z1135 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z6769 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4303 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1366 u31 31),(R Z5071 u84 84),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2237 u111 111),(R Z5808 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4739 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u95 (R Z1604 u87 87) 95),Z5270,(R u95 (R Z1604 u87 87) 95),(R u95 (R Z1604 u87 87) 95)⟩,⟨Z2422,Z6076,Z2422,Z2422⟩,⟨Z3512,Z7061,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7358,(R u1 Z40 1)⟩,⟨Z982,(R (R Z4829 u12 12) u76 76),Z982,Z982⟩,⟨(R (R Z1866 u68 68) u104 104),Z5552,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2761,(R Z6560 u111 111),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4024 u12 12) u76 76),Z7608,(R u71 Z322 71)⟩,⟨Z1201,(R Z4910 u84 84),Z1201,Z1201⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z6799 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4472,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1394,(R Z5125 u84 84),Z1394,Z1394⟩,⟨(R Z2264 u12 12),Z5834,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1692 65),Z5309,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6176,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3563,Z7091,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,Z7430,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R (R Z4847 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1919,Z5582,Z1919,Z1919⟩,⟨Z2828,(R Z6719 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4072,Z7693,(R u40 (R u7 Z343 7) 40)⟩,⟨(R u121 Z1268 121),Z4983,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z5744 u120 120),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z6822 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z632,Z4603,Z632,Z632⟩,⟨Z1421,(R Z5161 u84 84),Z1421,Z1421⟩,⟨(R Z2293 u76 76),(R Z5866 u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3415,Z6949,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4774 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1737 u50 50),(R Z5394 u120 120),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u116 (R u114 Z2587 114) 116),Z6256,(R u116 (R u114 Z2587 114) 116),(R u116 (R u114 Z2587 114) 116)⟩,⟨Z3593,(R Z7134 u111 111),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R Z7254 u111 111),(R u1 Z11 1)⟩,⟨(R u114 Z908 114),(R (R Z4798 u12 12) u76 76),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1790,Z5479,Z1790,Z1790⟩,⟨(R u116 Z2645 116),Z6376,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z267,Z3947,Z7508,Z267⟩,⟨Z1109,(R (R Z4871 u12 12) u76 76),Z1109,Z1109⟩,⟨(R Z1976 u104 104),Z5630,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2872 u120 120),(R Z6747 u68 68),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z440,(R (R Z4180 u84 84) u120 120),Z7804,Z440⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5057 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2196,(R Z5786 u120 120),Z2196,Z2196⟩,⟨(R u95 Z3255 95),(R (R Z6866 u68 68) u111 111),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z691,(R Z4712 u120 120),Z691,Z691⟩,⟨(R u95 Z1582 95),(R (R Z5191 u84 84) u120 120),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2390 126),(R Z6016 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,Z6997,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7307,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4816 u12 12) u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6472,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4002 u12 12) u76 76),Z7578,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R (R Z4894 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2035 40),(R Z5669 u120 120),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z2954 121),(R Z6779 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z491,(R Z4358 u120 120),Z491,Z491⟩,⟨(R u95 Z1372 95),(R Z5098 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2241 u111 111),(R Z5815 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4743 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u64 Z1626 64),Z5288,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2427,Z6104,Z2427,Z2427⟩,⟨Z3522,Z7068,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7380 u111 111),(R u1 Z44 1)⟩,⟨(R Z994 u52 52),(R (R Z4834 u12 12) u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1888,Z5559,Z1888,Z1888⟩,⟨Z2769,Z6632,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4035 u12 12) u76 76),(R Z7627 u111 111),(R u71 Z329 71)⟩,⟨Z1207,(R (R Z4918 u84 84) u120 120),Z1207,Z1207⟩,⟨(R u57 Z2095 57),Z5698,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),(R Z6806 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z602,Z4518,Z602,Z602⟩,⟨Z1399,(R (R Z5135 u84 84) u120 120),Z1399,Z1399⟩,⟨Z2271,Z5843,Z2271,Z2271⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨Z798,(R (R (R Z4761 u12 12) u76 76) u84 84),Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z5324 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6192,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z7103,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z160,Z3840,Z7446,Z160⟩,⟨(R Z1072 u87 87),(R (R Z4852 u12 12) u76 76),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1923,Z5586,Z1923,Z1923⟩,⟨Z2832,(R Z6724 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z368 71),Z4103,Z7714,(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5018 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5751 u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,(R Z6832 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z649,(R Z4639 u120 120),Z649,Z649⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5168 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5870 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z6955,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4780 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5417,Z1743,Z1743⟩,⟨(R u114 Z2596 114),(R Z6284 u111 111),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3613,(R Z7155 u111 111),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7272,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4802 u12 12) u76 76),Z917,Z917⟩,⟨Z1796,Z5490,Z1796,Z1796⟩,⟨(R u116 Z2649 116),Z6404,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,(R (R (R Z3978 u12 12) u76 76) u84 84),Z7518,Z287⟩,⟨Z1118,(R (R Z4875 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5643,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6751 u68 68),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R Z464 u12 12),Z4208,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨Z2217,Z5791,Z2217,Z2217⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6880 u68 68),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4724 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u95 Z1589 95),Z5237,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2396,Z6036,Z2396,Z2396⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7324,(R u65 Z32 65)⟩,⟨(R Z969 u87 87),(R (R Z4821 u12 12) u76 76),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z1829 40),Z5523,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6504,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4012 u12 12) u76 76),Z7587,(R u7 Z312 7)⟩,⟨Z1189,(R (R (R Z4898 u12 12) u76 76) u120 120),Z1189,Z1189⟩,⟨(R u40 Z2042 40),Z5676,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2958 121),(R Z6785 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4379,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1377,(R Z5110 u84 84),Z1377,Z1377⟩,⟨Z2245,Z5821,Z2245,Z2245⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4748 u12 12) u76 76) u120 120),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1649,(R Z5295 u120 120),Z1649,Z1649⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6120,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3530,Z7075,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,Z7400,(R u65 Z69 65)⟩,⟨Z1027,(R (R Z4838 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1897,(R Z5569 u120 120),Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6672,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4040 u12 12) u76 76) u120 120),Z7636,(R u7 Z335 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z4930,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2117 121),Z5703,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z6811 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z612,(R Z4543 u120 120),Z612,Z612⟩,⟨Z1407,(R Z5146 u84 84),Z1407,Z1407⟩,⟨Z2279,(R Z5847 u120 120),Z2279,Z2279⟩,⟨Z3380,Z6933,Z3380,Z3380⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,Z5356,Z1706,Z1706⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6212,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3575,Z7117,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3859,(R Z7483 u111 111),(R Z165 u12 12)⟩,⟨Z1076,(R (R Z4857 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨Z2838,(R Z6731 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),Z4116,Z7742,(R u1 Z392 1)⟩,⟨Z1282,(R Z5039 u120 120),Z1282,Z1282⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨(R u116 Z3117 116),(R Z6838 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z653,(R Z4661 u120 120),Z653,Z653⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5173 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2339,(R Z5960 u68 68),Z2339,Z2339⟩,⟨Z3441,Z6967,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4784 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1750 114),Z5429,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2605 114),Z6304,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3633,Z7195,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7293,(R u65 Z19 65)⟩,⟨Z926,(R (R Z4806 u12 12) u76 76),Z926,Z926⟩,⟨Z1813,(R Z5500 u120 120),Z1813,Z1813⟩,⟨Z2657,Z6424,Z2657,Z2657⟩⟩,⟨⟨Z293,(R (R Z3988 u12 12) u76 76),Z7539,Z293⟩,⟨(R Z1126 u94 94),(R (R (R Z4880 u12 12) u76 76) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z5648,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u40 Z2888 40),(R Z6757 u68 68),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨(R Z1362 u31 31),(R Z5066 u84 84),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6886,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z705,(R (R (R Z4733 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R u95 Z1598 95),Z5246,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2408,Z6052,Z2408,Z2408⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3753,Z7342,(R u1 Z36 1)⟩,⟨Z975,(R (R Z4825 u12 12) u76 76),Z975,Z975⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨Z2748,Z6532,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4019 u12 12) u76 76),Z7593,(R u7 Z317 7)⟩,⟨Z1195,(R (R (R Z4902 u12 12) u76 76) u120 120),Z1195,Z1195⟩,⟨(R u40 Z2052 40),Z5680,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2962 121),(R Z6794 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,Z4427,Z535,Z535⟩,⟨(R u95 Z1384 95),(R Z5114 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2253,Z5830,Z2253,Z2253⟩,⟨Z3339,Z6909,Z3339,Z3339⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5304 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z6148,Z2493,Z2493⟩,⟨Z3546,Z7084,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7412,Z88⟩,⟨Z1046,(R (R Z4842 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1905,(R Z5578 u120 120),Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R Z6715 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4046 u12 12) u76 76),Z7660,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z4963 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5714 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z6817 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,(R Z4579 u120 120),Z621,Z621⟩,⟨Z1416,(R (R Z5154 u84 84) u120 120),Z1416,Z1416⟩,⟨Z2289,(R Z5851 u120 120),Z2289,Z2289⟩,⟨Z3386,Z6939,Z3386,Z3386⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4770 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1723,Z5371,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3583,Z7129,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7493,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z4861 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1957,Z5606,Z1957,Z1957⟩,⟨Z2848,(R Z6735 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u84 84),Z7750,(R u65 Z421 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5049,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6844 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4666,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5183 u84 84),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2346,(R Z5976 u68 68),Z2346,Z2346⟩,⟨Z3449,Z6976,Z3449,Z3449⟩⟩,⟨⟨Z864,(R (R Z4789 u12 12) u76 76),Z864,Z864⟩,⟨(R u114 Z1755 114),(R Z5451 u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2634 u52 52),Z6328,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,Z7204,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7241,(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R (R Z4795 u12 12) u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1773,Z5473,Z1773,Z1773⟩,⟨(R u116 Z2642 116),Z6360,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3903 u84 84),Z7500,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z4867 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1973 u104 104),(R Z5622 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2863,(R Z6742 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R Z7767 u111 111),(R u65 Z430 65)⟩,⟨Z1322,(R Z5054 u120 120),Z1322,Z1322⟩,⟨(R Z2188 u122 122),(R Z5783 u120 120),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6859 u68 68),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z683,Z4703,Z683,Z683⟩,⟨Z1490,(R Z5188 u84 84),Z1490,Z1490⟩,⟨(R u126 Z2384 126),(R Z6000 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z6988,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,Z7301,(R u65 Z25 65)⟩,⟨Z942,(R (R Z4813 u12 12) u76 76),Z942,Z942⟩,⟨Z1818,(R Z5507 u120 120),Z1818,Z1818⟩,⟨(R u116 (R u114 Z2695 114) 116),Z6456,(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩⟩,⟨⟨Z298,(R (R Z3998 u12 12) u76 76),(R Z7565 u111 111),Z298⟩,⟨(R u7 Z1139 7),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z5660 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z6771 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4304 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1368 95),(R Z5072 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2238 u111 111),Z5809,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4740 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u95 (R Z1605 u87 87) 95),(R Z5274 u120 120),(R u95 (R Z1605 u87 87) 95),(R u95 (R Z1605 u87 87) 95)⟩,⟨Z2423,Z6080,Z2423,Z2423⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7359 u111 111),(R u1 Z41 1)⟩,⟨Z984,(R (R Z4830 u12 12) u76 76),Z984,Z984⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨Z2764,Z6568,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4030 u12 12) u76 76),Z7614,(R u71 Z324 71)⟩,⟨Z1203,(R Z4913 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2086 57),(R Z5690 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),(R Z6802 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4484,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1395,(R Z5126 u84 84),Z1395,Z1395⟩,⟨(R Z2267 u12 12),(R Z5835 u120 120),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩,⟨⟨Z787,(R (R (R Z4758 u12 12) u76 76) u84 84),Z787,Z787⟩,⟨(R u65 Z1694 65),(R Z5310 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6180,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3564,Z7096,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7437,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R Z4848 u12 12) u76 76),Z1058,Z1058⟩,⟨Z1920,Z5583,Z1920,Z1920⟩,⟨Z2829,(R Z6720 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4076,Z7696,(R u40 (R u7 Z344 7) 40)⟩,⟨(R u121 Z1270 121),(R Z4988 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6825 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,(R Z4610 u120 120),Z635,Z635⟩,⟨Z1424,(R (R Z5162 u84 84) u120 120),Z1424,Z1424⟩,⟨(R Z2294 u76 76),(R Z5867 u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3417,Z6951,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4775 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u50 50),(R Z5400 u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z6264,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3594,Z7145,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7256,(R u1 Z12 1)⟩,⟨(R u114 Z909 114),(R (R Z4799 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1791,Z5484,Z1791,Z1791⟩,⟨(R u116 Z2646 116),Z6380,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,(R (R Z3974 u12 12) u76 76),Z7512,Z268⟩,⟨Z1112,(R (R Z4872 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1977,(R Z5635 u120 120),Z1977,Z1977⟩,⟨(R (R Z2873 u87 87) u120 120),(R Z6748 u68 68),(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩⟩,⟨⟨Z459,(R Z4184 u84 84),(R Z7827 u111 111),Z459⟩,⟨(R Z1338 u122 122),(R Z5058 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2198,(R Z5787 u120 120),Z2198,Z2198⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6868 u68 68),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z693,Z4715,Z693,Z693⟩,⟨(R u95 Z1583 95),(R Z5205 u120 120),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u126 Z2391 126),(R (R Z6020 u68 68) u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R Z6998 u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7312,(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4817 u12 12) u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 Z1823 40),(R Z5518 u120 120),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2719,(R Z6484 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4004 u12 12) u76 76),Z7581,(R u7 Z308 7)⟩,⟨Z1182,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1182,Z1182⟩,⟨(R u40 Z2036 40),Z5672,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2955 121),(R Z6780 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4360 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u95 Z1373 95),(R (R Z5099 u84 84) u120 120),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4744 u12 12) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1637 95),(R Z5289 u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3524,Z7069,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3792,(R Z7392 u111 111),(R u65 Z66 65)⟩,⟨(R Z996 u52 52),(R (R (R Z4835 u12 12) u76 76) u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1893,Z5562,Z1893,Z1893⟩,⟨Z2770,(R Z6644 u111 111),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4036 u12 12) u76 76),Z7629,(R u71 Z331 71)⟩,⟨Z1222,(R Z4919 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z5699 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3031 57),(R Z6807 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z605,Z4535,Z605,Z605⟩,⟨Z1401,(R Z5141 u84 84),Z1401,Z1401⟩,⟨Z2273,(R Z5844 u120 120),Z2273,Z2273⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨Z799,(R (R (R Z4763 u12 12) u76 76) u84 84),Z799,Z799⟩,⟨(R u65 Z1701 65),(R Z5337 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z6196,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z7107,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3841,Z7447,(R Z162 u12 12)⟩,⟨(R Z1073 u87 87),(R (R Z4854 u12 12) u76 76),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨Z2834,(R Z6725 u68 68),Z2834,Z2834⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4108,(R Z7715 u111 111),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1277 121),(R Z5026 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5752,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6833 u68 68),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z650,Z4643,Z650,Z650⟩,⟨(R Z1443 u76 76),(R (R Z5169 u84 84) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5871,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z6959,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1744 114),Z5421,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u116 (R u114 Z2598 114) 116),Z6292,(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,⟨Z3620,Z7175,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,Z7274,(R u1 Z16 1)⟩,⟨Z919,(R (R Z4803 u12 12) u76 76),Z919,Z919⟩,⟨Z1799,(R Z5491 u120 120),Z1799,Z1799⟩,⟨Z2651,Z6408,Z2651,Z2651⟩⟩,⟨⟨Z288,(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7519 u111 111),Z288⟩,⟨Z1121,(R (R Z4876 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5644 u120 120),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2877 u87 87),(R Z6753 u68 68),(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z472,Z4211,Z472,Z472⟩,⟨Z1349,(R Z5062 u84 84),Z1349,Z1349⟩,⟨Z2219,Z5792,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6882 u68 68) u111 111),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4727 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1591 95),Z5242,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2402,Z6040,Z2402,Z2402⟩,⟨Z3496,Z7018,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7328,(R u65 Z33 65)⟩,⟨Z971,(R (R Z4822 u12 12) u76 76),Z971,Z971⟩,⟨(R u40 Z1831 40),(R Z5529 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6508,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4014 u12 12) u76 76),Z7589,(R u7 Z314 7)⟩,⟨Z1191,(R (R Z4899 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u40 Z2044 40),(R Z5677 u120 120),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2959 121),(R Z6786 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4408,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1378 95),(R Z5111 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2247,Z5822,Z2247,Z2247⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩,⟨⟨Z758,(R (R Z4749 u12 12) u76 76),Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),Z5296,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u40 Z2463 40),Z6124,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,Z7401,(R u65 Z70 65)⟩,⟨Z1032,(R (R Z4839 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1898,Z5570,Z1898,Z1898⟩,⟨(R u126 Z2807 126),Z6700,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4042 u12 12) u76 76),Z7639,(R u7 Z336 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z4934 u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2119 121),Z5704,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R Z6812 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨Z1409,(R Z5148 u84 84),Z1409,Z1409⟩,⟨Z2280,Z5848,Z2280,Z2280⟩,⟨Z3382,Z6934,Z3382,Z3382⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4767 u12 12) u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,(R Z5360 u120 120),Z1712,Z1712⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6224 u111 111),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3577,Z7118,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3860,Z7489,(R Z166 u12 12)⟩,⟨Z1077,(R (R Z4858 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u40 Z1937 40),(R Z5595 u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2839,(R Z6732 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z398 1),(R Z4121 u84 84),Z7744,(R u1 Z398 1)⟩,⟨Z1288,Z5040,Z1288,Z1288⟩,⟨Z2173,(R Z5765 u120 120),Z2173,Z2173⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6840 u68 68),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z654,(R Z4662 u120 120),Z654,Z654⟩,⟨Z1447,(R Z5174 u84 84),Z1447,Z1447⟩,⟨(R Z2342 u111 111),(R Z5964 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3443,(R Z6968 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4786 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1752 114),(R Z5440 u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6308,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3635,(R Z7199 u111 111),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7294,(R u65 Z20 65)⟩,⟨Z935,(R (R Z4809 u12 12) u76 76),Z935,Z935⟩,⟨Z1814,Z5501,Z1814,Z1814⟩,⟨Z2658,Z6428,Z2658,Z2658⟩⟩,⟨⟨Z294,(R (R Z3990 u12 12) u76 76),Z7548,Z294⟩,⟨(R Z1127 u94 94),(R (R Z4881 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z5649,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u40 Z2898 40) 64),(R Z6760 u68 68),(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨Z484,Z4272,Z484,Z484⟩,⟨(R Z1363 u31 31),(R Z5068 u84 84),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2230,(R Z5799 u120 120),Z2230,Z2230⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6887,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4734 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 (R Z1600 u87 87) 95),Z5249,(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,⟨Z2411,Z6056,Z2411,Z2411⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z7346,(R u1 Z37 1)⟩,⟨Z976,(R (R Z4826 u12 12) u76 76),Z976,Z976⟩,⟨(R u116 Z1847 116),Z5547,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2749,Z6544,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4020 u12 12) u76 76),(R Z7594 u111 111),(R u71 Z318 71)⟩,⟨Z1197,(R (R Z4903 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u40 Z2053 40),Z5683,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2963 121),(R Z6795 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z538,(R Z4458 u120 120),Z538,Z538⟩,⟨(R u95 Z1385 95),(R Z5115 u84 84),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2254,Z5831,Z2254,Z2254⟩,⟨Z3351,Z6910,Z3351,Z3351⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),Z5305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6160 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3547,Z7085,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,Z7413,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z4844 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1908,Z5579,Z1908,Z1908⟩,⟨Z2825,(R Z6716 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4047 u12 12) u76 76),Z7689,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z4964,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6818 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z624,Z4583,Z624,Z624⟩,⟨(R Z1417 u12 12),(R Z5155 u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R Z2290 u76 76),Z5852,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4771 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1727,(R Z5379 u120 120),Z1727,Z1727⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3585,Z7130,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7494,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4863 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z5612,Z1968,Z1968⟩,⟨Z2849,(R Z6737 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z422 65),(R Z4147 u84 84),(R Z7751 u111 111),(R u65 Z422 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5050,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2183 u122 122),Z5773,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6845 u68 68) u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4668,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5184 u84 84) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u111 111),(R Z5980 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩,⟨⟨Z875,(R (R Z4790 u12 12) u76 76),Z875,Z875⟩,⟨(R u114 Z1757 114),Z5457,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2635 u52 52),(R Z6340 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z7216,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40324 ok40324)
