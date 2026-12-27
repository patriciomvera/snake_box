import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557561364520) (lf 7969876246530466807864) (lf 90117)) (node (lf 1351717) (lf 98962757812264) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 1053954470104891464) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 6789140484234552836104) (lf 974899) (lf 974899))) (node (node (lf 9664798852) (lf 100066027552796) (lf 9664798852) (lf 9664798852)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1008926170144309338) (lf 5302214727) (lf 5302214727)) (node (lf 3211535) (lf 8191020978444014092300) (lf 3211535) (lf 3211535))) (node (node (lf 1450129) (lf 12482838586) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1130500273559961622) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 85766739132444) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 1053942376819408950) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973774) (lf 138001057972280) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3285391) (lf 8191237164420267802660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138823) (lf 864791188308672523) (lf 104458973921342) (lf 1138823)) (node (lf 56628540153895) (lf 102263037575208) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 123153758814280) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 6789194527430081380360) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 12482723880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8456552548) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 8191102043237306908684) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 12885737536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217803412) (lf 98962892423220) (lf 101167217803412) (lf 101167217803412)) (node (lf 14564384981) (lf 137999044624410) (lf 14564384981) (lf 14564384981)) (node (lf 3260747) (lf 7231979443291280621590) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 819740900799725596) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 918836587021303866) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 16844980294) (lf 6913040483) (lf 6913040483)) (node (lf 3473791) (lf 828753595599355942) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409392645) (lf 117657073008712) (lf 999917870841004102) (lf 1409392645)) (node (lf 31339370061861) (lf 981896874993221672) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410282221763) (lf 981896877409255500) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056379) (lf 7969849198544423469064) (lf 2056379) (lf 2056379))) (node (node (lf 385031) (lf 116559775957036) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 94566456541228) (lf 12819226791) (lf 12819226791)) (node (lf 8043744303020015894674) (lf 137997836746760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3457321) (lf 6493992585651732906004) (lf 3457321) (lf 3457321))) (node (node (lf 954862087049461892) (lf 13691027532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 8043645207327418089526) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1130496976098770982) (lf 122610245001371) (lf 122610245001371)) (node (lf 3539285) (lf 882790194729222170) (lf 3539285) (lf 3539285))) (node (node (lf 1826975) (lf 954848891365916700) (lf 1826975) (lf 1826975)) (node (lf 4362592305) (lf 1053947873035092032) (lf 4362592305) (lf 4362592305)) (node (lf 61030076604459) (lf 6789032397843495747592) (lf 61030076604459) (lf 61030076604459)) (node (lf 12886007872) (lf 972868784883286054) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 73735) (lf 1008923973604081750) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1053965465221333032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920055308) (lf 116555078467668) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 12080431156) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 864790092957876276) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217476) (lf 1130525561656688652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3506485) (lf 828743700665794580) (lf 3506485) (lf 3506485))) (node (node (lf 7896026205551422750854) (lf 123159932829786) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511056563710617616424) (lf 8633995060882726027318) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8265136760400524181660) (lf 1130514568553513002) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391845) (lf 792723699068698660) (lf 3391845) (lf 3391845))) (node (node (lf 1008911880251736208) (lf 819749693805658152) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1613893) (lf 8634058116775067467840) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999)) (node (lf 15704580202) (lf 7969822198936891752496) (lf 15704580202) (lf 15704580202))))) (node (node (node (node (lf 155659) (lf 9060728872) (lf 972878680487936056) (lf 155659)) (node (lf 55528894308389) (lf 837769590141796392) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 116556688949320) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396739890462770) (lf 7969732104954111623176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 352267) (lf 112160655638556) (lf 352267) (lf 352267)) (node (lf 1351106279510409228) (lf 8043618180232095678508) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1053962166686482522) (lf 7449731143) (lf 7449731143)) (node (lf 3326223) (lf 6789077436038792790028) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 954862085505450036) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571222) (lf 137998776188950) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3342661) (lf 8191093041535610290198) (lf 3342661) (lf 3342661))) (node (node (lf 8043492070650799079562) (lf 8264916049926136627228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998013082) (lf 8043645209526441345082) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008928926440472734) (lf 138001460543550) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359091) (lf 999889283538534436) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 981884783653765174) (lf 999903577189777470) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 105561572507688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 128649974825032) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7969786148149640167432) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552835717) (lf 14227767336) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 954857687458938924) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1130484879457419272) (lf 6107619411) (lf 6107619411)) (node (lf 3375389) (lf 7969759128750899150860) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 14227767368) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 98964503052340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1130525562596212762) (lf 1794139) (lf 1794139)) (node (lf 3490125) (lf 8191210135125922136086) (lf 3490125) (lf 3490125))) (node (node (lf 14832345229) (lf 8265006121918684200988) (lf 14832345229) (lf 14832345229)) (node (lf 106115691372719) (lf 963872583295090746) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 138002265931850) (lf 15772442787) (lf 15772442787)) (node (lf 117656804573195) (lf 8191183122324250886182) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 4630683653) (lf 9060728904) (lf 999917870841004112) (lf 4630683653)) (node (lf 10920724719606218145828) (lf 1008922871206674472) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8634004080183119200394) (lf 1008918475173527628) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735103) (lf 882780299124572168) (lf 8523735103) (lf 8523735103))) (node (node (lf 81605370723245044590002182) (lf 11543560236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 7822239241346715402292) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522516036) (lf 1130484879725854732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3309867) (lf 738671708118220820) (lf 3309867) (lf 3309867))) (node (node (lf 10256632915856606773254) (lf 119860995244116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 864791192469504054) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1130511269750145062) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490135) (lf 6789149506826970382372) (lf 3490135) (lf 3490135))) (node (node (lf 12819095703) (lf 8634058096983858167836) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 8043735284817523802176) (lf 12953575601) (lf 12953575601)) (node (lf 1630363545428901930) (lf 630578719991365640) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 13691347020) (lf 999890383050244134) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1122439) (lf 1053962168901124186) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 6715425585324827770924) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 116556689096788) (lf 121509793800333) (lf 121509793800333)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 981883680853655604) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573102740) (lf 1130494775867523092) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3424567) (lf 7969876226739257507860) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 15033204832) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 954863185017077814) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 1130534359763107882) (lf 69825498701911) (lf 69825498701911)) (node (lf 3539301) (lf 828752496087728164) (lf 3539301) (lf 3539301))) (node (node (lf 2617548835) (lf 963864884028997672) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 8634085138372831739968) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324303) (lf 7231799291609604079624) (lf 69826438324303) (lf 69826438324303)) (node (lf 1138814) (lf 7969876242132420296752) (lf 1138814) (lf 1138814))))) (node (node (node (node (lf 548883) (lf 918828891312324652) (lf 8191264197013148352568) (lf 548883)) (node (lf 99517413499013) (lf 1008906378532012072) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 117654589980744) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023603) (lf 7231871349203642138632) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8633941012189639344172) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1053962168028708954) (lf 16040845519) (lf 16040845519)) (node (lf 3277077) (lf 6125012663782550487052) (lf 3277077) (lf 3277077))) (node (node (lf 10403094675) (lf 12483280954) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 8265123228703135580212) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743))) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 963872580610621498) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338137) (lf 1130525565012131902) (lf 6510338137) (lf 6510338137)) (node (lf 3506547) (lf 6789167522324991524902) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 981886982408585274) (lf 999906875724578884) (lf 1597587)) (node (lf 100067236438150) (lf 119852807815208) (lf 100067236438150) (lf 100067236438150)) (node (lf 58829979607107) (lf 954875278034370636) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023607) (lf 7453313342881852227592) (lf 2023607) (lf 2023607))) (node (node (lf 7527046280383705464964) (lf 819240) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 981879283612598316) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1130494775062216712) (lf 14698586323) (lf 14698586323)) (node (lf 3178789) (lf 8191183108030599725068) (lf 3178789) (lf 3178789))) (node (node (lf 117110136283283) (lf 819272) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161703) (lf 7896044233139708969014) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224275482) (lf 1130500274499485732) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244369) (lf 972859988790345750) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 85770363273244) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 981886981804605498) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1603336999258325028) (lf 138003608223824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 1138728) (lf 855775194034716710) (lf 1138728) (lf 1138728)))) (node (node (node (lf 13221568645) (lf 112159514984524) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 981902372551442472) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1053954471447314508) (lf 1679437) (lf 1679437)) (node (lf 1040481) (lf 74772159971336) (lf 1040481) (lf 1040481))) (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 819754095073476660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510599237843) (lf 1130494775330652172) (lf 121510599237843) (lf 121510599237843)) (node (lf 3522861) (lf 6789149498030877360148) (lf 3522861) (lf 3522861))) (node (node (lf 84023517546408279781031942) (lf 128657088397396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1008906378532159542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130522264866586662) (lf 14832853197) (lf 14832853197)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987))) (node (node (lf 15100797085) (lf 8634085118581622439964) (lf 15100797085) (lf 15100797085)) (node (lf 4765294659) (lf 954868682575216704) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 6789068426640514777096) (lf 131407411962027) (lf 131407411962027)) (node (lf 14362402902) (lf 7010591503803715354666) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 9740061023700435124228) (lf 123154631262304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 7822230229749414133804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960038027404) (lf 981902374967394390) (lf 120960038027404) (lf 120960038027404)) (node (lf 3260681) (lf 6493920523659648335884) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 1053941275965325364) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 137998641971220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277113) (lf 909808493958610964) (lf 3277113) (lf 3277113))) (node (node (lf 85231410240267290920763402) (lf 835684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 981884781170737206) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 1130514568956166192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457383) (lf 8781478931584518651940) (lf 3457383) (lf 3457383))) (node (node (lf 11476967587) (lf 1053936877918584872) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 105561572802624) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503584176538181550126) (lf 6125012661583527231496) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 963856091493089308) (lf 7231979461982978293816) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1138821) (lf 94567328940076) (lf 8781650079365475319864) (lf 1138821)) (node (lf 98967120789636) (lf 102259413696552) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535120453641) (lf 1053962166686400584) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 42334217674757) (lf 10470015004) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119165653132) (lf 94566456295468) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396576851988690042896) (lf 1053965465221382240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3277079) (lf 7231862344203410636812) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 1008905279289163828) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332287332425) (lf 1130500273828397082) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490121) (lf 828744799506333718) (lf 3490121) (lf 3490121))) (node (node (lf 156132597465100) (lf 810733703289798684) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705591) (lf 102263037689914) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 1130522266879852612) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 792724798580326438) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 102263642112058) (lf 999910174259494982) (lf 872488965)) (node (lf 22542605918217) (lf 128649974579240) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 8265105227498765598796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1777849) (lf 8781478916191355863048) (lf 1777849) (lf 1777849))) (node (node (lf 139271) (lf 98967589650476) (lf 139271) (lf 139271)) (node (lf 16040468655) (lf 8634085127377715462188) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 1130507969201946632) (lf 14430134467) (lf 14430134467)) (node (lf 3260711) (lf 6051207677487115059220) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283269) (lf 116561923440716) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8633913996089433210934) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439179) (lf 1130514568150859812) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391829) (lf 8191102050933888303130) (lf 3391829) (lf 3391829))) (node (node (lf 6375858207) (lf 918820094346887196) (lf 6375858207) (lf 6375858207)) (node (lf 864796144030826654) (lf 1053944575842664506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 5460866824533992112136) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 12214919222) (lf 882796791798988838) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 11074183301) (lf 963886877818667092) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1053962166686400552) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1008922871475208276) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 909801896888844296) (lf 3187075) (lf 3187075))) (node (node (lf 1695883) (lf 117659824472116) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 8265006135112823734324) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 137998105100300) (lf 121510599237829) (lf 121510599237829)) (node (lf 3309873) (lf 7010555462912068419604) (lf 3309873) (lf 3309873))) (node (node (lf 819742003734659206) (lf 14362116182) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 100064014434358) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1130504672948715562) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 765702101304426532) (lf 3318163) (lf 3318163))) (node (node (lf 15101075601) (lf 85770363502620) (lf 15101075601) (lf 15101075601)) (node (lf 14161584323) (lf 963875881829974080) (lf 14161584323) (lf 14161584323)) (node (lf 1126030764498763946) (lf 666607517010395144) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 15033524320) (lf 882798990822244394) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 79174032212100) (lf 128652189614186) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 810742497772208172) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 1008923972731666518) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 666609715362562060) (lf 3195149) (lf 3195149))) (node (node (lf 1187981) (lf 12214648886) (lf 1187981) (lf 1187981)) (node (lf 12282388643) (lf 918833286741590068) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1130488178931875862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162431) (lf 6125012669280108625942) (lf 3162431) (lf 3162431))) (node (node (lf 85232590957989897410068490) (lf 15704506474) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 1008906380545622070) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 1130507972423172152) (lf 123710025162959) (lf 123710025162959)) (node (lf 3441003) (lf 882795691616272420) (lf 3441003) (lf 3441003))) (node (node (lf 12013854883) (lf 98960878764072) (lf 12013854883) (lf 12013854883)) (node (lf 112163408068740) (lf 954875276826345544) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407344681134) (lf 693629114774667272) (lf 131407344681134) (lf 131407344681134)) (node (lf 98965375057960) (lf 7969849224932702535736) (lf 98965375057960) (lf 98965375057960)))))) (node (node (node (node (node (lf 155653) (lf 117656804573224) (lf 8191237175415384080440) (lf 155653)) (node (lf 29140078338083) (lf 98962892029992) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 112158642372680) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 7231862342004387381256) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 819749696892747820) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 8634085152666482901082) (lf 6375989323) (lf 6375989323)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 954862083760619572) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068439) (lf 1130504671606538262) (lf 135804653068439) (lf 135804653068439)) (node (lf 3547567) (lf 7010501420816051503126) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 85768618180636) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816351084699) (lf 864793387868880954) (lf 102816351084699) (lf 102816351084699)) (node (lf 8265145767599913156766) (lf 1130525564609478712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309935) (lf 8781532974780047196196) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204359) (lf 918834388870463542) (lf 972881979022819390) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 105557948629032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 6845923400) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800679) (lf 7231916385199915925512) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000834017453136196747268) (lf 12885426216) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259887) (lf 954857685714108460) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 128651317035108) (lf 5839167571) (lf 5839167571)) (node (lf 3244315) (lf 7231889365801174908940) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 128655746220096) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1053941275965554740) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130514567479771162) (lf 15101272279) (lf 15101272279)) (node (lf 3342667) (lf 855766397270605846) (lf 3342667) (lf 3342667))) (node (node (lf 121506572230797) (lf 819740900933943324) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405495) (lf 954865384040333370) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 138003205521478) (lf 7181475939) (lf 7181475939)) (node (lf 1105931) (lf 7453313359374526644262) (lf 1105931) (lf 1105931)))) (node (node (node (lf 2483134469) (lf 123154631229512) (lf 1071975465952673862) (lf 2483134469)) (node (lf 26940786647049) (lf 1008918473160097832) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1008918473428697164) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056413) (lf 8191210127429340741640) (lf 2056413) (lf 2056413))) (node (node (lf 385055) (lf 117659287601196) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 1053936879261270060) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1130522262853320712) (lf 1744981) (lf 1744981)) (node (lf 3162411) (lf 6789140490831622602772) (lf 3162411) (lf 3162411))) (node (node (lf 7822230220957683957892) (lf 13691043916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1130500274633703462) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359063) (lf 999883785980395546) (lf 3359063) (lf 3359063))) (node (node (lf 10671579287) (lf 8043744272225569259548) (lf 10671579287) (lf 10671579287)) (node (lf 4362543153) (lf 105561572573248) (lf 4362543153) (lf 4362543153)) (node (lf 58830516477995) (lf 7231754255613330292744) (lf 58830516477995) (lf 58830516477995)) (node (lf 1105992) (lf 999890383050162214) (lf 1105992) (lf 1105992)))) (node (node (node (lf 188423) (lf 117657073336406) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 123153758814248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 1053958868151599188) (lf 121509793849541) (lf 121509793849541)) (node (lf 3285391) (lf 8781623031379431981064) (lf 3285391) (lf 3285391))) (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 918833285130944564) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573217428) (lf 1130534357749841932) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3522869) (lf 882786895523250196) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 14630551642) (lf 1269787) (lf 1269787)) (node (lf 1405158271937331240) (lf 918834387998048310) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1826911) (lf 138000118448170) (lf 1826911) (lf 1826911)) (node (lf 3424613) (lf 7969786163542802956324) (lf 3424613) (lf 3424613))) (node (node (lf 123158188507280) (lf 837764092583575592) (lf 123158188507280) (lf 123158188507280)) (node (lf 42336097181763) (lf 981890280339488832) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826438324327) (lf 6493929528659879837704) (lf 69826438324327) (lf 69826438324327)) (node (lf 15704612970) (lf 7969849220534656024624) (lf 15704612970) (lf 15704612970))))) (node (node (node (node (lf 286731) (lf 810742499986800684) (lf 999900278654812216) (lf 286731)) (node (lf 55528894341157) (lf 864791188308672552) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 981902372551442504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 8191093033839028895752) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 116558702215196) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 837764095402262572) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 119855223963738) (lf 7449862223) (lf 7449862223)) (node (lf 3178773) (lf 7231799293808627335180) (lf 3178773) (lf 3178773))) (node (node (lf 3422773267) (lf 12483067962) (lf 3422773267) (lf 3422773267)) (node (lf 1387139475112869908) (lf 8043744285419708792884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108004270019068054) (lf 1130514567211335702) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162439) (lf 6494001593950499291158) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539944263818) (lf 774704904525938716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126002723126591642) (lf 864793389747929146) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1004422578034032798) (lf 1130514569895690302) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391859) (lf 8191264186018032074788) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 8191327250706466537534) (lf 1335435)) (node (lf 819750800901554310) (lf 112155286896680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 8456552520) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798647) (lf 7010591485112017682440) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552966797) (lf 14362001448) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 8265105209906579554348) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 1130485978969063432) (lf 6107586627) (lf 6107586627)) (node (lf 3473693) (lf 7969786150348663422988) (lf 3473693) (lf 3473693))) (node (node (lf 10182981059645083369476) (lf 14362001480) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 1053941277307781172) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1130534358689366042) (lf 52232909840411) (lf 52232909840411)) (node (lf 3539277) (lf 882787995705966614) (lf 3539277) (lf 3539277))) (node (node (lf 990878240020267148) (lf 864776897073512476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691372703) (lf 8265123232001670463546) (lf 106115691372703) (lf 106115691372703)) (node (lf 128658095751330) (lf 1130525565817438282) (lf 128658095751330) (lf 128658095751330)) (node (lf 10470121500) (lf 8781478932684030279718) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9463472261) (lf 954875280517398604) (lf 1071975465952673872) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 116554944118824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634058124478226456714) (lf 1053954470105088076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523604031) (lf 7969876220142187741192) (lf 8523604031) (lf 8523604031))) (node (node (lf 1187979) (lf 128654404042796) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 7896026217641687826484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 1130485979237498892) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326251) (lf 7969732111551181389844) (lf 3326251) (lf 3326251))) (node (node (lf 10256777031044682629126) (lf 123159530176596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 918834384642572342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 137999849930790) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178841) (lf 7010510435711887654948) (lf 3178841) (lf 3178841))) (node (node (lf 14966579351) (lf 981870489130188828) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 8265096213702441074752) (lf 12953526449) (lf 12953526449)) (node (lf 1630361895557480490) (lf 6051198663690790535176) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 14227767303) (lf 8191327237512327004198) (lf 14227767303) (lf 14227767303)))) (node (node (node (lf 1237127) (lf 119855828156506) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 6862999537914772619308) (lf 129204227498147) (lf 129204227498147)) (node (lf 120960038027460) (lf 1053958869493825620) (lf 120960038027460) (lf 120960038027460)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 12214403126) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 1008905279020531764) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130496974890811412) (lf 1761367) (lf 1761367)) (node (lf 3473719) (lf 8191237155624174780436) (lf 3473719) (lf 3473719))) (node (node (lf 50029859659795) (lf 15033221216) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526455) (lf 8265105215404137693238) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701855) (lf 1130504673351368752) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359079) (lf 828752496758816804) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 981879282806915112) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1008911878103760960) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291535) (lf 675614715594063880) (lf 69826438291535) (lf 69826438291535)) (node (lf 819740903416971292) (lf 96762392526896) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548899) (lf 954857688331354156) (lf 972878680488017976) (lf 548899)) (node (lf 810742502000967812) (lf 100062269456424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1053959967663112264) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056419) (lf 747672309632122888) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 10469802012) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 864785694911365164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130856783569098) (lf 123152148234336) (lf 130856783569098) (lf 130856783569098)) (node (lf 3162391) (lf 6789095450437302304780) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 12885491776) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 981883681524891700) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 1130493676758532122) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293511) (lf 7010528442413815775254) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 8264952078723155656732) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 981886979388538938) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 1130534361105285182) (lf 6510338129) (lf 6510338129)) (node (lf 3539315) (lf 7010528451209908797478) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597603) (lf 981886982677020730) (lf 972885277557784644) (lf 1597603)) (node (lf 819750800901554310) (lf 123151745351720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 8634031101774372962380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577650871) (lf 828737103596027912) (lf 16577650871) (lf 16577650871))) (node (node (lf 7527046286980976582794) (lf 835624) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 8634058105779951190060) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 882782498147827724) (lf 3162407) (lf 3162407))) (node (node (lf 99516339626117) (lf 835656) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 8043618185729653817398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558295504352788506) (lf 1130504672546062372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293521) (lf 738675005982015514) (lf 3293521) (lf 3293521))) (node (node (lf 6375596059) (lf 8265060165114212745244) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 102263037919290) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603336999258325028) (lf 138004682096720) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 11543863340) (lf 7969849215037097885734) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 10000375941) (lf 112159515000908) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 117654589980712) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 963886875335639124) (lf 44535388921925) (lf 44535388921925)) (node (lf 1040449) (lf 972852292208869384) (lf 1040449) (lf 1040449))) (node (node (lf 1695889) (lf 12080185396) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 819754096684089396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530437) (lf 1130496974353940492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178801) (lf 7010510426915794632724) (lf 3178801) (lf 3178801))) (node (node (lf 118208171532435) (lf 14228111444) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 100062269603894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 1130525563401519142) (lf 14832853149) (lf 14832853149)) (node (lf 3473755) (lf 8191102056431446442020) (lf 3473755) (lf 3473755))) (node (node (lf 15101075615) (lf 1008892086894460956) (lf 15101075615) (lf 15101075615)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419)) (node (lf 14362435670) (lf 828755795293700138) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 9740205138888510980100) (lf 1053965467436007520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 7896017206044386557996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 1008923970986836054) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3293449) (lf 6789068428839538032652) (lf 3293449) (lf 3293449))) (node (node (lf 5435957257) (lf 119858981978166) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 98964502806580) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 1130514567077117972) (lf 52232641470535) (lf 52232641470535)) (node (lf 3359035) (lf 7969903248337021779988) (lf 3359035) (lf 3359035))) (node (node (lf 85232590831888008332066826) (lf 1032292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 981884782781349942) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 138000521101360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3539303) (lf 7231979450987862016036) (lf 3539303) (lf 3539303))) (node (node (lf 12013838499) (lf 94566456066088) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1053947873035337792) (lf 117111747289221) (lf 117111747289221)) (node (lf 110621361574202983892762670) (lf 6789095448238279049224) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 1008892087766876188) (lf 855785088968278072) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1204357) (lf 94567328956460) (lf 882809985267433534) (lf 1204357)) (node (lf 810742502000967812) (lf 954865381221548072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 119855223881800) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 11543085096) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634421388) (lf 8043699245025388494892) (lf 96768634421388) (lf 96768634421388)) (node (lf 12396644407632502292496) (lf 123153758863456) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3293463) (lf 7969732107153134878732) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 119859653066816) (lf 14161207443) (lf 14161207443)) (node (lf 101167217918100) (lf 1008905279423381556) (lf 101167217918100) (lf 101167217918100)) (node (lf 12691792317210438565960) (lf 1130504671874973722) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162443) (lf 7453313350578433622038) (lf 3162443) (lf 3162443))) (node (node (lf 10537361557) (lf 7084369465202851627036) (lf 10537361557) (lf 10537361557)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305049) (lf 1130525565414785092) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 7969786164642314584102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 102263910547514) (lf 118753162035270) (lf 1409359877)) (node (lf 31339370061863) (lf 8456306728) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813212455107) (lf 963882478899740748) (lf 113813212455107) (lf 113813212455107)) (node (lf 16510550200) (lf 7231979435594699227144) (lf 16510550200) (lf 16510550200))) (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1008900882987483180) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1130511267736879112) (lf 14430134419) (lf 14430134419)) (node (lf 3309863) (lf 7231799298206673846292) (lf 3309863) (lf 3309863))) (node (node (lf 810733704834072708) (lf 117661435084876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 864791188845625398) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 137999715794980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424597) (lf 828746998529589274) (lf 3424597) (lf 3424597))) (node (node (lf 1302683) (lf 7896161312436369653788) (lf 1302683) (lf 1302683)) (node (lf 860289795624386718) (lf 918839882200711232) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219110) (lf 6051162634893771505672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 12214951990) (lf 7969876236634862157862) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 13221666949) (lf 1008922874092453972) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 119855223881768) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104516) (lf 1008922871609426004) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3195139) (lf 972852292208951304) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 119858847760436) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 864790091213045812) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 1130514566540247052) (lf 121510599237781) (lf 121510599237781)) (node (lf 3375413) (lf 7969786154746709934100) (lf 3375413) (lf 3375413))) (node (node (lf 963857191810515078) (lf 14362132566) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339772813353) (lf 8043699250522946633782) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832804045) (lf 1130507971483648042) (lf 14832804045) (lf 14832804045)) (node (lf 3342687) (lf 7969759141945038684196) (lf 3342687) (lf 3342687))) (node (node (lf 105563720745104) (lf 1053928081826037788) (lf 105563720745104) (lf 105563720745104)) (node (lf 15235326147) (lf 8265123235300205346880) (lf 15235326147) (lf 15235326147)) (node (lf 1126030764498567338) (lf 7969660047360073564168) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 1106020) (lf 7010591507102250238000) (lf 1106020) (lf 1106020)))) (node (node (node (lf 79174032212100) (lf 10469310492) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 8633886968994110799916) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 117656200708182) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 7453151215494289850380) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 128655075131446) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8633995059783214399540) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1130493676490096662) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351))) (node (node (lf 87421711769747) (lf 774704900767809564) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629402) (lf 100064014663734) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 1130511270958104632) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457387) (lf 7453367401470543560740) (lf 3457387) (lf 3457387))) (node (node (lf 15235080355) (lf 963869282075574312) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 1008918473160097864) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958065) (lf 6125057697579801018376) (lf 1958065) (lf 1958065)) (node (lf 100059182333963) (lf 8191210153817619808312) (lf 100059182333963) (lf 100059182333963)))))) (node (node (node (node (node (lf 286725) (lf 9328951336) (lf 909828284765225016) (lf 286725)) (node (lf 29140078370853) (lf 1053941275965161512) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 116555078336584) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 738665110377365512) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 819749698637578284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1008926171754922074) (lf 7449731147) (lf 7449731147)) (node (lf 3260687) (lf 5682272791614206427148) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 954862083894837300) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568621101266) (lf 1130507970141470742) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3178821) (lf 7231862349700968775702) (lf 3178821) (lf 3178821))) (node (node (lf 120409073868947) (lf 6641602571436743295004) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998078634) (lf 7822284280641524072506) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708973726) (lf 1130534360702631992) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342703) (lf 90165322760228) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335431) (lf 954863185889493046) (lf 999903577189695550) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 954868679756480552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460473106039095364) (lf 128649974808648) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8523800663) (lf 792708305905909768) (lf 8523800663) (lf 8523800663))) (node (node (lf 95118293082253) (lf 589864) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 954857685848326188) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 128651317035110) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 7453250294686092181516) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 12885934144) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 98964503035956) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 137999044706330) (lf 15101272277) (lf 15101272277)) (node (lf 3440973) (lf 7453340372176197894166) (lf 3440973) (lf 3440973))) (node (node (lf 10537312397) (lf 819740902544556060) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405487) (lf 8043744288718243676218) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 138003608223814) (lf 7181492323) (lf 7181492323)) (node (lf 9060024331) (lf 828753596270444582) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4630618117) (lf 9328951368) (lf 1071978764487606342) (lf 4630618117)) (node (lf 31338833158153) (lf 112156897542184) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314784459) (lf 1008918473562914892) (lf 129207314784459) (lf 129207314784459)) (node (lf 2048220) (lf 882780298453483528) (lf 2048220) (lf 2048220))) (node (node (lf 647199) (lf 119858310889516) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 7084369478396991160372) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1130525561388253192) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195179) (lf 7231862348601457147924) (lf 3195179) (lf 3195179))) (node (node (lf 954862087519248516) (lf 13691240524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 864791190724673590) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130504672680280102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408215) (lf 8191327230915257237530) (lf 3408215) (lf 3408215))) (node (node (lf 12819095707) (lf 963856090620674076) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 918839885556187200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098570) (lf 630578719320277000) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1138760) (lf 8191264187117543702566) (lf 1138760) (lf 1138760)))) (node (node (node (lf 319495) (lf 1008926172627337306) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 8456536104) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 116556689080404) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 8781650052977196253192) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 12080627764) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 954862082686779444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 972894631594852500) (lf 1130485979774369812) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 128657491050586) (lf 32437673631771) (lf 32437673631771)) (node (lf 1405158271937314856) (lf 7896161326730020814902) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 53332690034775) (lf 1130522265135022122) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457381) (lf 7010591500505180471332) (lf 3457381) (lf 3457381))) (node (node (lf 123158188490896) (lf 864785690750451752) (lf 123158188490896) (lf 123158188490896)) (node (lf 46734412161093) (lf 1008911876358930496) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076833871) (lf 6789077433839769534472) (lf 61030076833871) (lf 61030076833871)) (node (lf 1032199) (lf 882802288686039088) (lf 1032199) (lf 1032199))))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 1071957873766481976) (lf 548875)) (node (lf 88253503491431971867082756) (lf 100060390408232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 1008923970718318664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 6494001586253917896712) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 117658213859356) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8633913990591875072044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1053962166686498906) (lf 14966972619) (lf 14966972619)) (node (lf 3195157) (lf 675616915288408076) (lf 3195157) (lf 3195157))) (node (node (lf 5570256915) (lf 12483084346) (lf 5570256915) (lf 5570256915)) (node (lf 1387137825643986964) (lf 8265105214304626065460) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101206) (lf 137998776270870) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3211591) (lf 6789149499130388987926) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 8633850931400998748188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 864793389882146874) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 138001460625470) (lf 1843297) (lf 1843297)) (node (lf 3424627) (lf 972867685371740196) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 100064887078966) (lf 107757508804676) (lf 1597579)) (node (lf 95668720124038) (lf 116553870278696) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979623499) (lf 128651317035080) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 7231952413996934955016) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 14630469672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 963864886713696300) (lf 4228243495) (lf 4228243495)) (node (lf 6107586579) (lf 1130488177992351752) (lf 6107586579) (lf 6107586579)) (node (lf 3490077) (lf 7231952416195958210572) (lf 3490077) (lf 3490077))) (node (node (lf 99516339626131) (lf 14630469704) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680279) (lf 837769591081353270) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1130494776941264932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178833) (lf 82468741365782) (lf 3178833) (lf 3178833))) (node (node (lf 1302559) (lf 8633941003393546321948) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 981886980193992762) (lf 105015911309487) (lf 105015911309487)) (node (lf 195719848542276) (lf 1130534361910591562) (lf 195719848542276) (lf 195719848542276)) (node (lf 1105960) (lf 7231979452087373643814) (lf 1105960) (lf 1105960)))) (node (node (node (lf 10000343173) (lf 963882479772155980) (lf 1071978764487606352) (lf 10000343173)) (node (lf 10920724719606218129416) (lf 1053958868151468072) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058123378647646346) (lf 112158642569292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 8264961099116549947444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531270608053633044) (lf 1130488178260787212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440941) (lf 8191093040436098662420) (lf 3440941) (lf 3440941))) (node (node (lf 10256777044238822162438) (lf 14227898452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 963870381587365942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (node (lf 3227993) (lf 7231871364596804927524) (lf 3227993) (lf 3227993))) (node (node (lf 14966841503) (lf 1008892085149630492) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 954868680964603968) (lf 106115624272048) (lf 106115624272048)) (node (lf 13355938164155175485482) (lf 6124985639985762959368) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 14228185172) (lf 8781650069469870669862) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1368199) (lf 119856096591962) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 7084360466799689891884) (lf 129205167038635) (lf 129205167038635)) (node (lf 990904631520952460) (lf 981902373222563926) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 98962757976116) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1130500273425743892) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522871) (lf 81369229738004) (lf 3522871) (lf 3522871))) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526453) (lf 963870384271835190) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 1130507971886301232) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408231) (lf 7969822192339821985828) (lf 3408231) (lf 3408231))) (node (node (lf 2886000675) (lf 1008900880973791272) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 105559962189888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503516619794991923246) (lf 675614716265152520) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235688476) (lf 972874282441424944) (lf 85771235688476) (lf 85771235688476))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864887586111532) (lf 999900278654894136) (lf 77978150488493595035746308)) (node (lf 98967590576290) (lf 100064014286888) (lf 98967590576290) (lf 98967590576290)) (node (lf 40136939708425) (lf 117656200593480) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 747672310303211528) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 10469818396) (lf 1155085) (lf 1155085)) (node (lf 96768634470564) (lf 963864884029227052) (lf 96768634470564) (lf 96768634470564)) (node (lf 53331750395977) (lf 1053965465221365856) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211543) (lf 7231817308207136849932) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 112163071557696) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 981883681659109428) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 1130494776270176282) (lf 48934106603593) (lf 48934106603593)) (node (lf 3342663) (lf 7969786155846221561878) (lf 3342663) (lf 3342663))) (node (node (lf 156132597514252) (lf 810733701544968220) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823350956087) (lf 102261427077178) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288977) (lf 138001863196740) (lf 6510288977) (lf 6510288977)) (node (lf 3252619) (lf 8191120071929467584550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 102263641915450) (lf 999906875724660804) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 6711476264) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 954875279644983372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023641) (lf 7969822176946659196936) (lf 2023641) (lf 2023641))) (node (node (lf 7527046286980775231620) (lf 15704342568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 981879285223211052) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1130500272620437512) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 76971183226892) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670533) (lf 15704342600) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 837769592960401462) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 1130507971080994852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342673) (lf 6789149501329412243482) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 918820092736274460) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327646) (lf 1053944574500454458) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 195719848296484) (lf 1130534362850115672) (lf 195719848296484) (lf 195719848296484)) (node (lf 12080701492) (lf 8191210143922015158310) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 11074117765) (lf 112159515197516) (lf 11074117765) (lf 11074117765)) (node (lf 32438613270563) (lf 1008926169741606952) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921869) (lf 963886876946251860) (lf 44535388921869) (lf 44535388921869)) (node (lf 794689) (lf 999873890375745544) (lf 794689) (lf 794689))) (node (node (lf 1302667) (lf 112162266251316) (lf 1302667) (lf 1302667)) (node (lf 11215908654132547092496) (lf 7084387492795500675124) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307530389) (lf 1130500272888872972) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211569) (lf 7969741118750436147220) (lf 3211569) (lf 3211569))) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 100062403821622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (node (lf 3490139) (lf 8781397866791225835556) (lf 3490139) (lf 3490139))) (node (node (lf 12953297041) (lf 85768752889884) (lf 12953297041) (lf 12953297041)) (node (lf 5033746499) (lf 963875880085143616) (lf 5033746499) (lf 5033746499)) (node (lf 129207851638955) (lf 7231790284410349322248) (lf 129207851638955) (lf 129207851638955)) (node (lf 14630871130) (lf 8191183124523274141738) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 79791760605864921497911300) (lf 123154631475296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 8043591158634331406380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120960037978252) (lf 1008923971121053782) (lf 120960037978252) (lf 120960037978252)) (node (lf 3326217) (lf 7010429357724455305228) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 123157516910646) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 7822338320538517733428) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 137998642053140) (lf 65427317907527) (lf 65427317907527)) (node (lf 3391803) (lf 972858889278717972) (lf 3391803) (lf 3391803))) (node (node (lf 85232590957989897477251082) (lf 15704342630) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 1008906378800791606) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 1130525564072607792) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359083) (lf 855774093852000292) (lf 3359083) (lf 3359083))) (node (node (lf 15235063971) (lf 819754091852234792) (lf 15235063971) (lf 15235063971)) (node (lf 116561924366530) (lf 105561572819008) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040943823) (lf 7010456377123196321800) (lf 16040943823) (lf 16040943823)) (node (lf 94560953106439) (lf 7453340390867895566392) (lf 94560953106439) (lf 94560953106439))))) (node (node (node (node (lf 1335429) (lf 864790093830291508) (lf 882809985938522174) (lf 1335429)) (node (lf 98967590576260) (lf 981886979388424232) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933703852101) (lf 123152013983816) (lf 48933703852101) (lf 48933703852101)) (node (lf 1728691) (lf 765686708141637640) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 12080021544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 1053965466563592288) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3326231) (lf 6789149493632830849036) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 8634085131775761973300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1549291054346977352) (lf 1130507970409906202) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195211) (lf 828744800177422358) (lf 3195211) (lf 3195211))) (node (node (lf 10537361549) (lf 819740898920677404) (lf 10537361549) (lf 10537361549)) (node (lf 96114251527134608856825886) (lf 918836585410691130) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958095064) (lf 1130534361507938372) (lf 123709958095064) (lf 123709958095064)) (node (lf 3416479) (lf 7010591501604692099110) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 112159514787912) (lf 122052099571782) (lf 2483101701)) (node (lf 26940786663433) (lf 954875276826345512) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 981896875798642764) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056427) (lf 855758700689211400) (lf 2056427) (lf 2056427))) (node (node (lf 253963) (lf 105564659515436) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 1053936877919043628) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 137997836664840) (lf 14698569923) (lf 14698569923)) (node (lf 3326247) (lf 6125057704176870785044) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 119860458373196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1130525563267301412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473749) (lf 828746999200677914) (lf 3473749) (lf 3473749))) (node (node (lf 1302679) (lf 8043735265026314502172) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 963875879145504832) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 6272523563778688778248) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 12483354682) (lf 8191237165519779430438) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 13221798021) (lf 116557561495636) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 123152013983784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 8634085149367948017748) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3219847) (lf 999873890375827464) (lf 3219847) (lf 3219847))) (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 864790091347263540) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 137998105182220) (lf 119311307415701) (lf 119311307415701)) (node (lf 3424565) (lf 7231952420594004721684) (lf 3424565) (lf 3424565))) (node (node (lf 963870385950048390) (lf 128657222615126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 8265060179407863906358) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 1130511270018580522) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795))) (node (node (lf 123155906789520) (lf 1053928083168247836) (lf 123155906789520) (lf 123155906789520)) (node (lf 14161633475) (lf 981890278594658368) (lf 14161633475) (lf 14161633475)) (node (lf 1126029114627145898) (lf 8191020976244990836744) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 1106022) (lf 7231952435987167510576) (lf 1106022) (lf 1106022)))) (node (node (node (lf 79174032212100) (lf 94568469331996) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131685) (lf 810742499382820908) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 117656200724566) (lf 6376005711) (lf 6376005711)) (node (lf 3326221) (lf 666609716033650700) (lf 3326221) (lf 3326221))) (node (node (lf 1187977) (lf 12214845494) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 918833288486420532) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1130494776001740822) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277119) (lf 6125057705276382412822) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 810733698323644444) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 1053942375477198902) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099727) (lf 138001057890360) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506539) (lf 882795692287361060) (lf 3506539) (lf 3506539))) (node (node (lf 12013887651) (lf 981883680853491752) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 112156897542216) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1949872) (lf 6272631650169745866760) (lf 1949872) (lf 1949872)) (node (lf 9060286504) (lf 882806686732550200) (lf 9060286504) (lf 9060286504)))))) (node (node (node (node (node (lf 548869) (lf 6845431819) (lf 101160439038008) (lf 548869)) (node (lf 55528357437477) (lf 98964502642728) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 1053958868151468104) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 738665111048454152) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 10469572636) (lf 221195) (lf 221195)) (node (lf 1351104630041640972) (lf 7527109346167288709164) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 119853613351002) (lf 6375989319) (lf 6375989319)) (node (lf 3293455) (lf 6124994649384040972300) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 8634031088580233429044) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962176150) (lf 1130511268676403222) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195205) (lf 738672806958759958) (lf 3195205) (lf 3195205))) (node (node (lf 6862900449933387776138) (lf 7527046286976412385308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 7896071256936496496698) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708908190) (lf 1130511271360757822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3482023) (lf 972867685371658276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 963870385144250422) (lf 972881979022901310) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1008911876090232872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460469257547055112) (lf 8456536136) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8523800631) (lf 792708306576998408) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552868493) (lf 13690830888) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1130480481410842632) (lf 5704933395) (lf 5704933395)) (node (lf 3326235) (lf 765688907835981836) (lf 3326235) (lf 3326235))) (node (node (lf 10182836931262867980292) (lf 13690830920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638441930775) (lf 1053941275965571124) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866687700) (lf 1130522264061280282) (lf 123159866687700) (lf 123159866687700)) (node (lf 3457357) (lf 7969849206241004863510) (lf 3457357) (lf 3457357))) (node (node (lf 14832345237) (lf 7527136358968959959068) (lf 14832345237) (lf 14832345237)) (node (lf 106115691405471) (lf 963872581550260282) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 138004682096710) (lf 15772442819) (lf 15772442819)) (node (lf 100064618266635) (lf 7969822193439333613606) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 2483200005) (lf 9060532296) (lf 999910174259544138) (lf 2483200005)) (node (lf 31339370061833) (lf 963886874261880872) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043708269824413548682) (lf 8634085144969901506636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735135) (lf 7453367386077380771848) (lf 8523735135) (lf 8523735135))) (node (node (lf 647215) (lf 11543543852) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 819754093060210740) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1130534357481406472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244331) (lf 738671707447132180) (lf 3244331) (lf 3244331))) (node (node (lf 1237015) (lf 117661971955796) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 864791190858891318) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 1130507971215212582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424599) (lf 6494001601647080685604) (lf 3424599) (lf 3424599))) (node (node (lf 14966579355) (lf 981870487385358364) (lf 14966579355) (lf 14966579355)) (node (lf 12953575609) (lf 7896161332227578953792) (lf 12953575609) (lf 12953575609)) (node (lf 1630363545429098538) (lf 7453115184498247565320) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 13691314252) (lf 972868784883367974) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 581639) (lf 119853613269003) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 128651317035048) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 1053958868151615572) (lf 121509793849485) (lf 121509793849485)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 102266795671606) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 963869282075738164) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1130488178797658132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3408183) (lf 882786896194338836) (lf 3408183) (lf 3408183))) (node (node (lf 50029725442067) (lf 14630764634) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719541) (lf 8634031089679745056822) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701915) (lf 1130525563669954602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506533) (lf 7231952429390097743908) (lf 3506533) (lf 3506533))) (node (node (lf 1335331) (lf 94562832187432) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1008911876493148224) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076833839) (lf 7010438362724686807048) (lf 61030076833839) (lf 61030076833839)) (node (lf 1106046) (lf 882802289357127728) (lf 1106046) (lf 1106046))))) (node (node (node (node (lf 286739) (lf 94567328710700) (lf 909828285167910968) (lf 286739)) (node (lf 99517413499043) (lf 918834384642424872) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 117654455763016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 6789149491433807593480) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 119855223980122) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 8191029985643268849676) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112755220) (lf 963869284760207412) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108007568553951382) (lf 1130525562327777302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539877081226) (lf 774704906270769180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 864793391492759610) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1130522266477199422) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473779) (lf 8191327236412815376420) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 100064887291958) (lf 972885277557702724) (lf 1335443)) (node (lf 100066766635142) (lf 117653516124200) (lf 100066766635142) (lf 100066766635142)) (node (lf 58829979639883) (lf 8265096220299510841420) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023639) (lf 828737102924939272) (lf 2023639) (lf 2023639))) (node (node (lf 7526974222789667537028) (lf 15033172008) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1130493675550572552) (lf 14430150867) (lf 14430150867)) (node (lf 3522845) (lf 828739302619283468) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670547) (lf 15033172040) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 7822257256844736544822) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1130496975964553252) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211601) (lf 972859988790263830) (lf 3211601) (lf 3211601))) (node (node (lf 2080595991) (lf 864776898818342940) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 8634058113476532584506) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542244) (lf 138003205521488) (lf 195719848542244) (lf 195719848542244)) (node (lf 327691) (lf 7453340380972290916390) (lf 327691) (lf 327691)))) (node (node (node (lf 11074084997) (lf 1008918476045942860) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 116556688949288) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 112158642585676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 14093884494345342271550) (lf 909801896486158344) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 819754094939258932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531272257522401300) (lf 1130493675819008012) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3457325) (lf 6494001592850987663380) (lf 3457325) (lf 3457325))) (node (node (lf 10256777044239291965446) (lf 14227914836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 981884780365283382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 137999850012710) (lf 14832853205) (lf 14832853205)) (node (lf 3359067) (lf 747687702794911780) (lf 3359067) (lf 3359067))) (node (node (lf 12953313437) (lf 1008892085283848220) (lf 12953313437) (lf 12953313437)) (node (lf 1597507) (lf 8634031095177303195712) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 6493920521460625080328) (lf 131407411962059) (lf 131407411962059)) (node (lf 14228217940) (lf 7969786166841337839658) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1122313) (lf 123154362826848) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 810742495758942252) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713499443340) (lf 8634058128869695373398) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227913) (lf 6272559594774731063308) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 98962892193844) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1130507970007253012) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178809) (lf 972858889278636052) (lf 3178809) (lf 3178809))) (node (node (lf 50031738707987) (lf 15033417824) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565532897460) (lf 8265123229802647207990) (lf 105565532897460) (lf 105565532897460)) (node (lf 69825364451359) (lf 138000521019440) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424615) (lf 8191183121224739258404) (lf 3424615) (lf 3424615))) (node (node (lf 11208532131) (lf 94564845453352) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1053947873035321408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584176538449985582) (lf 7969669054559328321544) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 954848892238331932) (lf 972874282441506864) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1106053) (lf 1008900883859898412) (lf 1071957873766563896) (lf 1106053)) (node (lf 94569074278532) (lf 864793387331960872) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1008926169741606984) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 7969741112153366380552) (lf 2056371) (lf 2056371))) (node (node (lf 42334217707533) (lf 128653330300956) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768634470540) (lf 1053936877918814252) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553310987325458780586000) (lf 123153758847072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227927) (lf 8191048000041778364428) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 116561118134336) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 981883683269722164) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1130496975293464602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457353) (lf 7231952421693516349462) (lf 3457353) (lf 3457353))) (node (node (lf 1279038238836817932) (lf 8633886960198017777692) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 1053944574500208698) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321437) (lf 138001863278660) (lf 15101321437) (lf 15101321437)) (node (lf 3449251) (lf 6789194543922755797030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 1053944576715079738) (lf 111056043720774) (lf 1089541)) (node (lf 31338833174565) (lf 6845693992) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385855918090) (lf 8043744298613848326220) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023609) (lf 8191183105831576469512) (lf 2023609) (lf 2023609))) (node (node (lf 139275) (lf 1032232) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 1008900881242652716) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1130504670667014152) (lf 14698602707) (lf 14698602707)) (node (lf 3227943) (lf 972854491232124940) (lf 3227943) (lf 3227943))) (node (node (lf 117110136348821) (lf 1032264) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 837769593094619190) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350171) (lf 137999715713060) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375445) (lf 7969741122048971030554) (lf 3375445) (lf 3375445))) (node (node (lf 6375596055) (lf 8633995046589074866204) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299262110) (lf 102263037935674) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231)) (node (lf 12080734260) (lf 882796791127900198) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 13221601413) (lf 963886877550231636) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 119853613269032) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 981901275455766612) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 1071931485487415304) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 116560312827956) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 7527136372163099492404) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 6494019607249497178132) (lf 3244337) (lf 3244337))) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 1053942375476953142) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (node (lf 3277151) (lf 7231889378995314442276) (lf 3277151) (lf 3277151))) (node (node (lf 15101075613) (lf 1053928081826021404) (lf 15101075613) (lf 15101075613)) (node (lf 13624713411) (lf 8634040102376557953088) (lf 13624713411) (lf 13624713411)) (node (lf 1126030764498763978) (lf 666607516339306504) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 15033491552) (lf 7969849217236121141290) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 9740205152083120300038) (lf 8456552459) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913990596238000266) (lf 8264952087519248678956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 8634085150467459645526) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 7231790286609372577804) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 12214632502) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8265060178308352278580) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1130534358286712852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440955) (lf 8191327227616722354196) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957988797898440714) (lf 1032294) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32439015923739) (lf 8634085132875273601078) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195735) (lf 1130534360165761072) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391851) (lf 7969849213937586257956) (lf 3391851) (lf 3391851))) (node (node (lf 11476983971) (lf 864790088797028392) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 1053947874377547840) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943791) (lf 693629114103578632) (lf 16040943791) (lf 16040943791)) (node (lf 94567328481320) (lf 855785089639366712) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1597573) (lf 98965375451188) (lf 7969876249829001691198) (lf 1597573)) (node (lf 1368103) (lf 1053944574500093992) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 123152148201544) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126035161941164210) (lf 8781415865796572561416) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81000833945388945089052676) (lf 12214255656) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 918828890439909420) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632368042000) (lf 128649974825060) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3162395) (lf 7231871351402665394188) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 12885721152) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 1008905281033994292) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 1130511268944838682) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244363) (lf 7969822184643240591382) (lf 3244363) (lf 3244363))) (node (node (lf 14832345243) (lf 7896026204447548293148) (lf 14832345243) (lf 14832345243)) (node (lf 96114251527134608588390430) (lf 8633995063081749282874) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 138002265882694) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 7231952430489609371686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 116557561364552) (lf 130849266335814) (lf 4630585349)) (node (lf 31338833174537) (lf 963882476215304232) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 8634058123372137234508) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056411) (lf 855758701360300040) (lf 2056411) (lf 2056411))) (node (node (lf 385035) (lf 11543314476) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 94566456524844) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1130514566271811592) (lf 14698569875) (lf 14698569875)) (node (lf 3408169) (lf 6272631656766815633428) (lf 3408169) (lf 3408169))) (node (node (lf 954862087519248530) (lf 123158993305676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669479) (lf 7896071254737473241142) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 1130534359360454692) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490133) (lf 8191183115727181119514) (lf 3490133) (lf 3490133))) (node (node (lf 1564831) (lf 8265096193911231774748) (lf 1564831) (lf 1564831)) (node (lf 35738356228145) (lf 105559961960512) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925227) (lf 6493884492663606050824) (lf 1925227) (lf 1925227)) (node (lf 12483387450) (lf 91264834388006) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1105927) (lf 1008923973335646294) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 123152148201512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 1008922873220038740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227907) (lf 1071931485487497224) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 12080414772) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8633941016587685855284) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1130522263121756172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473717) (lf 828743699994705940) (lf 3473717) (lf 3473717))) (node (node (lf 963870386419851398) (lf 14362329174) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953542185) (lf 918834386387435574) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 138000118366250) (lf 14832738461) (lf 14832738461)) (node (lf 3375461) (lf 7231916400593078714404) (lf 3375461) (lf 3375461))) (node (node (lf 123158188507292) (lf 810742494416699432) (lf 123158188507292) (lf 123158188507292)) (node (lf 15235375299) (lf 981890278728876096) (lf 15235375299) (lf 15235375299)) (node (lf 9224444022773874507946) (lf 6051207670890045292552) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 1138790) (lf 828759093828583472) (lf 1138790) (lf 1138790)))) (node (node (node (lf 9664798854) (lf 98966515908636) (lf 9664798854) (lf 9664798854)) (node (lf 26941055131661) (lf 819749695013699628) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1008926170010091610) (lf 7449747535) (lf 7449747535)) (node (lf 3162383) (lf 7969660049559096819724) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 105565599039546) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1130496975025029142) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887))) (node (node (lf 120407060603027) (lf 819740897712603164) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 100064014680118) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 1130514569493037112) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539307) (lf 7969876235535350530084) (lf 3539307) (lf 3539307))) (node (node (lf 15235113123) (lf 1008905279020367912) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366468) (lf 112157031759944) (lf 116561924366468) (lf 116561924366468)) (node (lf 974931) (lf 6493992579054663139336) (lf 974931) (lf 974931)) (node (lf 9328721960) (lf 882806687403638840) (lf 9328721960) (lf 9328721960)))))))
set_option maxRecDepth 524288 in
private def p35251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443405d80c3035a444c6bb8295057a0eec1db912d86460ef4890510da21a444c6bb512b998e012c830510d99ee34fc6aa81e9223a02340bb827b0c8218f41638295057a09e401790f71a56021c895910d224d44ae32082bd0c7a44740468279004a202c23b90cf01ce07346db51278542019432080c921b21a0c1de866107661adc191822299ef06fc67b512384560c8c0a450f9a1f21aca869d0d31b6543360d781489b0b0b041a84cf7a19a0c8c88e8177052235dc8918cc701e201841478d69053e202c3208d85076e076c16081a51aaa33dc11e90dd00761acc32c866b00e1361688e91291a5643341918177052235dc8918cc701e201841478d69053e0224046880b04f60ef41d483c71b0a441c123912701ce196423b86b321b243740d78d55068a3442894c19d2215449e12380f100c219ac36982cd077a076c0d29126a19b44740bb82911aee448c66380f100c20a3c6b4829f04f619041d990cd07760ef41e382c11b0a355412381ed059a1b4c36b86590cc21acc3378223065234440ac810f224f33dc892c03b00e1448e88e805500d2202c03c5121859a4224111511f8f321aca88ec1772237444c870510f8f361a82870c6410c7a0a5c14d8091057a1972405c1770c8218f406580cf01a20edc16e80f9052e0a6c32ec1f104f105de8778d691016444c6bb827f19c603e48778d69222635dc405827f19c6023413e8d3f00aa02b40ce8d2b0322202c8778d69222635dc13f8ce3011a09f469f8055015a069467b80b1053e06fc0448107221e05dc6888063035e43840a486950d2e197433086a10d0605cc064850d222f36b46dac4791b6505de887880b21de35a48898d7704fe338c046827d1a7e015405680b108a20a7c0df808902ee14346d6852b1b6e36cc88b84eb0a0236d46d3847907aa105c03384090e16446632c872d0931445e0df86410c7e162c2c080e503ae0eda286c4510c7e11946d38d9d1b66019c23d83d10822198c6db848d0b0e162c2c684eb0a1944563cc870a8cc711ec03381b3019219fc34186590cc21cb438784970aca10220bbcd7704fe338c0bb8dad08ca369c6ce8db30822198a390c79b0d01198e31f892c82ef35dc13f8ce3034a33dc0838451011218fc31e8db308f2445439086630d4a05dc12c8964a22b0224320863f086e0964483510fa21e444e0df8641056e44461e483b6a21f35dc886c0f51b6543860df90e11b0a1904191832907760b046aa50eba1d61a1a885c6410c7e4426047818aa20f185c305806b00da0d4486650e1a1c2037488250e1a1c2441632081bf078e0eda881c0f700f143de0e290bca1c3190487b90e0a203043c0ac50ff8d321e0435c50fd829201c487dc69321f31e6433550f78672355440590ef1ad2190431e80d1056e35dc13e827f1a7e338c02a8079198e08f44508259116943d63cd868c901719040df90f721f2202c1b390cd21ea0eea405d0f721f20f146bb81bf1136231c32082151a7e082411a880b1aaa43d419c83baa1f343dc44d8d8521f2085469f8241079235da87ccd851136185c18c831b00b2085c0f78d55047608fc663807d1aed43d644d80d121e943de0df8641076e226c06880dd21eb0b0415b8d551aee08f411a8cc71a7e43ce0278078a1e31e7c3c450ef8c8218f410ec091043941de0499076a1db1a6c0f690eb844643a633286baa1cf012c03c47778f3a1dda872c33b02b1438e35d80c90cca1a1a86dc6410c7e436a10ec2bd04e9085610a801d043943861e383b2a1bf023c86d50dd83da088a86dc117031d436616690d781921b4c86ac7990cfd434e07a82cd0da6196433f80c908f6369a868c0530159433e2438da6a19b190406d80dd0775432e06790c981a20eea863c06d058243160f7822aa18713740a050c180da0b0485fc1ef045942f6320863f076b023c0c743b3876a03841d946ed81c60eda334c6690dd91e363c686f2a177148431d50b983f207ec30f44f98c52101427c50b785de0c6a85ac1cd076e03942c450b38c620dac31d50b1a0f600d2857c055042d1b963cf86e48f1b1e7c36d474f8f1a182239dc7970e751aa63a7879f0d5142b639b90ab8f3e1d3a854c10105c9429e30487510f2e1e323a1c79f0e854296320838707120bf413946dd8f2e1b72171c2e305b6039a851c02f006216aa850c2bd04e1427e15d8272895b129425683ed002a1c143cc8656a13b145484dc4a3099142660f981f10715425e1c3838b012207c415e8272a127155484950958aae424e0ef81dd037e0f32848c315022604ea847c10f0275423609d802f0431422e16790898d661e64369438b8c820e2a37cc7990df1421e06980e303b9421607e807aa1071e0434c508185e20c6283fc1c10b0d41f606c80df006941ee0f981f50c3d41e6049863d198a41de246844ea0eb18bc2c0507381fa06f40ed50718922039a837c55708e141b60e08582a0d711e424d506981fa419e0de81dca0cb03f48305063821e04f20f2c55708e9077e0f280cf03bd01f603480ff00f94186034807c8a1b102424b870b0f321cb2283c50d0c1e141a82fccbf0a5633122c2c1c103ba165c32245818b0a038c2c0505d8c2a416e2af8644a0b307dc13847618f3a1d8282bc5570c89415608f8188a0a712cc25a8034a0a307dc15d8232a09f1594254852e884b145c24a84050849) (ReplayFast.packedGroup 6 0x444c68c47e18fc218f44bc86531245243e31e864112f2243c49191ff872646ba8fcc979121e0e4c491510783ee0aec13c47e18dd20dac3f0489791c6254409288968fc31ba4091910723da18f468d91f9060e1f846898661195a08fc1238d151a320ad485f51f98c7a238a883c61706ce0c6a86acd0f0c9a3442862c2b504551b0636f87870d8123ee06490d500e51ba637b86e90c7a23ec1cc8978993f0ad486246f78c8218f448746e98c7a1904487863d11f647e4374863d12451ba637491ed0c7e185c3208c9f220e34746bc808f03761bdc0c781110635441e3209113037e0eec16091f7220e34628fbc1bf2226185c8ec90f722520c6c017801b21c2084a64fc641193e0f148fb83bb23fb0b142fe51f7993e07140e481cd23ee34a264fc36d0dd247b468e8c9f079635b264fc08f0c7e18f432082c70376063c0c59129005e008c00d81d5042601e414b8cb904f208f415d8d468dd347e430b86e9063218f41b689228dd31ba437bd1ed0c7a0d6c47146f38ca22c72374d1fd0c4e0bb48f691ff06f61bcc37b879f0f2e1b6c374830906660824110863d193d47fe8fe862705da47b431e837b0dee1e5c374833304422c9a8fec63d12f147ee32a8c9ca3ef158c31f860b0c7a18544bc89650ace15b44b691f712b947e631e865312f147de2918508a3eb1a1c06451f39a3a436c68251f199f247646724d039a06436c68d47398f3a1ce28f7c2eb061547b631e88b4a3d703fc8a951e984f2356a8bbc0650c7a190486e822322ee345a8f3c2eb0611478e047863d0c82478a8f2c1c50775478e13b8275005e038485e51d5849e0f2c89491a719aa0a04698515b837644a286dc1c321b50686047863f0c8200e401d8cd719de04440d0818ca21b03e4868468d8d1a1e6c33649e99a2e170469147f5a28a47544f487f5221a351411a823d1a66198465b510d847609041238d2d0cc232c2883cd150476346a82fd05f19591fd687781bf0c16185c1628641077647544f4835121b644d48f083b7077a18fc31e89f313c627ac3fa85f908ee123c248856f21b203d46d88da90a5634922b7c16d0ade34a24f4c641058a06fc1dd91d5220e43bc31f860b0c7a18541a285f9045a11dc248802f03de143c87b9135227e44344f989eb13d227bc2b68da5080a279a886c64107760d1416383b7077a456c886806323c609046ac8d81053e03d416851e39a5e333c69d829f01de0b428f0c29f054235028b2c4910b0d44ae0318d671abe45940db912aa3bf0f5400a51dd890e352a8edc64103920cec1dd518981ee46228ecc11121ed439603581c921c9455e31e91570bf1475e162863d03da449c23b85f8a3ab45141629104a35f0bac8d75145858e17f22f5d14500ca1a1435c80c90bd608a28e0c25f2373032439086c48d871e6436151a7a382469c6694661809e419232cc065054a032434186610d6e19fc32c86d32371474e04882bd0c8218f413a827904f6079c89351b98c8246e486e51d183da16dc11451cf80ca437411385b71abd473606491cba29243728e4c7950d6d471e0a48cfea38b03c40768ca6a38708d411e8caea3830a0c13f8d2ea37f1e5433751bd80ca08f489251bb8b8235328dcc32307660ef416951b788fe353a8dac0630192452c0a851b38c7e13ac27b858b1aa546c607a80c8a35f0c243c6837aa35b1e7c37951ab87ae11d28d4c0e30775469e13e8ccea34b190430b860b037e44141a883baa34735342db8d9ea3431e6c33c519fa1ae0b3a8cec32321b9466e68a85b71a4146662d790f18c1243c43af51978c8e32428cac0550159464e3cd86c4a293452435b519180ca45d2845cd4d197e45d4078908aa31f032404f918d8cfe1e6433b518b80ae02c28c4c08d009602b28c3c643009601340d551858072199403a82250cd6004c32c870b081544ee24284891b3d199e38a80c90cce1a22332c6b30d761964332866b0e2644ea8c1c66123031a0c064517f819219fc34186590cc219ac387913ba27601d28bec7950e1d45ee1478274a2f301940338d4aa2ef079c13c517583da08928b9c1a503b545c61ea84f7081d45be0178278a2db0194320863d044643740f38d5722d70af413c51698b820f542958438a1b7023c86d5139811209fc0769138a2cf018c8a351658206042487b8d16a2c704248a3516181fa43ca8afc06301e2091c064867f0d061964330866b0d2e457603880030291456e681806d2282090407e90f319f5456633086970291455e23b82d0a2ab027416686790f361b528a9c04d00f145460318148a29f01348325147a28e03228a6c7950d2d452e34b91498f2a1a0a8a3c685228b420c0a442d181921a1c16891438cca1b628a0cd03048e32aa89fd13d1a5206dc67c513d835e06cc687513b800e102a89cc2a521b2018c0338d08a26f17046855135810e022468b511d81ea03c466050d1811a069486846ef8dde1a4e3cc8692a21b0b0432083bb06724474025910ca26701b403c513180e244be06490d5a1aa19aa895c4f702a11a963c086a4a23b0b04036864107760ce407c8079221b33dc6988d33048e32ba67bccf7196a09146b54cf78486090465b480b860e22720bbc6410c7a05dc88e808d19ee202c1609113052a07dc13c480b99ee34fc88e880b1aaa443411c912aa21b33dc69f8d5503d201940bb827b0c82)) (q (ReplayFast.packedGroup 6 0xab419781d101e248e44108087037606b407080d5171e266c326848b246d266e31e864121a6487413d827490430ab40dd81ad01c2035492491770d661adc3cc87950da61bec1cf864d1a5617ec68c80f105a5074619782ad037606b40718061047e08f411c81d12492346c68c8d130796483c9038821244a345a0e8c239047a08fc19781c103a2493c6c183cb1ae907460708b8f06ea197469983cb16822d240b48567133607445a14d339ab2483c699479d85a2051c0dd80e10382494c92b8d1d010e1e7411f823d047235e46b683cb23551e760dd92571a3a0b440a386170c160d5407081c124a6470492a83291af244e43ce92391b251e760dd8d1d010e47a40a381ad01c2018431f863d055e122c8ca922b24b2089435d87590d0e1c4c064879d01d6362c66b852b24322f842e08d5aa32b0abc03080f1246944e60dd8d1d010e06b406780e101aa018431e8641039e0f2c91580f1054248e46c9848b21b209ec13a8d5b227209f466b91951a69477684482d2a383051c0dd80e123ba07048e091a51a39470604391dd077a0b440a380e124a6496c11e8239234a46ae0d680cf01c201848f48d6d1a6a0b9490792050bf646ac13d8d5b19ae364c15380eb0916470292dc0e1028e477492982d101c60354321863f0c2e182c31e864124ae0d5492a925b05420a9c9158d5b04f248640198cd7089e36342388d8b08aa14ac520525ba3d2021c0d680e301c2018431e8d8d01e611f406486830f2a1adc11285f91b2649662db8d888f3b038c06a863f0c7a113c6c483cf09ee121c207478b8f3a1e2c3045255a3d206b4030925924aa088a92cc0e301c20354321863f0c7a190415082a71ada356c13c92190066335c2278d8d08e2362c22a8a0ea4af051c07091a4a4ab1aec3ac869b23a9494e8d28d90a3bb0b440a386170c160e3c1aa91dca4a30e4c504524f810e0ab40d680cf01c2018411e82391aea34f4172920f240a17ec13d8d6719c236dc6d881ed06ea03ac23f91b904b949360f6837504f60972925c58d093949260e08d28a3bb0cbc5c7839311f92e3e32088e685a3051c0dd80e301c2035431f86170c1618f432086151a2a46940e083551a8e354c1688b330a5635342278d4b0a1e00cc27b82791a820dd4598839517512cce31f864116660e441ca8bb085a307046a991dd01c2051c8d28d470c2e182c1aa81bb1a2a021c0d680e301aa018431f863d0c822e3c6a0827904ea00cc13d844f1a9a14ac5a082df1a8603c415182d0968318fc3208b4117c60e645c44b8f8382354c0708147234a351c0dd8d150c7e182c320861506ea49245c78b890ada143c5c35249837634540708147234a351c1ba82a90382354c8ee86170c160d5432081cf2492350c1e58d45064e239a924c1bb1a2a021c0d680cf01aa018407882d104f609fc13e8cd1232a34b2923c061047200f40385245a37e1b5a897d12f00ed47a607080d50c7a19040f381ed23d1490e275858d0b0149066b4920f1a7d48fe154829f1ad948f61588d68a4771054205523981c603848aec63d0bf143f603091490eb21aec111800f000a43f28a4c0610ce61a6c8ae50cf8916433a5b9d149044d2cce31f864116e60e4c599523781920e7c34287810df946ae9078d5b01c6038406a86430c7e18f490285fb1b2617046c5844b2356113a91ac0c90cfe1e6436982d2a4670ef4918c27b05c948be90c8ccaa45b121c684522b9ada0cbc68052298c820adc8f25227a29a1a8a390c01501921c8432d46c98eb21b2232ec63d0c8234c46ab80910cb94896912839b073e0dd432685fb1a55489631e86ff0eb21a1c064848b219e0ae42fc521da43a34aa907c1f1241d488e3cc872d093948863878408a43f01ac0e5850102b548761ba8d68a43707c414b47158e021c5290cc08d0c7a19041468274a31b463406452178d02032290ac68d024d484e6ab83751ad948460488ce6a41f18f43208091051609da906c06101d6027403991eda37e19ea8eac109029133de1ba825c993f159464b4a918c822a4256fc06d193d2a460e282b7076d243e044825c8317062c48786e90fc233dc86d808f0c2e182c0dd90bd2252008c88d835519ce0a5c15a822c921f062c3f0808f037642f4894802f23f1062e56f8a910fc2436c37491ed0c2e182c0c5834f1a66444c1238d3083172a4456f83570c2e1f84047863f0c8206ec0c5819b063e478c697863d11c6232c8ea890e95bf1f8404786e90c7e185c3208adf19ee084c0dd818b033643de1b4831a99ef436c30b860b005e07bc87b835495bf023c31f8641003606ec0c74a91a3da08043f090db011e1ba4037863f0c2e18f432081bb031642f4894819b005e0c7c67b8adf040a47e4561865306d62a428fcc63d0c820a6c14c9107856609e256fc6e90c7a2cac1b5865315bd33de30b860b069e444c67b4ce78c7a190488346f58f3a1bd23f0c7e119ce47e48a78caca3f347e468c91ed0486344c3f08ce700b208f468a81ef048e346c18b8218a3f31f8467391f923d701a48f551f9995a444c8fc86e90c2e182c906836b069d48368fc920f056a4832907d1f900d61ba48f6920d067a346c12290bf1a25483637486170c16482e1b5834ca3f3444c8fc52098e6a1c0433e51f99a3a18f432091f8a40f03cc692520581f60a441725203811a03ec1489194a403) (ReplayFast.packedGroup 6 0x360c11f81d1058a19041dd832300c2190c31f863d1b6203cc8e6927b1b5547366d8808708f249f46b382a7239949f66d88479010e474c93bd1131ae9477e043863d0c820dd46b3809119ce0afc93982791aa636ac0f381f1055a34f401e8db100c203cc23c80c90d021e6c32d91df1b49449e035927124ee362416281d10a5605b404386430c7e18f489390eb24f7024c247844b089e49e607383d701f211d2875cda908fa43aa893d27700d649c4295816d224e357c23e92731b5149de0b6852b00d649c42439127010e18fc31e90eb0126123c225844f08a20f3c93b829d058a49b46c652778c7a021c0b6852b090e43ac049863f091e112c321844f07ae11d403581d124e943ae0e880610c82362c6d482c523b603cc1dd8d7f06460d146a682a703da08fc87580c8a24f01ac0e886430c7e18f48938093091e112c939844f1ab60f5c162847524eb03e40735127810e074431e86411ac2362c6d48091057a339c13a83b723b603cc13c8d4d04f635fc0f3823f224e0b7c6b852718a560dd49388d5f1b3e49ce32080910c7a0afc13c80330c7e123c227527186ea05b4935c4870a56021c0e886430c7e18f49348093091e112c227845100660f3c1eb847524d603e493680e724df0afc6b1526980c218f43208d611b52024467382bf01e649a2936c0870cc703cc20c8662a4d718f4320829d0546039c13c80fb1aad49a613c84191a9a07c41568d392467032411c803d217f1a0c8df807483a306ec85f80f303a234928e0d2111ac507460e890bf01e636828d5cdb709ee34428b4c6150c16143c31f8d5b19fe359c6b484f70c9a31c20e8d2390c2a070430581bd0a1e06fc85f80f303a248446b18d0d1b1a0dd46d98db10c8246aa85fc1bb217e348485f81bb03a2484489a81ad00c247040de81bf038248cc8b480c90d021e6c3508d091abe3624084926786ea05e2932c47f1b411a2634480c8a38342fc0dd81d1242244d40d680e301c2036c06a8061037e07046c4923322d2032434287810dfa48e48e052638c9a49661d0832304612ee61ba863d0c822ee2924cd0f0a56342a8e0d2111abe0dd431f863d1b4e3694295864d1b3e0e842278323238148ce91982a91b1148ce9088d5ea45f1e5432f5195a47a46528b4cda508fa3682876c64d0c82244285fd25922d242fc91c81d1242218fc305863d0c2a06fc0e092251ab6364c8768d050a1e13dc6c585c10a5631ba8cacd5b0556364a8b4d0bf245e48e40dd81d1242244d40d68061028e07248ca8d5b1b260aac06486810f361c7487691691b1543b60e880e301c2036c06a863f0c7a48ea86ac4f7029542fe9179239037607449089135035a038406d8061247a032434086830d0a1e6c3ca87810d421b14387875724b206f40e0857521da43540b89263001e041c084825d19ca09ec85f910d19f60a0466550d5838206f40e892110376038c06a80610c7e18f490e83752492358c67f8d671ac2106427b844f079e10222bad1350c7e19042ba8bb102f2042486a4575a43a0dd467f8d670c9a13dc2ba50eda4b205a406d80e1019e06b40e881bb242244d4876922f247248f40de81c12466498e30a860b0a1e19046b48cff2356359a92cd23903a2038c07080db01aa18fc31e9259247748ec227526188a2125a92fc23105ca0c8c1de839aa467018406486850f021bf4340879b0d8a08b411881e706460974919839aa4bb0074116525b89ee342a92cc1d1242206ec92bc18b24ab27a4695524f8b8210e2924c1ad037a070467f8d6709ee19342958574a47b0aa491e523b806608b291bc323045548be91c922d891211ec6d9522b889e3582912c1c1037e3642903d1bf0e612ee62e086491771481615483750022004c0bc843104c54706019822aa35713dc3268ba8a2ff01848bf519789ee46d288bd13b222d46566c881cb1a0944e633f80c8a1db48e42fe50d3a47e0a8c6ad41d1837a0742699c5fb1ae9341e89a8d1703da1e725c7c4871a412d262fd8d189413106424e499b93360abc1588d46933735541568d92904318fc6ad8d610c9a14ac64746fb8b6e48ea168c5b71a9d07460e081d1037606b407080d500c218f43208cf919fa343c04382d1245a1bec67f827903e233ec11c92391a220abc410879d01e203ac9178d00904316dc684479da1c6089237dc1d101c6038431e86fb0bf2344237dc1d119fa0a9c0e08d0f245a06ec67c863f0c7a1bec685852b0b82465a37dc2d1037633e404381ad01c60354030863f0c7a112c2278d0908a200c400f83cf07ae16dc683803f082a102c385870d0e1e1e643cd87950e0a196c34183ed002a0324261810701d6339466581a502790b4607080d50c7a19040f381ed04f233fa0e8c6170c16051c16891c10f3a0e3c197835503a220844cd8a0901d6070419782ad035a038403086fb1aea338490c91d521da359a37dc109065e0ab407180e101aa018431e8641171e0dd437d822303ce07a42fc82790cba34bc6b48cd30c9a480c0e78b488df706b431f86bb0d6e1d643ca869b0df605441cf85690ada2d040e98b6e94130cbc0e882ad035a43f24cdc2d123821e7419781470c2e182c1c7835503a2208403080f12472266c0e08db7010e0ab43208d331ace0dd45044d33835a038c07080d50c7e18f4320827904ea00cc13d844f21b212146d5499b80c2))) (q (q (ReplayFast.packedGroup 6 0x8845105183812618fc31e856d0ace102424b83cf08a21132286c0210a1a460c9088d5b24d7444c2fe5183804214346c9883b0126433c0d980870c7e18f48c1926d01ca0a7415e82b3089e36246a38d6d07ae16dc078823d24d6361a936d183004214346c9883b24f649b44cd82a5055e444c6a1526d8c7e18f4049864104f200cc226845103e209d413d90cf0366021c03080c90cfe1e6433b9282a39f353c2db8da09b2705dc6c951838a1a008486781b3010e01846b48d411ab60abc936927b2306473a936c0211ad235041578d5f1076024c31f863d01ca112c2278451079e49b28e7c6b70d2e0abc0e8864107760c8c8e7912b047e33fc8ed8d588a1b143494682b3004217f2947c0611aaa369c6bb8d9d047a00fc20a8074a51b20ec049863f0c7a1434072844f079e112c228829d1abe49b69368d628a1b20ec010927b0a1a48446af928ba422358c20c90cf010e06cc030923d019219fc3cc872d00da024c31f863d045a00cc944c44d250f114424c527b81e203ac0798d631ae6486466e450d80420e3c4cd863d0c7e20ec04990cf0366021c0308641019219fc3cc86770a1a49ec13a827904f600cc0f8844d08a24a0e2fe921925064a1601c80a0a50733746688cd9199e10642db823922fd49ee3268021219e021c0d9838f1336018406486870eb21e0c6af8d410be316dc2f8450d8126021c0e8863f0c7a19046b4827504f209ec01981f1089a34fc228850d007a028467151cd89d6057a875d1cd1b5920ee010852b1b5a433c0d980871b5203cc41d90eb1ac249ec6c582c1056e35346b89281847a196293dd27b24ff0ad42fe527b8a5636b43268375239b19048d18bb6a1d7433c04381b31b5203cc030829d019219fc3cc86d301ae0af467382b31b16366e6a68d71047a43aa41dc52b1b5203cc0108dad219e06cc04381d100c219046cd927b1ac20aac06486830d0a1e543c086970d6e1bf493f806d1076362c1dd8323239920ee6d6864106ea193441d80e7020217f293fc2ab03a219046a6927f1b160eec1db832302dd49fe15581b30c820dd4326883b10720e740738101078235c293dc0610c7a19040488ce704f235340f381f1055e34e411c91a30f39366e010849282df018486e823f047a35fc1e28d70804318fc31e816f0042024c247844f1b4a0f5c6cd803f082a36c4043806101e611ec8ae829d05720b0c1628d751aa6364411e81b1217d00860b78dab010e01846d880f308f2008414e82b905860b146ba8d531b2208f40d89104804300848ae5279847a34ca0b5c47900c20f540b551dd80c205ae20c840a804305bc6d58db101e60744030864101b2034c6d283d5083249ec6c883bb076e0c8c1de816b1ace0084061913d23b60d146c18d53222608fc6ba8d33a3ba4372010c41902de36ac0798021010e018493c829f1a6549e623c9278a39b0d148ea924882d7074432083bb064636c4079808700c218f467382791aa6079c0f88d3d047200f403a866b0f32195c00a816b239949ee0b78da50832034c06c847901e600840438061036248cc6b382a924f3032433f86810f321e6c39686c509321144216845308aa09846cd8ce1231709ec8c5523380c218f43208ce704f2354c0f882ad246634f28efc0f101d633520b7c16f058a0a7407280d70a5618fc31e91df1b12362c6c6844b089e11441e7926ca3bf05bc16182b9053a039406b852b0366021c030863f0c7a477c225844f08a20f3c1eb92711a9e35cc6d08d97047a03c4243803f082a42fe85f80c8a4e306cc043806101e611f493680c91b2a19fc20f9118a4d710548bf5253847a1e728efc0611b5235c46a680f308fa08f4882c0c90cfe1e6436990eb87820b4a36cc4151b2d05be31e85f902de441429581b3010e07443208477091e367c6c590eb1b520eec92480f30646042427b91b5053e1b62882c52b036618f42fc80870c7a190406c8477091e362c6d48d6101e6339c13c8d4d03e234e411c91d30db3444c6b8416f83a2190c31f863d02de024c247844b089e009c93c416f82de0aa48ef852b0366008404380610c7a49246d4810901e611f4064867f0d021e643cd872d0d421b140b885f91b5203cc06c80df01a6367c20c9127220a09720b7c52b0366021c31f863d02de1b64049848f004e113a8efc06b00420744321863f0c7a1b64154927b0c7a17e4043852b1b5203cc0d9806108fa032434187950e1e1a043cd86c50d4219fc3cc872d00d6074406c80d31b3e1064893825d220a05c4081801108124526275815aa24f079c0f6822d1a9944160c8864304f6441405680b300ae11aa882cda908fa190c320847119b6026c5d08567092d1b6629581b3010e05bc939926b1abd05be6d4847d24d2367a010c16d02de449c01086d9058a477c6c846d99a1e074432091df1b220eec1db8323077a494c8899105242235d46c18d6701e2091c14f91490eb21b641694663804e039a010c021010e18fc31e92710126123c225844f08a20f3c93f829d058a36343318d88a4ff18f4938848f0bf149f613e87f4a4e30084295912702da021c0e886412492362c6d482c5077611f419191a5222644149088d711afe3584915c29f22bd0086295863f0c7a19041ba9271004a008401380dd01be09e4915512782de05b40e8864100d6449c8ef8d91058a476c1dd83451aa6) (ReplayFast.packedGroup 6 0xf06048863d0c8209d413d867f0f321b4c1588d6f047a0f04166420d81220ac404381b100c2032434187950d6e1c3c0e8863d0c8208346a691a31ae208f4112822703ce004c191832f04f2103c68580dd23990836043806101921a0c3ca870f03a218fc1ea842b1a860834072858b09d6102420c8d4e841b0244340879b0cb619fc3cc86b10cd6021c030863d0c8209d413c827b003a00bc0f381f11a5a00f41218015041a01d40838301083610546748d5121863522215c3d50122018406486830f2a1c3c0e8863f0c7a19042db816b081e13ac2c580e504f235cc0f3925282cf02440438061019218f432082b3241e17c413a827904f6079c0b3842b1b3d333e08080e688571a043cd865b0cfe1e6433b808700c234dc66c803d0855059e043806101921a043cd865b0cfe1e6433b8ccf007a498c6a68cd107aa059a931c0610b6e08e43ce4ccf8d021e6c32d867f0f3219dc04380611a72333c1ea803902cf059c04e4db58562021c0d8806101921a0c3ca870f1ac235046af85b702d6358a69fc0210ade36b46da8d690122339c6aa838f133606c40438061019219fc34187990f2a19ac38792611aee08f46d383d51a7e45ee20c8db29a7f02440e880610c7e18f4320840900ea13ac01c803d0b16338c69f80e522f5498634187950d6e35a40488ce71aaa0e3c4cd81d100c218f43209241056608e40f48279044600940178323065e0564688456f8c7a12442b79219858617e22b7c5fb106a433c2b75163847a441619790fca19f287c6cf84791b41287e240847b1b5120d615182ad1a8515be24881b1010e018431e80c90d061e54387856f1abe1bee15f85f88adf18fc0e884910b1613ac030863d24d20f54204841924de17e2286c109065e46d2010c0210a1a15bc37d83a124d636421d0ca1f010e06c41ba85fd219e36dc6d2848905560184064867f0f321a0c3ca870f0d6e20d403686850f021bf4340879b0d8a1cb415a8db1220a4774116823103ce0c8c13185e307414416049863f0c7a0f3c94448359b6e0aac6d2848903a201843208d5303da16dc1148835081a0c8c19784eb02be343a37dc0210a1a36dc2b78da50912024c0438d6719ce354c15785b722c61bec6c881b12209458e2868d6701e249ec1598d74a20b024c6738d53219e3694882917f047a35d2867d0cf1b4944166d28093056648cc867c4191b6115be286856f143f03cc6d8483b9aa636dc31e86411b4a19662db8bb48be30acc90c456f804214346db8dab090a021c0b181d100c219042f88d910df6359c15585c10ade354c16083bb06460d1489f9163249115be010850d1b6e1bec6b3808702c618f432091131aea08f453386590ade287a37dc1d100c218f4320809119ce0af48778d5304f20eec1db827b055e079c0f88323077a34f411c82230d661e6436982cd24ed17c6010850d1b6e17c49088bb91acd17c6010850d1b6e121404381b100c20ac406486810f361b146a985f11ace17041ba81ed04c517c62868d53004236dc24280870362018415880c90be235d411e82b1220917c604886810f36196c33f87990cee143404380610c7a1904159921904ea09e4670827b03ce00e4215d285013a10ac0b3c16700291436010883b0a1a17c437d90cf01e649ac6c650cf804217f401090cf010e06cc286883b0be21bec6c982ab00c2032434187950d2e1c3c33f87990e5a074432082b524c236341dd8323068a47546865261a39e43b6049806121d9367620c809300c218fc31e8d9ca4b3444c6c65183819219fc3cc872d0d061e54387809321db18fc31e8419093a12642b2845108120f3c22646fb8366021c1ba927f0df603cc8768db28df70aa437d4d9da3ba10341e785651073498422646fba19e018406486850f021bf40369263219e018406486850f021bf434187950e1e19fc3cc872d00da369c6d9918324b117c6286883b004217c441c86fb01e203cc6c682b71ae51bee010883b0a1a17c441c80930c7e18f4072844f07ae0f3c14e90cf0366021c03080c90d061e5438786fb056e17f237dc0211b2601846c48d470df6361a41cc0930c7e18f4072844f07ae0f3c2258451053a433c0d9808700c219041ba8839019203cc6d08db30c9a0b445db4839853a06cc32086850f021bf441c864d07422edc9388a210442353a41cc6850f021bf434187950e1e433c0308d551b4e367494184150ada10222f8c8390be249b607880f31b1a444c6b945f1804217f401090cf010e06cc28688391b260aac03080c90d061e5435b870f0cfe1e64396883b24da4a342f846878b6e1a1a2f8c08703660aac03080c90be21a1a946d183239d49b69368da08be317c48e74687a226351a2f8c6870eb21e0c15585f0a4db0aac0e880610c82353c6c681ed0b6e0eec1918228a39f444c6c44839804220ec28681b3010e19041ba82a9251a19345db883901e6473a41cc64d0bfa433c03080c90cfe1a143cc87810e5a1bf41d0839d077a1934320863d0c7e20e404981d10c8649b4225844f01ce4a461eb80fb08e949b63268641176e433c069926d0b6e4a446a7526d8c8249b46a5529183a2106424e858d03c54a3694680f31b654a366aa82a9219e0184064867f0d061a143cc87950f021cb438786fd1b4e433c94191831b65198e331844ea307018420c9182a50719045db83a124db)) (q (ReplayFast.packedGroup 6 0x59c9358021041a362289dc0c92296052a0b3c20d02ce00846c491278c7a43aa343c073000e1022010c6870bfa00840b3820d0c7a3634875c2c50bf10086343863f004207440b385870b1a162c275820d0bfa2e7e20c847b00c2457416283c108120f3c1ea906b1b151a1e106868724b12e761a283ba8d0f1a1c0e8863f0042059c2c386d9041a2e740308167004218fc0e8858b09d6161c2c6841908f62e7a343c20d0d0e4962168c4890c7e07442c584eb00c20b441e783d520d6468c6cd840ca0d718fc31e8ba18126113a168c4890c7e07442c584eb00c20b442074687841a17ec6c9868700c2059c010863f03a2162c27585870b1a08342fd8d93083212241e0840c973f0f545cbc4090783488c3854167804212442fe820d239e008424885fd041a496401084910bfa0834010848d173a0f0410680210922364c0b384190c7a19042e08b9687830084246820d07822e768898d8a878311dc043820d004212446c98167055601840b680c90d061e54387867f0f321cb420c863f07aa0f020b3c021092217f41068167242241aa0b3c20d004212446c9848d01ca03640e88167173a2ce4875820d2226335a59cc643012a11542388b38973b18f43208d611b1609d416f83b6967318f43208b9f1742178c5ce4167841a008423b808702da05a459c826102ce43ae2f8906ba226356a0b3c20d004212446c9848d08ee334c0b38cd09673083401084911b26123423b8d611a9a059e157816684c300e41ea8455013e19ec33c87950f361c3c397842a841b083407982611b4110be19785c116710986010820d01d603cc66e808d01e235cc6cb837501d2074431f863d0c8210bc2c38d990bf609846d9844b1a9e11942cc85b71afe2e526ccc06d056a039a217c021091a10ba130c5fb1b5236cc2e082609b2f33742f88d62893f35a42f88ce2885f083407980eb01e200846a88da91ae633742f88bb91ac5098631e86410cb2353a106c02104c21234217820d093e36846a4c63d08fe48646d3449f812618fc31e8021091a113c1eb8d9503a2161c2c6844b08a2352c6a485fb1ade368411e803f00c2107c03a866f0f2a1cc424f420d885e0084130848d041a18f4244847b1b66486450fc0930c7e18f4246844f07ae0f3c01880270bf6287a6bfc41b082a366250fc2a9010e07440308d4f1ae6365c0f6823d007e105403a866b0f32195c359801521ba042419181591a1910be31f802103a2098424685870b1a162c27580930c7a113c1eb83cf0896114410682a90362021c03080c90cfe1a0c3cc87950e5a1c3c2178d951b421bde20f84968db3024c31f863d089e0f5c013844b056a039c07d81e4885f018421586d9081109861308a1f1b3e08341308375085e1bda130c20d04c235fc5dc8d9e9aff09840108a091b4e36bc6bf8d9e9b5f18f490c4d7f8c7e00840e88a090b0e163410682a9010e06c403080c90d021e6c362867f0f321cb41ba8d4b03da098c216906b1b4114360d880870a1928262488da684c30834154808703620184064867f0f321cb401081d10c7e09845dc8d7f1411366e20c8da89aff083415480870362018406486810f361b141308bb91afe01b42f0837501ca449c12e827b0bfa034c072806d010e06c403080c90d0a1e0437e925e9aff09842f0820d0552021c0d8806101921a0c3ca86b706ea19045dc8d4d21d6468c0f6879d045208f411f83951ae235fc1e58b8c84c3008431e8d9b04c236b4248921884c3083415480870362018406486830f2a1c3c340879b0d8a1a8401081d10c7e481413080e50586162c275917b0811366e8e6820d0552021c0d88061019219fc3cc86d31b36083415480870362018406486830f2a1c3c340879b0d8a1a8433f87990e5a0dd401081d10c7e481489d8d510b16161c2758409083616646d751cd841a0aa404381b100c2032433f87990e5a00840e8863f239a0ad41308dad092228262c38da90b1a2822130c06d041a0aa404381b100c2032434187950e1e1a043cd86c50d4219fc3cc872d06ea00840e8863f0c7a190490290c3083210ac2048451085a1154275925d106e09842c5827b01a612440588ce2a39b47342fd8daca39b083415480870362018406486830f2a1c3c340879b0d8a1a8433f87990e5a0dd401092052276430c15c8db2a2770744030863f083210ac204842d09d6098c2c581ed09223552861c63d1aa217e46d94d51892236ca215c0610c7e10642049243092d08360d88021010e08342158ce924e648b46a4d2651b4d34fe8f680a099d3357c23d8d62885718fc0e8848d0b1613ac049863d089e0f5c1e7802700660e3c030864119d2339c939827913360acc064867f0d061e643ca866b0e1e4a3c69f842b1a9534fe0308409081e10542db8d4899d318fc0e8848d0b0e1634049863d089e0f5c1e7844b08a2357c6ae8ce9082a1c2c3cc872d092e358a106cd3f227634fc15881b10042021c03080c90cfe1a0c3cc87950e5a1c3c10692111ac2357c358d21100c218fc1ea86b099d30744030863f0b1613ac20484191ac51ac66b1841907831024275924b0b01083669f82b1036200846da8167041a06c40438d4b0562018406483c101ba10ae04886830f2a1adc33f87990da60ac40e880610c7a19046b7823d085609ec13b802f03ce088c191832f02b23422215c2b1059d) (q (ReplayFast.packedGroup 6 0xb448bd8db51b5e3624908802103a218fc31e86411b4a161c6d386d91abe0dd45d792058b82367a6dad17b0bf636d46c4517b8dfa0b449088021010e0744030863f083245ec2fd919501921a043cd871d239e356c6c98d911b46161c36c8d8aa39f1a0c3ca870f0d021e6c38e86a105a24844010808703a2018431f83a10b16161c27586d908121ac40089266874300840438db71ace0e846d18daaa2f71bf416882b5242201b4010808700c218fc31e85fb232a0324340879b0e3a36d46ad8d931b46362c049923a9b6b1bf416882b5242201b4010816303a218fc320810101ce20cc436864d24391bf688986fc9b470f549274bab881200441ea81511a15272631f864117622eac2b48ba48dfb1bf44e48b93836236224e4c6fd1b120b4490885fb232a021c03080c90d0a1e043ab86fd004218fc31e86411b4e48146af8375175e17046d2848d1b3d1bf62fd82d12422008404380610c7e18f432084190dfa06c45ef8d5b1b2612346c583d50b82473c5d7871f02ca1e5413089c90cde335c0d28cef007601ca37ec2d1242217ec8ca8021010e01840648b930d021e6c38e86fd1b22364c2468d8b07aa473a37ec2d1242217ec8ca808700c2032434287810dfa1a043cd86c50d422e4c06982b500da00846bc837502f2003c12e827b24bd35e69088d67091a1ac634187950e1e19fc3cc872d24221ac46b04b93883217ec16882b500da00840438061019219fc34187990f2a19ac3878b931b2636d46d18d79045a07bc69a803d048a01d26dac5630c7e182c31e86150a1e341427b8c6f081a178c6384b938ac6124c20c80210c7e19045c982d1056a4a2a6d1c2b500da0cf41184d959b12357c2038da497bf06c40d98d9096e7008431f8641041a0dd42b48bb085a3444c168442b96e603221e0c2a721b90b461e08d8d07820b442fd8da1091236ca168c42b07822f7c0d8808700c217ec4cd80c90d061e543878db305a236825efc0210c7e18f432080d901ca12346a88da11a9e36a42db8c8d175a323c2e083931b6a2f7c2bac2df04e910ae0d883c10042021c030863f0c8217ec4cd80c90cfe1e643358db11a9e36cc3268bb106ea358c90792471a75101e1ba864b17610f062ba842b1a8e101c0e8863f1b2a162c2c385fb09d616346c48419078210da6cac021010e12442468d891b26362c2db83d502d6473c69cc70d10d71e6c38e442b885615d623d847f0bf6369a215c407085617ec4cd863f03a2162c27585fb010e06c403080c90d061e5438784370d021e6c38e86c50d4219fc3cc872d0cd6161c2c6863d1a96369c2868d090a02368c211849708a215d46cf88398126112a2bac021010e15d422a924f19b217c46af443780c210648bd442b8362101c010808700c21244246899b019219fc34086830f321e6c3ca872d0e3a1c3c21b8d4b1a9a35541ea9223085510de04381b100c20324340879b0e3a1b1433f87990cee123407280d9004218f4320886b083228246cf8839086e10cc2e080071b2921ae04381b100c20324340879b0e3a1b14350867f0f3219ac248848d01be00844358d9f107215d4219486b810e06c403080c90d061e5438786810f361a8401081d10c7e1904435837502f22eb40818011021216dc20491491a2121ae04381b100c2032434187950e1e49846da85b7241e45fc0b582391a71101e203886b1b1134de23e8da490d734dc203802103a217ec31f86411b4a369c3268bb110d60dd46af82b32495493603080c90cfe1e643358075000a1e72925c63d0c82024413a924385c2039a916c10103b934de2038d371b11473e92784331ab611542f88cd69a6f101c0108061239e34da902c64d0ae7164c2b94d37804218fc3208da51a96369c3268bb106ea357c9078d370472296a8e7c1b108ee039406c80870c7a19042478d9f1a960ab4064867f0d021e643cd86770d421b1438e88390866001c9028d959abe17c413a8cd904f6028241cc2ad01a60364043845108a611546ca8cd90be2015c6af924d016115d60d8808700c2001c90280751abe08e49078d36880f008404380610c7e11ec20c88390bf6266c2038d911a8e364c0d985b70192323c33f86830f321e54396870f093a15a48bd4407907217ec4cd841908f60084043816303a2018431f863d0362032434086830d0a1e6c3ca87810d421c3c3ab917b09d604042038093089e009c01880e70566056c2ba44078d061e5438786810f361c7423d8021010e101c8ee91cf234616dc2199223a49e115490ccd410be233428e7c021083218fc320926117270dd45c944078c7e0f542038dab1b5a47363268c8ea2f7102420683cf07aa41ac8d18dac9073106423d8021010e018431f88391b22351c0d985fb1b26266c2db80c9191e19fc34187990f2a1cb4387849d0ad2103267dccd70be2356a41cc41908f6021c0e88061036217ec4cd8493019219fc3cc872d239a13ac67d80df01b218fc31e815b22f600c42c6883899f7021c0d8806101921a143c087570d021e6c35080e501b200840b1863d0c8215d48d59233241e09e427b8cfb03ce498c67e51cd8d061e54387867f0f3219ac20c847b0d0f0184343517b81a6037c30b860b02be078c1e5834c841b018434086830f361e54350870f081206c4010808700220f540bc837524d10086106926d0041059e0b487aa8043) (ReplayFast.packedGroup 6 0xa7c3c58323010e353c1a28daf1a1a368437e8109035e465a3c5c25b0ade0a7c0e8810d0e3b190436cc2c507760c8c1db83bd0d63018493c456f821a0b1412d810b02eb074432083bb06460edc1de80610c7a358c0488ce721de09e46a7827b03ce08f41509120821b0434168416f89d6162a086c10b02de021c030825b02ca043490890d301921a043cd86c50d4247046c6810b0042021c31f864106ea20cc0bc8175001e041c0c8825d04f609fc13e8cf519ba34ec6d7805901a602b2203d1bb1aa9043608682d182ca17f20b7c1b11b190436086825b0216008431f86411a9e05bc6c6410d84b6042c31e86411a9e358c6c682ad01220afc13c82750362079c13d810c84b7042c0b28d72841b19ac03b410b82ca042c23b847b08fe369c6a491271ade11fc23d84791b4e008431f86411a9636246cf823d24e60b44674416f847a0b42085c165021617f2086c08700c2032434187950d6e008411e90d904460c8c599410b82de0594043816303a2190408582c507760c8c6b7810d242236bc19c8345092235f489f8d092456357a086c1651ade449c0e88641058a0eec191808700c212446a58da5047a0a840d991d30192472c6af410b82de008431f8641021648446d784911b29042e0b78b9302de36240b7820d0bc2008404380610c7e18f432082a301921a043cd86a104b60dd45d78bb102f204340858bad0b4a188c2dc82d58f161db212dc16f041a096c6af863d0df5096e010808700c218f432080d901ca12445ef8d4b1b120ab411e80c90cfe1a0c3cc87950da61adc8cf82d304f62ccc13a832321ba357a106c1651add05be0b285fd02de18f4875816f1b5e074431f820d03622f7c2c5858709d616345cf420d883205940438061041a48fc064867f0d021e643cd866b0d42096c16a83751a8e08f403b42d58042021c0308179000601ca12dc08700c2059491f80c90d061e5438786810f361a84127802103a218fc3209213106205e40818011021210248a48d00841b0594106825b106a0a846a3425b841a05bc20c863d0df6021c03080c90d061e5435b86810f361a8433f87990da619ac0108d411ab608f403a8003000a05e4111839105a508360b28d6d1aae49cc2b784071ae905be0b285fd02de03940e88641092208345ef8b9d22790836247849102de4844072841902ca00840e880610c7e182c31e86410c2a08341db83bb077a0c8c19c83450a1e0b54358829f0cba31bc12d8ba48d6310640b2808700c2032434187950e1e1a5c5d5865d0d62360c8af8d0e8d631ac492d465d9aea13dc68042d59ace358467f83d5225613dc34e871508110836247849102de034c07280df01b210640b28021010e0184106923f019219fc34087990f361cb4350925d093a126422882d51b56364422a837519c205d40c880ae85ab1a0c3ca870f08320084030863f16e6362c1ea82d508110836247849102de484420c81650042021c030863f1ab6359c6ab82a3019219fc10687990e5a127416ac569183505be0b285fd01ca05940e880610c8212440b780c303662f7c6a98d75076e0eec11e83bd064609846998d6684c3039406c863d0c8209e413a81e704f644820b7c49101ca059404381d100c2190413083bb064605bc6a98d75047a0a8406491cb0db105be0b282d5049e05bc8f082a71a8505be16a81d101ca190413083bb06460edc1de848f08320594043806101921a0c3ca870f0d6e1974358816f1a991ac6043806101921a0c3ca870f0d021e6c38e867f0f321cb420c802107aa10e420484eb22ae096424e858d139119760e880e50c820eec19180d900c2350c6b8916d07aa08fc2048d6b09ee476c68042d58c8203940e88261076e0ef424780d90832059404380610c7a1ac413c8275005e07c413d86d90cba0a84696803d048601d433787950dae0b5232ec0e501be05940e880611a8635c432e83d5007a08e403a866b0f321c2c20484eb09ee056c68046d98c7a039406c864103a20edc1de86b104ea09ec03080c90d061e5435b915703a2039432083bb064603646a1865d047245b2358c0611aae3504150823d2469098624880e501b210640b28021010e18fc32082611aa635d46c8823d2466359c168c3751439098607280d90832059404380610c7a1904168826104f207c42038d471ada34d4150823d007a42fa203c41902ca021c0308835019219fc3cc83a18e5a164c24e42d1891e034c06c841902ca021c030923f019219fc3cc872d093a12645b984511a8e362c6b6845508a608f48cf8cd72316361a130c0d302ca021c0308d571ab63504151823d019219fc3cc866b0da601d41678039007609ec66990d119d505960e882d102ca09846d0826108ee1204243863f1b6236a436c858684c311dc31f847b08f234dc2c386d91b3d05960b2826103624962130c26102ca3682130d11302ca0b4415a92110042021c0e880610c7e101c2fd919501921a043cd871d1b1a09848e783a10b0e1b643588d9b1b46430a203c16505a248440438061080e1bf48ca80c91b1a1a043cd871d02ca1bf416892110042021c6bc83a1091a35446d18da88dfb12446d8440782ca3634130c0210c7e1904203816523820b420b2c2d1056a01b4010808703a218fc32086fd1b6a06c4889810117be039c04680931066362466b8d8b02ca09826dad1130dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x8424886671682018432080e50c7a036431f81d10662063c017827921b6040c4f4808901921a0c3ca870f0c2e182c1aa86150a1e442c0c584190f1615bc2048b330dfa115432e915704b244a40eb89c919c10cc601084910cce2d0423b80d301ca03640e880611a32348c6928d210546022c2b784190192114422984550cfe347c666879900ae02c4396827b093a455c2c683bd03c50cae010818b03a2018431f863d0c8217ec1958d1d23e6364c047818f034200c41988089055617046c5844f1b1211dc2468b411b1a364420c81b711f50cc619588310566356a195c5fb03a2190c31f863d0ae60cac90882b516e62824049844b089e4a446cc432b8ae600840e8863f0c7a190419583310126113c6908031031d0cc619585fb133615cc010818b03a217ac5b982b31b4e481486d8d6119fe06d431f8641011e07440c7810321b600840c58061011612142e08d4119fe0cbc0a486990f021a1406480eb2252334a195c5fb133615cc01081d100c218fc31e8641086e162c27587570126112c2278451006600c41e783d7217a347c6958d15233600fc20a8489081e1c2c38687130f321e6c3ac87050cb61aec1f783ed220e00840c585a300c244d468b81ed22ea474400a823906620cac25391988eaf15cc31f81d1086e162c27585870bf6266c30586150eae436c43bc5990a151d5e88b802100c234ac68a8d23141216dc1ea920f081e344c38981e904721d6435d8224886f17ec4cd857300420744030863f0c7a199c21b8093089e00c41e783d7217a347c6958d2923361054244864d081621dc38787950d062d0406444378c1617ec4cd85730042062c0e886170c2a445c21b8c6f21b62dcc1aa850f05661d5c0448ba50b82468c6d58d0b0c9a241a5d2c63f0c82023c0e8818f0206436c01086671a2246ac6aa832f236a03ac5d544378bf6445c0108667133615cc0c581d100c218fc30b860b0c8203cc671808f21b6063c5b9835502060acc3ab8ba50112032434187950e1e1a5c21b8baf09ee44da671c0f3222e00846958d151a4616dc0854b738c7e19045b94a098042495a2b9c5fb004215cc5ef86671412484491e8da101be484463790db0c7e190406c81d1031e00bc0818bdf08ee43141918b411b6234346b184f7199f02248da4c6f80423492504c57317be28246d04bdf81ca0364010818b03a218fc31e86411aa212346928da9031e170401782791ac5282630585fb0ae6008430a8db31a4a353c6d885b721b61934686850f120f13dc63e47579ace2e743ab457388ee037c06c85fb00420744030863f0c8203cc2b989070cce2824908923d0bd6436c0c7802f0206357c684808901924314341832322b128260108573120e199c2fd899b17bd241e07280d90042062c504848d240a241a5efc0f308ee039406c81d100c218fc31e86410bd6436c0c7802f020609e46af8d4b1a1202241979146975f01846888baf1aa927a623b80e501b201844198d4119fe022c19780c92296471a2f5c0211a4115ce07280df01b217ec0e8863f0c8215cc0c7802f045a101e32080e50c7a036431f81d1031e00bc13c810321b600840c586170c160d544f4848d080e06d46888d0b0b8233fa203d23d01e611dc010818b00c217ac5ce808901921a0c3ca8697080e01842db8d11175f0cbc0a445eb81e611dc07280d900c2042c6d68d4d1066342c0f680890bd527a686d86170c160d5432080e50c7a036431f81d1031e00bc13c923d020600c420c80f308ee00840308667092611342288ba513d245a404482d0975744a46714ba58042199c91e80611b6e359c6a98d0f011216dc0f685eb865e17ac5bf49e9a47a03cc03089e9173a02248c14b9d9ad216dc6a049e9a47a03cc030875701122e723abcd691a8233fc326832f16fd15ce07984770042062c0308d2b05622e94908913513d212343338d290192193433f86830d0a1e643ca87810e5a1c3c3ab90ed0ae52e960108d2b056210640798477031618fc68a85b7174a27a42468d29173e47325d2c02100c2483c2f88d13199a08e48c24b9f804234ac68a85b7056203cc23b80610cce124c694864d10ee2e76064867f0d061e643ca872d0e1e36725c9c2ad1a812dce047818f0046333a5a0c02103a203ac0798cdd225234923c5c0210922199c247847701b2074431f86410f16348c6d58d4d21b6063c6858103065e465a218c0211a2e436c67f863f0c82023c0e8818f022233ac01d818b00c2123c24888331ace241c218841909ee01cc52cc409143f445433548318042074431f863d0c8234746ad808f1061241e01081d10c7e18f43208d211062357a419c02103a218fc31e86411a463584418d16f031d1e2e010818b085a15ba333c1b50372343c86d8d288adf022c20c806105a3032488c867e82170184045866702d5008608580f101e635cc889802082cb351c6c9863f0c7a36242db8c8c8043042c07980eb01e235cc6c68d9706ea0084086c63f0c82241a085c2d102ca042c086856f0f1618f423b80c50042021c31f86411ae636bc6a7823d23ae287412c8a588f1705d46b9456f85a215bc0858d8d1b42043423b8daf021612042438da9143e36c237ecb33168115be168810d19d2098693990ce821b059408685fc84b7018411e826082eb358c15e8174821b043412d810b03a2190416283bb0ade) (ReplayFast.packedGroup 6 0x346468a823d1a42051c06280bb01860684030818b02ee466c8ba8665083234920c5c1470176030c0d081d10e3905260d081d10c7e18f43208149011e063c017916b0c7e19040a4808f03a2063c00d802f041a0684010818b0d6e05dc32e912921c21fd48d382130602094c2e0827f19b5094e31f8641011e07440c78103221606440d091d9041a051c05d8ceb086e00ec90a41758f021a420a4c20d028e02ec06181a100420744030863d0c82345468c823d0292024487782bd04f209ec1db83bb03ce44b20a4c021028e02ec06181a103a2190450486d91a2d051e0a48b41028e083420341478292024c0e8863f0c7a19040a3818f0062113c072844a828f05240a381a10042018468a8d211a3208f4150869902ee12242db8d07100e474a0a3c093034200840e880610c2e182c32082b7076e0eec1e2832306a2051c86d8d031a2a3484692823f083201dc33587990d6645dc15382af1a2e49cc69541499682068419581d10c820b041db921100da18fc0a480c70662023c88591d9032208342fe912903aa43840738253053e1fd40ba8431059222b2129c0bf0042062c6768d5719aa35bc6b9803b04a6106490643318342008468b829f240105260d0832b03a2190416083b700da018431f8331011e442c0c78103041a0754073847702920324044808b106505260d081d10c820b041dd832300c219fc34187990f2a19ac34b81490342074432082c107760d1419c802100c201bc8f88d0122824492198c1a10656074432082c107760d1419c83232422008469191351a3633e41068d190662457a195c1a10c2e182c195857321b615bc5489229078a0d422b9c0f103420084900432b83420cac14e857321b646922b9c1a1017e00846918d1505420a9c68c8d17241e17c48778d13199a09ec692803d248e115469f432b8342074431f863d0c820cac047818f005e45ac2b9820d034200840c5806100de190435d81770cba122424291b70bca17a46af823d1442096484546bb86561ade0d090db058a46922b9c32b0342112c15e85730112022c6b045738042062c10681a10656112c15e82c50cba05dc03080c90cfe1e6433584370b824a046a6444ba1b646940d0432b841a008468c8d231a2a0cac198c4791a490cae11e80211a46022c0d081d100c2190406491d30d06282468b8795058a1adc8ce83ba841b444c0d0c02103a2018431f863d0c820cac1068d1d23e6023c86d818f0ade00bc01881030342362c227844d1b12039423b848f091a11444188279232a364404481b70ae603220d0c021041a47cc68e863f0c82023c0e8818f0206008c017832b0ade062c04581a11a8e48446ad844b0b82364c16186bb066206dc6c886d3892236ba198c0610662032235dc4811b110cc603086830f2a1a5c89141a1811600841068d1d0c7e190404781d1031e0444677910b03220cac2b781a11ada46f4336879b0cf236348948cd708aa027a106c32b041a0cc4203c4070bf915ce030867f0d061e643ca872d0d2e129c68690d51b61129e20c8498880f123c6d743318c7e0834195802103a2018419880bb018a199c246858b20d615cc27583cf07ae436c2808d1f1a32348468a8d7f007e08f452c807486630cac41a8021066235bc6908d4b01e2436c25343318656083441a86990c7a18fc04981d10c2e182c32086150662436c0c783550062113c203848d1a1a353c6d98db10a1e0cbc32684f716d90cc641a8699004201846958d191a2a466c24480f1047a341c198906b07ae347c20a924d0cca002c1124331804234ac244919b1a2a18fc24683311a4a2e7c433469980420744030848f24e641ac01883d7217a347c68c8d211a2a44d401f841501e208f403a866b0f3219fc064847b1a4919766b88d570b8235da106c20d065617f2198c0910042018431e864101ca09e40f3879d044a199c332841917bd08361988daf041917ae4f289e3072627ca106c32b066208342f590db0ade20d46b78d4b0ae6129e8b18d08841b0cc46d78331041a436c2b9832b0ade20d48ae82bf094e35c46a691631a1515ce01081d10c7e182c30a86670b1621dc2c3456f83a244a48ef44a787aa120404588350c7e190404781d1031e040c86d8061019219fc34086830f321e6c3ca866b0cb61a5c35b8437094e33f48d9814a894f18fc320808f03a2063c088810321b601840f68015007633b4672823d065e437221bc63f0c82023c0e8818f0222355c67591bd1a81083619880211a4636bc1ea84810656008468c80f103a218fc68a823d086e161c10685991a4d083631f81d10b1613ac030841b08121c2c3cc820c886f008468a823d22ba0afc68b81ed0902022c15180f10316018431f86410cce032433f86830f321e54369872d0d6e0b3c16982231a4a09641ca8419093210b45d84331865600840e880610c7e18f432080d901be039423b84911682199c19890db031e00bc081811104f2112c21b8d6f1b3e3424678808b019219fc34187990f2a19ac34b91bd029248dc6a544378656190407280d90c7e0744198818f005e037c1168436889748fc8698d56886f1904072863d01b218fc0e8832b0662063c01782790222040c86d80210922199c5a0847700c220d44f48089019219fc3cc866b089610dc6b88d4d237a33ca225cb411a9e33d48de8d72886f0f5423b832b106a)) (q (ReplayFast.packedGroup 6 0x334c0108cb31ac2190c30b83cb1ab20974697831903a201348c3805119d635742398193060e115c4c8440785320b92198c1bd01cd0976036916083a30404899414983de085a064d1b904c501ee03d80c91a46052412e821300420744656425d9a2a18fc0e084910b0e1664693858b09d6163468c8d2501ea11e403284071a4105260648d23011601ec68e8d15106a052468c8021195a190433081d11a26345c14a823504fa17aa0a4cd1d0cce34640328d29171e00846568069077a1984689823504ba052466640c980f603246c585fd1a8e35b431f8331038212446c685870b32363c31f84910b1613ac2c3858d01ea11e40328d89080f0f5420b8b968663351c6c8852b1ada008465c86611a6a08d40e88d6d1a6a18fc6ad829504fa27aa130c06921e5074607e8069012218f4320866103a201e212ec28301da43620e8c01d009647e413b40c980f617f403d863d0192024415f864104ea09e40f8829b004a007441a81b1010e09848bc81d12206190415f863d012209e40f8827504f60084658911d2386467a0e8c021220632d2064c63d0192043607080e30bf1032603d88350362021c010810d197e35346b0806503da0dd40c58d611ae2336c13f80ed04ba1b143cd8681019236a423d8d9e82cb1a14064410d80f604340b28d4106ea062c6a18d411a9e190c320829708e2334422a827f150d059603d810d02ca062c0e8425388f246c20e8c4910c7e162c27585870b32019441a86430c7a190414b847104a60dd40e88d7319ba09fc5468a89065710b454341d180ca06c404384790656335466f80f501921a0c3ca81d119b10cae1ba80fd00d2190422a8a8704fe0a048798d3084a7124431f858b09d620d40d880871aae334c6b18d6501da11e406486831abe1e540e8c3d5082e48820b2c1650317012c034910282cb190c31f8641052e11c40c5837502ca07446b98db104fe14ac5444165852e18fc3208cd519c214ac0b28a8883a318fc3208455150e2e6c13f852b1ae9062e14b863f1aae334c6b38d630a56115454d81658cc2469a086c8350362021c0108cb1198232cc65a806501ea11e41ba81ed01921a043cd86a10d8a097413d827f04fa329c657808d00aa443407c8ca9015a041c0c8817080f718f4320807b01aa03840d6810d1a3a348c68a808b00ca0ab40b282131a56483c2f88275090a344c666827b0086062c0d080ef1a49062e22a8d2482cb0b1c5a4407d809e01f2086c08700f645e42fd9117021a362c6a38d931b1247a41ea85b7037a341408481650b82356c67d920f1a6a010c00a865b0f361c348b8922482cb17ec0b2852b03823642086c60b00f617ec07080d50c2e18f4320810d1a9a36b48d181bd06aa342c1978b3716fe0dd41c98d610aea2d1a086c07b0382185c30581d106aa01ec2fd9179010e038406a86430c7a1904086818b241e17c413a827908e20cac13d81e702120cc420384310a5610dc19386fd079635120e8c1bd00f5062e0c58d6680f701ec0108253195901ee03d802104a632e203dc0870bf6190403d863d01220acc13a827b0be2483c0d882530042074465f425380f60244320863d0566094c13c41d18042331c2428cb100ca074221bc64308e20cbc6868ccb1a12115459c85b70732313a218c5f1049e18f4218844b243210dc6a744318c7e18f42188b70889718f42db8da119b210de22a8b610bc62d8a218cb7d085a2d7a198c0871a2236cc24f92411b4e0424198425381fe094a217c4f7186d101e6d88da51a7a3384198c3d50086115407780a1002a48bc33d432b8c8611c431f8641249234346658455173631041cc8b5a84a7009400e807883a300846588cc1195e329c156804308aa03bc0d0d18d014101ee31e864100f617ec10981b11b16351c6ad8d930b8236240b285b702da2ed203dc1a10bf6084c010863d0c8201ec65c8d8b1a8e36246c9806901fe16dc2e0825302c901ee30585fb0342084c30b807b06aa19041ba81d11a9a342c6d691a3065e2cda0e8c1a10bf6084c1ba86170c1601ec1aa81d104b703fc106c06900fd0746010863d0c8232c4655842f198d04361ba810d0a5608346db41a18bf6185c305807b06aa356c6a08cff065e35a46af8b9d0c922dfa03dc07b0bf6084c0e8806b034205de0bb9072834301ac30b860b0341094e5da816913b6461c03c4213a4aa1f82106c5c110750746010863d0c8232c465c8cbf198e0dd42e08659197906861e5834d028f051c0ac4177a30e42120a3c01b210901ee89a85fb004232cc6b08d69090a3504032806b028e01ec06481771ac5062e6b48d5f173a208203dc021196635a42428d4100ca03fc03586830f2a1c3c6af83d5173a103c275807b0036056a040c051010105de0778cd30293012c8814147828e0aa41538d46828f2e4c6ad40218342444c0a384070041051e0d0802103a2190416083bb067248440a4820d225243840a387f523ee469a0a3c021034208342fe81d10292023c160806d221619041db83bb03aa039c2488345028e34040db8d748293068401081d10c820b041dd83452422051c89f86d3141100860d081d10c7e18f432081490126008486d818f0062113c07291a480430524049820d028e02ec06181a10042074431f863d0c82345468c81771a2e0af41db83bb04f20ef4191803304b6113a0bbc20d0042) (q (ReplayFast.packedGroup 6 0x5ca433c867024d296601c8070943b0bac1bc4a0988b2027a4f4c55b09c5272601982189337034406783b693231d4c827498780660fe247dc71b0d1219ac38a88fa920f41ec10b48fb80ea001c20448778296219e349868a907713dc0a84835898e04a22f7c70b0bdd20ce280815e906346fc03a479981e2108c3cc42cb8e360b2a410c3d108151ae635c86f106c1201e16283b88e931d2437f47938f2619ca3f0c1a90c891e7e2ab81e08f3b0f6c1ec861e8f3706cc38d479988fe12623cbc04d20c11e46150823501da010c14187908f2b0d4c0ad4793a2860b3a1a9c63306990d2e1a5861106a51e460429154895b01943ce442b80ca10aa255c4ab0959129e07a84a68217120408546b185421ac2332c0670cc91e3e0448cf68def03cc37b478b8116368a286c2ad0a191e2603391d08f0f021490647858abe42523c1c55d21251e0602c908c8ef7190484b477588f647723b8c08525091dbe010905e8ed718fc83c407580c201d2038c06100e101ce030807280ef018403b4171810e05c2111c0650445028604280a081470214051425f8112097a0b9c08702e505e604381788817019c205409d810a027221ac08b086910260338408881f019c207440d80ce1032114c065045108960328224844f0194113415180c605420a5c06302950536031814c829f018c0a74433811610ca04fc085013d098e04482628873022c21c476580d6454a3a7c7970e9d1d8e3cb876e8e8f1e5c3a3475d8f2e1d8a00ac79500291d363ca874c8d1f1e54347471b8f3244e232bc7990cad1c0e3cc871a8dc71c0c37146d18e061b42357c7030d5d1d563ae87548e931d743a4473f8eba1cfa394c75d0e511c663ae87188d5b1d74356475b8f0e1dea3acc7870ee11c9e3c387268e2f1e1c38b47578f0e1d9232fc79f0cbd1cd63cf87748e471e7c3b547018e021e1238ec7010eb51c3e38087348e131c04384470b8eb21e0a378c7810de1196e3cd865a8e0f1e6c38346098f26182237fc7910c111bf63c786088cbf1e2430440158cbe005232dc65b0029195e32b80148dd30dd40d882a907350f0603283c08db3042403190cc8daf01b486246d38c5e42ea367c091213d1b1604890a08d77016484844478126111a05ac08d016902c604680b08893024c224444d812611322ecc63d0bb108ce0368232845f01b4117423180da08c213cc09104f109c6048827084e702441394275812209d235bc09120b109de0488276870f19041c345458c7e15122eec63d0bb9151e31f85468a9318fc2a445438c7e150a0acc06b02b1057e035815e82c301ac0b040af811a02ba056c08d015902ce04680b282bb01ac0ae415b80d6056a2edc63d0bb5177e31e85de8baf18f42eb438d8c820e321c4c64107110e1632083848d67023c82a4189811e06220c3c08f030d0636047818c8a9718fc2a5407f885201fa350c05120c91a7e03690508d330084663469780423312348c02119851a160108cc08d07008465f4681804232f233fc021197519e60108cb68cdf008465a4667804232ca32ec021196119660108cae8be3008465545eb804232a22f4c021194d17960108cac8aeb008465c4573837a01ac880456f8b4e00d224fc66f0f2a1b5c169449b8f0e1b3a239c0f12379113e03581bd02b110c6025806b2205051e03581bd028d0cae36387950d2e0c1e0d88065065e4752165c72d0935094e0e0859903b908b62cc81de845707042c542138b0e162425b854883a31d6437f41a1865243f20c7c18f1e1e0c9c7d1418f865e0c9478d41778e021c8a03fd11300f101ee3cc869e80f301e403d808f004218fc32081bb031e008c00d9085197e32e404581bb2216066c0c8912921b6008465a8cab238a329c65482a300c606d4020807f013a19e43cd868104a6330203fc02104f609fc8f18cb280f301e415a806d00f6023c31f86410376063c017822c80f318fc320807b011e06ec0c7801b0046040486d86170c160d54010807f00f232e203fc63f0c82023c0dd818f0036008c080912902c61ba486d80790042190c31f8cb1197e32ac19788f3085a11c4476407b80f6484403f8d2304260b0c69080670902074468c8021195a347403686170c1606841e68d1b02ee0efc67c834f064e08ac50581ef0482344a0d0c021195a03f49088d17055244d4036866100f2344c00d80370096014413e82cb199a347c67c80ed08ae06d40d041d180fe01ec90885fb042501fe03f807b03a235b40108cb901fa48446ad8d8b00da190c33080791a6a0a54026804b230e014413e8cef19ae0c1c6c341d18042074465c425d8382167203fc25d01fa01ec036807e859701b40de833d02b10976218837504ba01ec90880210c7e190465a85fd0656113c50e8b8905962a2414a81ef0895113e01086d320bd0cae03d844b003a484419580f9011a008465a806d0c7e1904161844b03de32bc14a827d015a2a240e7907120bd112e161843780da08b2195c021196a32fc321863f0c7a190414b8ca704fe2a345448471065510c612e807b00da48440108cb301fa35846ab86430cc201e414a804d0096461c0288ceb19a6469c6ae830788e6064c22b898684bb01ec2fd825d060e074615a806d24ba0742183c021197e2ee4663425d820201ec908806d004232cc873807b00424844659825d02020ad4203807b2422) (ReplayFast.packedGroup 6 0x641fd846c812f1eec27588270c7614446c787df0c5a0bb4046802d003202442a883f7012e210c40b87f310b6213c1f2809b094621c4751825910e5025e2a88d8f005a00641fb87df17560234328880f012e1fbc04cc84b107e026c24a885d07ce3aca04bc85501070234041802d00320244015808f07ee025c3f6809b108a085c3ff83eb040e3a6204bc3e5092a3d047958fd9205a3acc0d7810900c6094412a84010806026404b8720901f035c01680190056204c408881907fa08cc3fb881b101e0fac11084051f6d209e06c80d50126023c30785890a951fae69081230636366a3efc7eb0fbd209606a80cb1047361c2a981dc901b12541f290348fd71eec5d580d901aa024c04781d70fd620a429481691b4a209c40685250aaa20bc2c5856d196a3d142788f42901b075c3f58169101a02340168019011e209465d85571046026c41683fd1b6932ee6d281d70fd632ec4064da58a4635fa65dc82f02d214a406c80d5011a023c413858b0ada3a5c04d8da5104520a63dd80d901aa024c04788290a9a32ec2a385490c1e35bc31d4db79d263a141948e909b6b0fac74a4871812602442ee88710b3e0fac6d9c6ff1b631cfc2644daf8e7e1bfa238c55f08e136b62ab8da49b5716bc6d4c7570dbd369e046809105be0a5a40fc2e9061520162aa851f19f91fe63fc8205041620123fcc7f9040e207a6d2c093011a11c26cbc0d701aa024c1dd80788f771eec0eb8d969b472194328886c9b43168c12c85c69b2f1f6432887e8905710b429747df9056194441747bb81ae00ac1198bab1b2e1eac6cf87bb1b1e0db406580d50f6e1efc3d887d502d21f4c3ef8da10a4a07723efc7b1011e3be411087de9b43032c00c906106ae036406a808f1b42368c79b84ef0b163ce26d1c32f047246ba6d0c08f1be20cbc1e38df49b3f14842578d9d8c5e142a6c7c093011e153c6c74d9786da366c6cb87ba9b371eac3db81250f9d365e3df802900320db409d80d7005608cc065906101aa0eec3d887e907323b4c6e9823d07963b626cac4cb1b230c2c3a0c6e30e81363e2588548975703545d54d8d8eae16b26c5c2071a4536262d185ae8deb1bd4373465783da195a6c3c093011e12dc2a44d83807201cc8f687709aff18bc31d4d7d857607dc21b4d79a1f64542525c2b51ae128f65258a3d07ce28b26bbc1fd03fe187a6bac61f03fe0e2a6b9c089053e47d26b8c1ef086d35be2cc85889adb04041e582e49ad716dc2064d69821234da6b3c08b09061c6a6b2c0fb051a02c26b1c1c50702061a6b0c1011abf06fc0734d5d8202356e0e080e69ab30acc1458d5783e209c21d8c1bf07613556035850699f312dc67c4d538b4616ca6a8c05d1521353e22a84531ced353632988e89a970ecc32081bf1a93078c0ed8d478ab219126a1c4231fd5350607c8e7c99ab11ec20c8cd5081934fe02c814087630adc1d84835809220d269ec091057a039a346c421098e1a340394d3b820a0424734468d8d1a04a269bc063227505c60d78171244e052a69ac05d0069029e16e80a7052d34ce14f81eb04fa097a698c1c3022e0582697c1c507020af41d84d2d87021b12695c63106d218ea694c3a305ee0e12693c22106ba3e72692cfa7064e3c42691c5a10b5d348625185130995347e391875e9a3b16848cc41458aaa138209fc145003604fa68dc2bd0771346625884e09a2f14946864d158b5a344e3ae877887ff18fc32243f587ea007c1ff4d118dc60c22687c72708bd34362a784b109c5342e30285ac9a130bc41c54d078e721d842d6860309913416178831e9a0718cc2874d018c660d3a67fc4af09c933f625784e299f7154c67cc1810a8933de25287510e76132a67ac2d9248533ce09b831e832f04940cb4cf184da1762677c26d070933b6393875299d70b7c2fe4ccb85d60df2662c1f104e5063e665818f198a3eba674c5a30b95339e31e864499cb129429946ab857a0e048f2445d88ba1c9c3554ce380ca1c4c8be90e92302002c1124ce1811a49d266fc5510a910b5616a85ba99bb015c05741e590722e841eb81e499b70c5c02c8218996b32d477d4cd9a3421c3266bc40b19ab287c03a4cd3807e10542058a1f00e533466688fed08423f92668c41508363fa2666c04b015d332e0c78f24998f045c2274cc5865e0ca47fa4cc38a7e1aca660c11d05e2061a65fc0ff010132f60da832f22a132ee25b854d0aee150a65cc215042e0bcc18d4cb781de011422c80a0996b061c884811f0a8515be2d4856e996732cc23e8487206d32ce823847b207132c6294858a995f16ac30f4cad8ab61912655c08d035532a62ae8644994f1c5420440c981120aa41ba80c898df155c2354baf856e04045d74bdf83d2491c87c822297730bbc18c4bb586760ee25d8c32306e20eea5d7c3c905c92eae0148158974b01ac0e480e6973f00bc09d4b9d8072107c22c8073173747b404f4b97884601cc33a870f09392e4e0d38644971f072c0ac4b89803641825bec1c9056e0f1419d83b096e72d6c1db433180d60cc25b8c0e103b52d86155918096bf0dd40d8817096b70ee417b838a96930e9c0734a8d839a2a325a0c3d108112ce62fa80e6966713ac0ad4a9b821e0582380c7010bd92a463ce83fa86830d241a0861e951b0b148384a89813a049c347867a8d731ae41e04a8780f6)))) (q (q (ReplayFast.packedGroup 6 0x200e11e88029ebb01a4787c6910c893bd60348eef8d0219126ebcdd71dea3bbc2118eec9deb106c20c8ef49baf01a47878dd69e8b3d1479ccf3908363d3e20c90129e73402478dc423200d3be679c86449bbb37744348ef91e363d7420c841508363f447a790329fa33e4c78d4fb583da12b27d7c20b061e3e666d485b49f2700843224f5d9bba21a477c8f1b004a2eac7ae8423200e336c3d6c7ad1f093d76010903b083e3d748174f2b854e46425efc23917bd3c6e77c88691bba01a478d8f2b1f26394c728841d1eba39127c9c0691e363cac7c98e5b08223d747254f9380d23c6c7958417082639247aec6451e9f009c00b84df1e97155c1fb4f4580d238bc71a84171c653d0e11a884e9e57037c06d806b0c2a182c31f850b0b153c6e0348e611caa105c72e4ef99e3637740348027002e3cac7a086971cba104477c8e4c9e8316644344f3fa4fa199a79cc0df00d2009c835807f80fe1a0a79bce5908ae3722795c0691e363c9631c8e2e9e3721a478d8415083e166481e4f1b9bba21a42cc8021004e005c78d84191df240d278dc027002e40c477cc4dd1df20fda42dc63310b51e4606d80cd03ba078c0c881a5077a1e4475b4bab80da3f045d58fbe9e273e1c2118f849bbb37740348dd71dda108c77786391dbd37766ee841b08323c4677086391de937760348ddd10d201a42cc8f0f9bb6105c6ec4efb8c3218342854ef98046005c82d813c9db315042c347ad84721eb2769c2ad22093ae67c682391f8d3ab62ad8cfc9d43036c74fc0cd03c53a5e8038e95882a3ffa749cf9f047a3f72748c027002e0fea148c291042d3a3e05584749d1b0f1c0f14e8587aa10ca6b4c1af1ad137d62a786449be308248f34dd3841616d26dbc7a31a6d36d626c86449b47361c71747458ec21d126cdc5a10e91365e1ae87ac99af004c0028cd69b1f16842d64d878832107c7fe4d3d8832107c7714d159bae10446ea4d1199b2027a683c70f0931214e318836910a5334e2788efc99770f446694cb59e9e090c7cc4bab80da01a420b84231c25224e1f48f4c90f30c2c6d485ac90eb08d411c8e2882cf059c691487385d208242d08d230c5643c23ebc7d70f86145c3e848658f5a21943dc4151845243fc0a8487189b61912436c2091f0121a63eb86510fcd219611087dc90c70a2c17248618aa6191242ec74123dd216e17b835490b31f743e184050fa1215611e82391eb9214e036806b05de0d423a4c6290e9213e2428c53b088d1a1e338871108321a1a427c2a1095921363328224909709e417b8386908b0f44209840890870abc112483f828204ec41ec55d09c120c624b88310e6120be00f8027005a00cc82984e4905b038c06981e29053034c06885f8904f1194412c3d7088d206e15280ed230114fe29f83b4903342e411948178a5605e240ac063036e47d2409c4b910230f7c30f4701854e08a2365c25f0e021b2a407c48f0b9e0f7c22448018eb61d4a3fcc7350db51fce46f8893024a25323f7cec71d9613c475c46a980da10dc01580e6832b1aa40ca47eb8c8219123f1c4af0fbf18cc30f47d987d218062d185ac8bff17fc3008d948fab0f9c2d647d3837e34f23e4c3e91a0d1efe2d085ad08b61eee39487668f6718cc28247ab8b4634542e245838ace14ba2a3c5a30ebe1cd42e2446d81560a5a201ce0f1f3e10547d044019f223e8c2e08faa84a3168c2d781679a221da204cc3271e95020e3df87df01061ecc0eb87ab0f7602645d5816702d2023c0468db7013636b43e441678f76100c0b382590fc6100431d82510a9a1f52200c093012218342ee42518faa024c04785990a8d059e04c8bab01ae035404883bb1f263c4c1948fd081071f7c3dd8bab011a00b400c80990106059c20087d30fd635fc412851104a20fdc3ec885b1086219442784a507ca13242c18737215614bc22a846d1f720ca47ff47d98f76020c20087d3005a006412883f700561fbc409883f1096125442e821710020f9c3ec47ef8f762eac3ef8099010610043e9802d003209441fb8d970f661fcc41e87ef07d621123f9c7ef07ca0fa442847ef803200ac10b87ef0ff21fc65c983208fdf3d9c78283291e991fb610385b48fd7020c430865110c51f661038f7c8b073a2c75683291d3d059e0418093011a00b400c808f0ac6059c6c788250a8e160c40a88610fe221642a883f7109a210404d83e5092a3aca0b3c16708011f4e36987d28803035406581dc82cf059c200855f0f7602643ec87de8fd3088416a47d99756035c06a80930776063c3ec8da3085a213c2b388548fb321cc434856710f1059e3dd80d701aa024c04885db0bf6059a200cd970c89059e1dd83cc8107020c0b385630802160e049808f0aa6151a236c46d1d1a114c745446d88aa115c795416782ce1f7a128c55f04a1059e27587bb01322eac06c80d701aa0eec2c4816708070e643f441679ff63ca41948fb4810713ac06c80d50106160c3ef87bb17560264200808f0806059c3ea44039e7e3bec1948f3888031004432856d10e910062b2856910d909567588e8f06523a8204cc0d7012f00ac119408389d61f7c3dd8bab0126023c6c78827012e151c2a4856309421874128880f0c760944046802d00320fdc04187ef0132216a041c2510a221f643f5873701061d0c41e84f910a50946049808d005a) (ReplayFast.packedGroup 6 0x1e223c3c0390f0d37de0fc8df69a8701746a14bab88f22eaa4bec1c712f91e8e0e387a29d1f157c7474cf9837a056a403c1cd100d1dc62a98cf88ed703ac3b8402180421daa7a1c63f0c820634018863d2212038c5d081c500f1037e31e80dd00d6009c31f80df174201b48d280789e830bc41c2453f838e14fa661c1c719851ade15d86b69e733c4c0588f33803a007c798c27301ca1122797c5b710993cb60c085450c3a0e2a792c0870112332a789c0d101a609cc01984489e0f124415f80e69df303e40584ef5850e117c368872a9ddf082c1434ed983de08ca75bc5250c753ab63ae85ae8f671ecc2b94ea1856a08c274fc2070496348c74bc7610d7d3a46017801b0431393e087801b006238761fd8ead07f137de19a822e9bd307bc1174de58c3a0d426a5c3c71a95375e1788386909b335c4264dc1892207342c3470183da1c026dbc059028536d61f58d529ae715542714d6d87160a2c3bd4d4987d60fa45154c4f98560f9c627453f823e14fa666c0f71999350e1458cdb83e2085a65ac4b10a892eae1e98453086526561c583ba8d9f07dc36747a7996a08f43d3498b81fa08324c2c1bd01f245ca4bec48d1db125ee2d384430bad243e487897b130a08244c5497b840a081c4ca490f92f6260c105897c90ef04046a4483f803e0f5c40982ef107d217e087833702b1210e13682948f531834309861921721c8615a84368523021c08481af0e4104ae2db884280bf01ac148805f02561ea420d84191e611ea603580690be237bc2098de90f5221a242dc55b09cd215e2088e5c80bf017c148c6390521200e25284c88faf07a47a147a38a8206223cfc90f0d9235ca3c8c3231a5d017e434812b00be106420d84152066336c7c9405f90d204ac02f8413082e01a4724879109e2048c3e88027002e20141fd405f80d204ac72d84111c96017c66d8f5c80bf036c0348791052204140958e5b08f63a7c03680691c2e017c1e583c71c52390415080f5065e06d43d1914686ab183c30e8354852304ac3c8806b00d2005c012879f1bca0414719847b0fae06dc27b88571c42200c02080471b820a44700480380d21e7c3c8806b1bca38cc09584111c5a1f5c27b88030d2a43d4748806900d63794082812301b6033426181290322077440287d090af01a40358de500da383c15080f51b6d1f5e3cf80690fae3d12401c79f00d204ac7a2879100d63794082850d0faf3d0471b47a999b619123cfc12b083201a433c8f4510063a5a38ed019202217047ea450d836e13dc0a5412b825621a42cd8ef48257143479c850d0e3a18e40958d431fd904ae31c879f0f22143401d80690d02215c082812b175611cc33690f510be03340138017015e0fdc0c887a88257215c08280f100762eac239866b0cda1a4c8d090f502561f5c75a84231d6d1f5e01380170fae11441fc47d7804a027c05081931d1a09ec13f87d71e6634b47ac412b802e0094748821909860c04095485780d63cbc2118f2c900736d474847d780d63c1c7ba810519791e7e28686390fad1c763cf83cb00d21a04401871d1d41200e013801707f21f5e3eb8423084240b23ebd02f083e40ea3cfc3cb1dea036c066855f0f3d1ea626181288f4f08e47b0450d80d21e4471787d700d2200c729806b1bd604143d48e511d4201a40358deb078e38f40da806d1c260f2c71282a1065e1e9c07a8857236a14340428df7033a371242bc0690d02037c06d847d08f2395472785870a6a19123d4c0691006394c0358deb020a1e9c2ac8eee8f4f01b40348e1300d637ac06d80cd0046094c0ed8e5507960f1c0db8e251c7a394415080f5065e11f428691b51bee1e9c3d4885b030d200e03480db019a009c00b88030986131c72283f710ae3bd42ab81dc90af200c2618027002e01a42638e4507ee157c77a480380d2048c40188571b8a1a04066801710ee02bc322806908d2394420e8e4490ef144409187cd0fa2157467e485780d201ac6f5810510ae37dc0d788771bb9215e020806900d637ac082806d1c26037406d802303120ed40c881290d161a3c349867b197a052c71e80bb0702027470e827b04fe35b471248038a2201ac68688570a0e15dc43447d780d21f5c72888031ca610746eb8e449bbb01040c981289baf3bd466dc027002e15547a5480380d23c923ebc0691c5e13ac03487d70c72394a3c8c791100601a466d8e2f1c5a104471947ad9c2638442088e148f2301b46eb8ddd083e3efc6ee841f1bae00843c890071dda1eb40118017062e21c40a04e8d850602826eecdd710061e4431c8ffc8e3b166c32245718ae21c7434e4dd78832105440187910c723ffa6aac5eb0c89200e4018cdb8c721e4242fc4690c89200e03486790c8a1e4426c8e908f231e446eb880301b603340d381dc9007008c00b85590aaa04f23c8cddd0ac63554036806b00d2009477c8f451bae1e44401848710be38a472d8def1c2e03d415084f70f52336c40a8e0921d207a411a8223065e39042ce80db019a3a3242fc5631aaa16743eb480380d2158c6aa806b1ca2394c6f5858f09de167442f47919e8a158c6aa806b1fb22eac3c884231e5a3fac27788028f232eac2b180251fda336c789859d0f213f662b18d5500da01ac20d84191f8e3cc47f7848700be06dc27b87a91fa303c411e82a10e3634dc335800300e1)) (q (ReplayFast.packedGroup 6 0x2b5e57e865315ad273656d865316490e9e22f909f0e490a1e1d382870c820ffc4e0c9c10ca219142a689be850f0e9c29c89cd050e2c0663587eb0a9a1dfe3288c5c850f093c3208429160233a43bf86d10c8a1534687820b050e026c61a8651185d343e554865115412c0663286510fd6153462c49cd874e266658487eb0ca2153458043a78a72093c3208429074e0ffc4cc89dd0c8a15344d9c65113a126661ff86410c8a15343798ce90ef21d744c9890f1b69264e4dc865113651bce4ec86511399165632089990c8a15343288992874f3d6429c8f311e663ce4789824f0c8210a40c881430de604942ca87eb0a9a14ec1d390d317020fac62386511572082c04d8ef4988f2b0c437809b1a1e1b7a5c0cc470ca23142437cac310de2e02873c6e306191656092824f08521fac2a6853b21a60e9c67487790efa1b743ae873b0e5243741f58db508b6133c104820b0b2a27b286ed0c50ca22d744378a9ca18b2a7c5b1886f84161176174830c874f024c2148c4308ba19444378ab701363a0432586471cea3a0c1d283a7091e039a22ed0c5157e026c740859308ba0662621cc430ca23132379d0dd165619142a686f2a1bb10a4322854d21aa33a43be872915ee0fac22f809b21b729f43288a7695ef2bf43288af6a1ab2c943288b18a1a70bdc1d18386a18b426c64b4f598a723c4c8628449006609cc1598f58a1a3153432250c581ca430e1728fe89e6300bc0188f308b93015405745398c8217241ff85390c8a14ec1c4838b05fa0bdc86890c521860ee2868c0cf01c6112400f80af04320a62867c7670ed21b8c39f89a90619431606880e505b2112414b801f015d430e16f8fe9052a0a5c02a80af01a217e467549a98c0e133240fc73f099d1eee6da86fb8f76117a29cc53921361bec5e545398b920ffc3208645213614e429d86fb103e2fa237dc2df1fd21bec675481f849e10a456c8be519d21de43be873b0e52430c40f89d30ca626a240fc1250852093c5f28ce90ef21b7413490c5219a433c5a1881f06b6289a867c6531fca2de2866c26904ca0bdc42583af20a143161ef85aaa187195432889af178a04941f590bb899e165422d509f8eba16b284dc54d0fd542561048d228f7f12543df503787d6426a7f6c3eb206d0ffe2a983fe8b9315442e48f2d17cf172484b8fed17ce1fac233829705320b64748909497cf1fac2338be70531425e2a887eaa12b2d6c07181c5174242648464b5b83122d6a5f3c38507120bf45f382189fdb190416f8fed052d1ece3d98506a0e30bac2548d9a9fb318b47ec50458bc6411282cc56d0a5d3fd607183b898db15a46364be78036007c0c480e317412f8e3bc875d0c012f6e088813a8b933dd42e4855f01561d4c82c9095076a425c0d547538abe1faa2e4c5c920b241c43a985fd05c2076a570cbe515b22fa42d18ce918aa1de43ae85af041228cc32a8a228ea741c467545c98b9219047fa905717951ace31790b30a0a141c25c84bb1742173607181588b930994320824f1fea427c82b8be9085217242e686530caa321463c89d3094a049464d85a50b961de439d84cb0a2a30822e6cae109461acc5f58bdb0ada14bc3a9875b0b9a2f9a359c651135e2f8c09290528b931acc28885c90ca619544b745c9a1422fac5ed8891094a172426546b38d66141a2e4c73d0e6e1d6c85585c9215b191c29746b38c5e1acc31d815706dd42863288924a13f190484ed05715b1425e69f8141053600741598278a12b00bc018827901ca2e8282cc0e101c64162849c1c5076d4246018801f0281423600f8218a11712e401a50858a4641e6317850497a716943118bd2a0e71cfc3b35071891e0afc82c505f88c6191282cc27900662e82823c4a50b4a188c2e687790efa1d3c3aa82e7208e339282ac1c3022e0622829d04f215a3482823c163070d33de28c8cf70b0541162b6904494cf27746358a67194a411c5c0812504423af2828c6410c3e0e1c31883b8a08b1014822504794ce08246515039824a2262409c3dd00621904317850f10260bdc0ac4583894a160a5dac03505fe12ec30f46b38c5e18ec28385050c3a1acc5da838698ab168c62a87d89403280481bc5a318aa16b280cc125110928065008b13164a2c845678ffb894a16943f4c6230bc61fa2168c0f505a13fd616f8fe91742007c7fa829b04d208627fac6411fdb119c3224fe9891e17f2689c2dd0535332e58486511601317e07081e297cb2f943298655192d2f965f8865117c91e36665878d23cd315668985ca97a73f642e64bcb9796194c32a8c5e97972f2c3288bd0978f2f1c3298c54979f31ac3298bce8b9b16942f185cc95c32f643288bd295b32b8458f865315b12fde1f4909c97d32fa432991fa97d32fdc5f44fe586b2207a5fbc65117ed3f663a78778912304944484ae18caa19445704fd583ee0aec13c4f938a32144c4954f758aa20ffa7aec1bb01cd3d6615f85fc9e9706ec0c3483181e620c27a2c05d07f103260d880c88d0f03cc34341a1847e068240dc08510351efe1f387be9d1b03d41694cd581e63352253c47f094d042e079810a8d6303c43584ddd820e3772021c0431d19215611f8854902f06cc40b4d6b891235aa504c0ef1411358615b8d609adf07046b74171821205c25cec0ef17391e3e154878e8f1712043c547898556) (q (ReplayFast.packedGroup 6 0x165602e83fa8b272dcc1c445918e4a116a144d04f187506661f582870e7a13220a1c289033206440cb85930d9e164432881430d5e04942ca88931072113407280e31fd200cc018827303120f241c445958b2a2ddc10582e914c20c3436f87571b163262357c19114f62c744498839089a2bec0698033003e0f5c1f5809b0166086c74c82071409050e3288191032e2c8c55e8c95024a224c41c844d1896034c2478031003e026c05981431d06191c7404591885232446518b2b094a049443786db0dc242ac39f852f099613342c883eb193a224c628459588522acc55c8cf7152d164e1448199032e19045f483a79dea415c41c4289832e06445f3844d006220e407280e3091e33ac4da801f028606241ef83dd033219047f490511026433414582e70c222064144865317c22fbc5e08bd717e6129428a856d1b350a265338b2a8333065c4e082890b26224c1d385950ca2049421486cf0bfe06642d1820b134e0fa460b84a516a228cc60f82e90fd1066652e8205033117fe3288aaf15022adc25282e90c4e168c37e874f0eb61d4485685c48b2b065c4e082890b26224c1d3812508521b3c2ff86af0b46082c4d383e91842165460d46af8852325c6458b7b20a612941748c7b0d66144454e8d948bff10a455a8abb157e2a1425290530b460ba455686b30a221abc26585ff1b5d16562d784a50ebe1d9c855873f0a5e1644265459393820a241d381250c82164c329865120ae2f9454785a304161b3418686fb05d218c45a1459393820a241d381970c82064477a8ba1006600c400f821b0286415c0928be5139a082c7668ec90b2616545f549cd9526195455d49c1851206440cb80931072113407280e31fd200c40c489cc86ff034c07282e485130e9c0c8819708522f9c41c844d01ca038c2478031003e0f741ef8ceb0312050c4da824f0512194c828881305ce0dfc4e08c55177a2efc2518bd293832f748238bec8513064441c80e5089a00c407189b5049e06241eb83df07ba04942148813219a27046748c550ef22d641448bc29383313463d8ca1184e10141f28ee29127155c3f5477d81f202b21d3c191032e19044e08be7213a0e9c320909d032210a42f0848f17420f741ef89cf0b4617143bc877d0eaa224c36788e50ca22b345888627094a14bc3a7856d05ce2c34317861e91272e8400f81e503b202b21d3c6410bfa273c10a86450d9e155c2318ea121b6224c32889ff16360e9c566820704423d52449ca0716522b4c57982070442224a4e7c6410c8a155c86a49c18322065c04984291072113407280e3091e3fa401883dd07be06244e089cd9dea27161e490a484ab026c12a49c1831233ac56b89b520a2433412782e7139a0fac50049b98aae16724dac1891369160e62e8b150b062c6a4dacb5b071126be6c884ce83332dd464982e9033231724d3c125219e354a40fc81f0ecd266610489f28d9f0bdc69483a30c620dac367834c932718c4905498f87d616b24c4c7790ec616e2408c6df0eae348a32fc2e90c56197a395c5a30b5e1cac62d47bb85d20c2239dc5a30b5e273c395c75f0e6a31720cbd097032d1bee187830d06ae181c31d8511099641cc2d746cd8b4636aa2cac20b14c60d7c18786df0eae362c64d45398ca625ca1d3cb1f0bc62c6a144c6dd1fc90a1e3ab860083331de436e830c832f0a1c0cc8641032e27040cb8b01032e14e4320842913320e9c32885950b461bec105872b01363ab436687790512171416385e10bf91cae8688c2e8df743446874595a1a231621d3c197085214e44cc8c351552319404d820b18120f9c37d8d52832f0a1c0cc8197074e2774328909b13a1117e4dc8c5d13690e9e29c82870332065c2ca864108520e9c22f872b0e761eec2d1820b07d636d43af87350b8a191c10a83f51f011eee86886f28e7734a44ec89a504160ba46da87690dc640e4186472ba1a2264a22fc42908ba117c32989ab0b46082c1f58ef51b6a11243af8033003e0f5c39a821b1f02191c2e2445f88ba27644d78ef504160fac32a84491b6a274c019801f07ba0f5c3b3821b210a3de47c0873f138a128c27684c888bb26e432989a6874f19044c7865121a226220ccc5531e59065e29c828703320e9c092864108521cac39d809b0f76194c32888111a522b0c10583eb032e117c2a6872516ee1b7422e4ac3a1a23252408cbe917de15341f581968f77049465183eb188e065c694854d17d11cee3208ac30ca2434455c472ba1362e02356c3dd10210e9e595865121362c720ccc3a7024a0a1c29c84290e56066432887eb0a9a14ec1c582e705ee1ab404d87bb16ea1cec18586df0eb63174649473b86b62972356c6511886437410586df0eae354c1f48bfa83331cac2148539050e0e9c09287eb0a760e2c17382f70e76026c3dd8b7b153a0c2c37086ad03312a761ad8a648e773134862820b0dbe1d5c6a983e918051cae2148539050e0e9c0928a9d0fd6153429d838b05ce0bdc3958651156e2a0439d830b0dbe1d5c6da89ed841227b239dc35b13d91cae55f8abb150a0fac357830b0dbe1b84393873f21751abe1ad89f2832f049422f87250e561cec35784cd032e12840b18544953b2a7c328909b15391eee10583eb0f753bd607280d3218531762d285e30b890e9e29c84290fd6153486a8af70b460fac86d809b074d) (ReplayFast.packedGroup 6 0x25523aec75d06b20d7c44f49d38b46171a487c6411aea1caa327c553030233ec2a4864f121d27460c08cdf19f610f43278588939f081c44e49cd844216ea356c48f0d5a2e82400c8010b89130601984c0939713348398600938f082c3dd45198a3211724e2c3eb1006270683985b4936f007401789968ef70bc41b6877a8e4f25143938936936b194457b8b2b0e4e2bca4d3c9a7125126ae4d5892e9367046c0ae49b1891a20e2235c42907c211aa4d6d0f50e191dee3bd83188a6342ac29849ab8a2a255a4d3c517128d265e0a0893a8b070ba410285829323015c0d5498d8716346c1c34989891a11224c1c1f10e9d1c9e252842d0a320f9424a84c908b61c9c39e493b9df206aa327c0d50c9d243e24685889127017c3e1486f8fd20e12436c15b0695206640c8b170aca2c3a40cc5690ace2c2a1c4c387071202443f44813811e02441c4480d819603540f147e985fa0bfc01a477f811e32aa3aec8e906b6228a2e6c8390b9a143a3a8c95d085a24ea3a7c2b304e51d1e808900308ae3ac2357c4af0a421382327c0e1039a42922c9c3d708990e9e257874e83331d1c3a84143828606642aa87ea833306644b6865112f10a262028f868333050c0cc82878aaa14942ce4199828610a40cc864f107211342478033003e0f741ef83d70e9e1bec10c880d050e19443bf83a70512320463a8c1f14be15b41f3886c8513168c62e87790eba348c2d6820907ce28ca143c80d0b46164c35788130caa0a246278c7d050e2642144c81919d61fa41058ead126e1d443df82889027312464d8c791842298c20283e704123de2406c81318f6309c3578c970a2e203240ccbc30f7e2f12409c651183a31cc649904518fd20366458c7b1942309c5bd8c970aca12a42d282e90e911e862b38c6c874f2bac58d83a716191dfe61c8c45074e2fea3b1c20b13d91d3e29090788e7700c400f813a8e570e2c1c382bd04e51b7610489ee8daf08f471946b3841627aa10dc0e30435193e2ad87ea8b6715b463945618c360e120d1c6dd0eba0c340d185b2874f18942d185e318ba10144c442e787ae092602d83f88437034c0ed41a387c2048c27341998286153c3f541978a9e12c402e805909cd050e0cb81430332224c3bf8c6a832f050c0cc8c3303462a9c5838197089a0f5c1ef83dd003e00cc41c80e518c6086c10586fb16ce319c1198c07149a0f9c40941a3832e050c0cc8839091e33ac5e7419985ce06640a1819703460e9c44986cf0852092424785f9174200c42b042498bfa0b1c68782490ca23164105872a849331945b48c69149e082c691835b04423a5c12443a785ce050c0cb8641074e2f2a173c1990d661faa0d1c1990286224c66541998286065c2148839089a039424780330062007c1ee83df07ae1bec119873b19d609cc10d86d7091e33ac07186410852191440c8651034631845528c051862082c1f38198834716942f1862318ba1de43ad875d0ec61e8440685bb0b72075c84281a303120b9c1c4874f071e193c2798b650442291a40ccc65186a2aa45b48c0918d2293c1f3820b102708847a6480d98b22a846c58a488e77065c41c844d07ba0f7c01881430df6038c07284290fd62f2c2ac9085136a06241279051178e0b9c39d865317922f342548bd28e77315c6328b690952168c7ec8ce88df7190417b86310c3d1b5e5848b0315ea2c145728c5d07ce2f8a2b0c0e1074a0afc1c487530311117e3ab8d8a88bb0fa43ec8db10ecd068e2ac8189071506667c186471f01050e0cb81a30332050c320845d074e224c36781d7107211344cb898d13ae26dc2478fe90066007c1eb820b07d61b5c10d8f791f063d342db89da88bb065c0d1819902861fac3598559107227742478ceb0ca626b20d1c1970332050c22f81a313661d4c2148839089a034c0718033003e0f5c10d906108b9068e21489dd0ea6068a22fc197033210a43f586b31072113406980e30066007c1eb821920c2068c22ec45d08be158437d873b0ada159c4098c768e773e0481a90311c9a082420c8a388df70fac1f48c008ac332546258c250ace203222fcb23163a2bec59387bf15e111766448c83187e32343df8c188347328c64e8c51194a1efc61641998346224c0cb81a30286190404984291072113407280e3091e00cc01883dd210a11741d382730d9e075c0c4890f214a0e2c1e382e70c2218ec28885610b4616bc3af873508be0664379c4a5094625522b0c9a113b2271c4ea8ffb130511763f58ceb0ab226d422e824f1fda276432989aa8347050c0cb842903461d4c5f385608b070d6c18445618de6168c48785af0ece1cfc2b086510e7515864e989cb1362129428c83e90991068e0cb84291072113407280e3091e3fa4019801f07ae160c21b821903463bd436785610b461bec32885ff041616bc3af87350b8a31743238c4507d63e0237dc83901ca024c21487e9041616bc3af90ab0b2633940b189c48b2732146208c1b0f7e323a2b0cc430df619442ff8a5d1926307410285e307ca3e0a0d1c7eb19d61584570824f0532068c2c947e995762a6456087bf153d1bee64b8c27189a29946508b7b07ca12541108fb88d67157c5f345838d5e1acc2c1875f0c021f641f58ae28b0742ac39a85828d672c6457c8b1315da2c842b384950bc64132357cb1f164a2bf459487bf15e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ce01c8072984f006c613437b85da0dea618c1c7030d30be0e5815e985b0a9486b8b64984f00c41fc4c2581120a7c13e90d8983f3c041928efc8e133a1c1928e888cfb1c2433e4af1822e2bc260ec21502923066177836700b20c6a006c00d002612b2603c3d7131117ce24585f2980b043c0ae4bfb858608c25f9c1c902bd2fbe078879300e92fb623c849887bf18642a2854907be26225f5c48d088d2fa61d483cc97cf17d42ec4be38976142a5f0c367216d2f761b38bb897af41dc2824bd380ba2b825ddc65317752f3e0df9110979b018485f47f78122023414987f6908b121c4224bc988f613c4422427589020f5420441ff84ea09c40ff85d6978f045c3d1468d80761a3241dc1b710752f161e88413098e0fb25e0c54f19692efe1978ff8970b47bc3a08d20970303c403a4b798ba611225bbc06d00d6186c306835096e7383c2db8e2e96d7347c2de4b6785da0e44199456199e209b42b0468788f61a1a5b2c2a51d19120e2b18482808703b4021483f8a9e34621eec3dd107d2d7617e838485bb107c01f807285af0b7416b80e696b71d842da4b4980b60fda5a1c2f506352cf615b91fc96630ae46ae4b2b814a344a593c1550a152c960aa83509647183c308812081ef03dc0584b218726239a58ec44d00f12c6e88d80789617034462f4b0783760ed20a0c05b02812c0e7ce82391c552c0614c829b05b209e257ac8b7153b194445747f98bee2bd42fe428584b20a123fac5a50bc6096454e87f90b8d17a633787f50bd1266e0df899b03c52bee047809107152b860498ae095f3161c4be81cd070d1f7e31f87de95ef2bdc7e78eab05023d8a57bcaf704fa0a0c7544af79d3609fc7ad47df950a1f7a10ec66f00f2087432c42e58196035c17247df896e1f7a57ac2b3057217621bcc25906f12bc60e1815a8feb43bc3fa827f0ccd28260228a0895db07c413b4aeb85e20c6a570c3d700692b5e87582c523512b36082814a95870b7c14d4ac1858a0eea55fc50b078e0f2c227807900623fa45d04483890632ca55ec2bd04f1087631e821d1e7d2aee2e0825e957341ac03c4ab587ba111a559c351069a07240ad4aaf9c6a3f8411e8fa68c9f033c3274aad858210da0bdc17b037a0482555c4f71ad12aa617787de954f0dd445047958f2a0d2a4dace271fce10547f5417f8aa612fc0bf89b5154b26242a449b58aa626d42a2844902fe41f2519c65114652a861c98b2c944300ec0394a17942a28841c88a28940b285c9288a0a90ab281470088551e912a7e7f18f7704fa3f5a54ec20523cd2a661a88a978236187a52dca4f1006296a27dc4fb09fe41ea549c2f305ea00d2542c2f9150926c603680dd13612a3e41485fc94cb13f430f4a0594ca2812542c2fb0069285e1ca8399142d2a060328fd094f705642834a6783920eda532c243046a383a530c1370641297e254856d09f111c6055847094a30e4c1ca8b30949b0e4448849d593aa25842b68956934f3e4c4d34a4992ce291e2b2895e940b3e5c42a8e2094032e141cc8b3c93db1d7444e49db8c62276a4f5c113022a187a4edc2fb069927460e08588936f0d7c49249b58aa6150a064c1ed019126c603580db076e0d2a4cccac507322b521d2c3a51691265e31e8d4692bb254c49b851512bd243e48b89130a2a246221dc90f12a1079683781e5087641da487c95d0a2a24d23cfcf9906111dee2858b8f0a091de606880cf077117162d185c48cc7123c331475583021c9e3208d468e4b128c52846ff856e0ee2327c0d30b15191e31c8f168c4f157427145ff83e242ba2e6c997061116464d885cc8aff0fc4273445b80ba0fe41d3c033042d084e14f879e8347068c4b44181830225a40c081a38ca225ca0c0c90f03020e9c22d896d03021c9c2c0890f0d9e084c2ae845b0c82168c82d814312c223742bf84a10c0e12a45558c791872082c21681a30ef21714323864e8aff15fc5ae8a8116f22dac216820b0ada193a2bfc5a305d215fc37f875512ae24fc4b7842d20b115fe313862d18f1060622d818112d915f63a084cc8303243c3bd87530302116c36783f512c223744a5893f085a26dc10585ff157514c629886da88b7243c2c883a7121e164410986510d9e1904393905b11ca259c4bc865108b62d8c5b68b59085a15fa22dc5a30ca20ba44cc894505d2168c328842d092a0f9c2be845b13d61c924ccc6511806276c60a486184162662393c90f0426060425889d08b23194448786410ef6218482d89b512ce1644328872712f116463288d0f18d630d4604820b0b4610b424a83e71d5a16424dac651161226d458b48618c8221824edc42d0af926de25283eb085a354c3af90ab0a5e158c0a183eb085a08547bd49979b52354a487c90f0ca61dc44b7490f923a1dc632886551249193e10a8f8a8aff12541f3904f19da116a2bec62d0952276a109c2f1026e0db418d41818d9e19040c085530c9e18bc3b884b70afa15fc109890f05fe05644cb46638126198a395c3e91b650e9e36783a68d670824359464f8302193c30e872b0962154c320905b136d27ae556820b1d590e9e317855d095e1484271812f074e2e3c28547198e321d9a4eec52119f9265e31784490a16007c29089968ef70bc41b6877b03360c6a4edd0a7209d26664cc8a7c93b30fa461a49d78aba1aba4eac5670ad2) (ReplayFast.packedGroup 6 0x3aa61e58e7290ef053c3c4c3c50771103620681b91cea0f240a78cc910ed103620c8f130912019c155808902ca1c6c34490830cd61c5420685b71cda292c7508e6b064600f403a8ea91cce13dc652883a881b0224155848900ce3c4c8fa90e90d121c5420c814f22fe3be42068e6709d63aa4736878902bd2aee1558aba9dfb174c414414f9cfa053c23e8efc9a771c3c24b414f9cfa3c4c0a78e6d035a06f40dd81bf1a76399a789c0f307353bd62088b409a7739d47348d3b055a0cbc77a4aa79aee09e24f1c0f10737262c6dc42cd81e20efc15182cd073609ec13e8e6f06e21ada203ce6f1cd639c4149827d13c5053e0708437037e39d40dd8e69029e07e40fb8aa71cdd053e4c5814f037a399a0a7cdb9080e053c77ec1c11d01101e6dc80cf01c208cc34f81ef1cd6090c73884071b7209147398243079639c20a7ce7909ee06b4191814f21061a1c73e4aa7871a2a9a77cc4f708193bd604391669de31a7c0448e6e9d630c8c1194eada0c236e2755c1011ce13aa615a8a4b0462389c735433182020cc21e9c47907a610d274dc37502f1003e0da8063065e05448c091b52392003c11441518012002c0a84d9b81ea0a7416082bd1cda39bc6ba8d911cd63cac8448d9a9d33399c74bc3451ce92a5e08c8a969d1b11ec73c4e89878a201a743c4eb09ee37aa674c1b7036633a272dc6930d3e0c8c1a2814f1ccd162623f8e7c839b07342e985890b15392e2df827880d301a407f80e69b5f106473e46ad858607dc2e986ad109636bc62842a981120aa48c04e27848a08e4739833d1cd934d63ce8d34806f01b46648c3900e239ac01b81ef007e00d43ce8e769c370efc0da8e73067a399a698c1cb02b533a67338cc71cd12f166d880671ce203d4121803d00ea19ac88a911f178a39b415081e91a96088c74183230922123c7408e7b1ace09d40db81b309d6399c6988e68978b36c473880f5048600f403a8673228619ac88a84771bfa3a0c248848f1d0239ec045827509d613dc7338bc515e20d147348e75036233a26fece71048603d41528d7d059e09f47374df581fa35046dc8db1048600f46da4deb82c2399a6dfc1bf10ed36f62df8d331cdd36ee00d90649b6b03cc03a4db1883210446dc86a11ced36be29d87ea9b3709f411a82ce8d970aac3654d9581123ed26c8c2351b0739ac73e8d759a9635a63308db89aa716dc244917d2392102c009812a9a9703d4157823d1a43106462a4d1b88f639f268cccc90c89344e6be8e6e9a230b1465090ea97e3113c08b8e69036239d41e387791a952ede2db83d10912103a5d9cbb31c9610648194bb38822105472d4b8b863242dc527c0590279286e527839314352d1e5a38bb707222dfa5a2cb7b17e20e445d94b35966a2d141cc8b8a966b0e541c98b34966f2d1c1ca8393166d29365908a4d12492c8659088fc9a1f16842de4ca39946254a684ca851a0114260ab86330a1133ee460887d024a22e2297c4a90a5d33de6a78ee699db33b477884571cf933b622c84531cf533a61518bcc93970fac25189ca99cb03ac6c14cdf99be12625f6c45317da170466fc72f10d610d23c4c3230f112fb62298bec999702344008298996b2274454812510f52e5e0798b969967482424c4cab9afa292c14c4ca5802210220e2c38b038a0e12590cb2111d1328e81c88e49943186c2e88994993b194445b4c99823a061a531c65314c525764ae8653121d2a861ca8aa097a32da45d1839117a12f665d48b6d07222f6264ac9371927194c4894c9186b6229229ac4630a6a311a647c01d00660fea646c8a30ca622da3bfc1370aba1dfa57dcda715f6060430d8c809913023404882989003006401582188a5f10b4400852e85030a0413f8ec088c3026c2304c8381aa032c0f185590efd2c6658c8c831b7609f46df4c8384fe0a046ff45898b1215342a44c81812602442ee4c7789ba0fea618c091011e342258ccdbd1bfa0a0c70d44bd806212f466f8c310a8503ee14c80fb015d2ade8408aeb00b209ba53bcd7d0f52176252ec8cd110323bc09288809017091440549ff8a8241b20a6c105029927264ff8b19040e29da3b9c05d13920fea3b1c763156e081452e46698cd21dca63ac20714e1287e50f82748b5b43c42d64705a22a1c12639c0ef04ea11546884c6d836a2b32635c0f305b92f160ac802f0465223646c888d024a251a524c049178927564ea8a4912dd30b607a8c2c86fb0bac12c837c84df09b41378216939b18ac4e640a5814a0a6a634c20906b60ba41284c679c0e106c7c24987803a261a179c2f30631318e07e81dc966312445984333896e2ad2176c22105da0cca630c06118c1087614a821c98c3018c0338dea859b30e412182cc98bf18fc6fa4a8b8a9a15640c440f7809603da535ca8b14d608244f14c5d95720f5c03c4c5b895e33f4270805b211d316640285550a3e315e02d84e0905712a44154bf5822204542a24b8d8aba139a5a3cbf5171a0e645a34c5589123cba628c2bf04f12d9e315822116cd2a0e2ad84e894d329a45678205150529a6104820714d1025e04b80e6987300f461c4c4f862e1e02626c231086e0cfc85c4c4b8aaa19120a5c03901390426084814a989335dc1384c47891a2092622c5290311310e6bb86c4859b49141664c3f87f200c409d4c39848601c261acf430bc9)) (q (ReplayFast.packedGroup 6 0x2fc08183230d4e459a064c02f0192278c3908e708193058c25f802f018e0aec1608e6f1cea032411644bf9cf201940118029005e053c23b8489090e3a0c74082c30466039c17d8121097e12ec327458980ca399c0d78087017e040c8b3422d9cf201947338087035e040c05f91b509e239fc27b8e8100c647d40e89217221e2d7c3748191077a08b2245c7891ce1101e1c08e6e871b0e3403a438f847a2e041c6c00504450dd687f870082f346d4064c323045d019673c80c902f23a0c1618e6d057239c405f806513c60e3c08b8e69010e0dd468d921686eb03240bc8e8305720b1408c8117057e0e347348e751cde0dd400d80d11ce20b0c73683a1080e07b401791930f1e09ec10b43a1847a3ab20bcc0c9074239c415a8e6d00ca0e3c08b8e69010e02fc0bc85890d4e485a0bcc1171cd203241d08e71056e39d41598e6f06ea0ad473681ed071e039405f81030062464c887826302f216fc2e08529174239ea1d0ce79022e39a406483a11cda0b0473a838f010e122c6dc8061091200bc35286a31ce60efc6168e7c8d4700bc35146a5848e39cc351c33d045d122e06480d117110e861d08d911cf10e861c781171cd2021c1d08e81091639e42e8c9e30b6e1f5c6c143a18b12278c1cd838f00ca045c7348087017e46040a78e790b6e354c215841b064620cc73f438f8192039406881171cd2008c01481b303623a0473a8a8d131635841608e831b7239c47368e7902cb352c73e40c99cf2032474183a10052008c0a7816501ce031c73680bf01d2262c6a082d39b6231546dc40c9874200a4011814f02ca039c07480c91cea031c7368065022e39a4043811b023202fc66486a30b7e1a9473d82d3176e187c2e88ca11cde0c8c0f683c10d6a47248c9886b2302098c0b68f5485a70594664814f022e046408d80c91cea1a8c3528e7b074200a401180e701d239a405f810306920e3c1dd83b906e20ef41718e7105a61b5488788171d02140c06046a58b9e174c1c7861e8d47059406490eb1ce90e8673c80290046053c0b280e7019239d40638e6d07423a0c6c88e7100d236e411f8e7306760f143bc43a1818e39b42fd8e71047a0e6a1c7c349132905960648e75018e39b403281171cd2046405f84770d4e0e3c0b28e790d463a0c248848f1cfa3a0473d81b31b62359c1d046a39b2239c412d8db9047e39cc1c58b7c82cb39e473e80c71cda1a9c1c78e6f08ee032473a8065022e39a404380bf0206053c3518e830922123c7408e7b036605948fa86a521d2205c5d883c08d4707b423b81171cd202fc00d812b0b6e1af46ca871503661a8c74083d50be7123473d438f88ee032473a80c71cda045c73480bf071e06cc740849113163a0c73c8e7d1b7216dc6d8884d047e39cc19d8bf0871f11dc0638e6d00ca045c7348087017e006c664816523ea460434486a50e1645f40bb838f1d0617cc73c8e7d0b6e1a8c1e88e770eea16fc2f64775820600c4017827906e205e4294905f08991a8e06987751d5917ce08b8e69010e02fc23b80c71cda01940b286a50d1205dc1c78e83230245f4069801b1cf639e473e85b702d63ab21c7c477020600bc248848f1cf23a0473d852b102e0f5435140c9818e39b403281171cd2021c08c80bf020600bc1c781b10be61a9c6b686a5019211dc248848f0d1239e47408e7b02ee14ac40b83d506ea212c21c40c99ada1a942f986a7022e39a40d8838f018e39b408c8103006200bc5db8e8d019239ec7258bab20ee39bc2948e9a819317cc7468e790d4e045c7348087017e06c40638e6d00ca046408d8bb70d1205dc1ea85f900ca053c66485bf087214a47ac861f0ba203227acc5030b153a362f986a7022e39a404380bf0362031c73680650062046408d8bb70d1205dc6b686a5071e040c0178e811d1a39ec295881706ea39bc5d58f558b7e10e41ea8e789d1b39a47258ba1089215442a24e4b80ca16fc2e980c9819239ba6b6c6a7022e39a40d880c71cda019404380bf02ca2ede7468e7c8be71a9c2f9484b8b7e2eac73745f39d06045c73481b1018e39b40328087017e16248fa918121d245f42f984eb1cf216dc5db8d6b081e39dc0098229064a1a847398db9083618e473f45f3822e39a404380bf0362031c73680650b1247d438590e910963a042f98cbf8b6e39e22f9c64d071e031c7368119022e02fc017814f0be616fc5d58e6f0e020c8c0af484b8b12212c73c4c2f80fa36e2425cc2f018e39b42db8065022e39a404380bf036247d4874838f003600bc1918701045210ac73781e91b22212c7358e7104de35625d5c38704f11a9e7898e7c8d4710e41b88e4a839b205c73d40bf817e0a74063c02f086d03060e684bf0b1502fe73682ad1cea0a847388029017e008c6b040bf9cda0a8473882ad1cea0a745e782af1d06123c73d8e7907aa124474080231cfa0a9c73782a11ce20ab473a80c7018202fc0818031003600a41b887e9070239a429588170d461a9c0bb8439175616fc73b8d6d1cd607a400a803d197e36e279fc58f08fa2e5a79cc14f02b53cce0ad8e669e6317047374f2d836a018c7898f2d1e6246fc73c847b1a270aa46894f319e263cbe03984191cf13cb601e8f17949639aa77cce7503723a040808e75036a399c0d88e69022e053c5f883cb066e056c0f183850aee0ed25c0c23d1701) (ReplayFast.packedGroup 6 0x39cc1488c4d0a7e39a20bcd0b9086d05de13e82ce82df003479c416588f6104441041619cf239b40b281611cd5059615080671e2611dc069800d029e35d4741848f092239ec740808b07aa36c40b291f50e364604874866b22fa10247438323071a09846dc4165801a053c0db8e671316003c6dc82750e261c54874867500c60e320b0c2c701ca053c4c58bc51b710546741848f1cf612447408db107aa022c0f380671e2611dc006814f043e07bc0fb8e6b1cde0a7c13e815123ea460410986c922fa34cc204840b0b863a1c27a84f309ee0b5473383731d2d054667480c9836e06e474c40bf867a0ce47338f2d1ce901d620d80d11ae239ac03a866b222a02fc20d80d11ae239ac03a86750e1e19ac3618e7d08f609d42048e7b079e17ec7388e6b01d2034c24c845108923bf46de4075807a03a403a80c784863aaa05fc00d029e13ac2788f3280d300340a784eb09e2399c1a2816080cb08f44f191bf00ed018e191815880470b0c354400f801a053c599400d9cf2346c73e80230d4e39e44c58db11b72003438a867500ed003673c8db1001e3a0c0068e8100c612440348e69006209d42048e7b07a215042238e7708c63462011c00f1d06031c736800d1d02008c014898b166236e411e8e70801f0594064800d1d02008c0a88e711cfa018c0328e67018e39b435380bf1cf216dc0078e750052262c6ae83c91b6236e4246837f1ad608e473d87131cd61c2c1458f310bd9059673e8e79018e39b435380bf13160b4a0a8ce79018e39b44c581651b71032603180c71cda39e40328e67017e1a9c0648e830b6e003c73a82b71ce2366c73e40c980c6031c73680651cce02fc08182c5057e39d473781b5065e333a031c6a71cf2019473384f11cfe13ac0638e6d001a3a04011802900c606d473a898b0b3212fc6dc8e83019239f46a58e711aba0f2441640c981ca35ba031c0c71cda39e40a88e7500c60adc15e82c51ce239bc741808903da16dc6c8884e80c713ac0b780651cce031c73680c9065239cc19181511cea39e403180bf029e46048df81770342122c3eb823d02f106860638e6d00d239a40328e6700c602fc0178d95095a39bc0f483811a5a34bc7358d5904f60ef486c8e7082ef08842028077073503260328e6709d602fc08180c882a3019473384eb018e39b405f8103065e03260a881771d0603248b341799ad239aa0bbc151018e39b473c80651cce018c05f85b702de4604215917d239236441148e71002607a42058e6b1cfa1064617416f801a3a040348e69004600a40a7808b1cf612342a0864f01cd05460068e8100d239a40a780e502a2022c73d85410b1505460a88e7101a2031c73680651cce018c05f801b230247240b78e83057e39bc1d083c082df39e405f85b71b22089a0a8c0c71cda39e40328e6700c602fc15c82b31d0639bc2db808921c61c02063c00d1d02031c15d8e6f05863a0c04480bf056a39c44f180651cce018c1608e75036a1a240bb815101ca040c017814f02de05e20a8c0691cd239e429485410f1639ea08fc48d13fd03062c68496801b00bc0068e6d01820b04758800d1cda030416080651cce06dc73c84f700d239a408f811d017e040c0178cc90d4e46d4044808b1cde39ec1c08fd5046617541a3861e818339d473c810300ca399c060883b229a003473681b700c61a9c68940c1801a39b4191802f045d00360328e6701820cbc0068e74818339e40608e830b6e019473381b709ee02fc08186a702a246d2006c00d1ce239e40608e830b6e06840328e67029e0c8c19487891ce5068673c80651cce040c15982b71cde39d41978375107503060068e7105720304064c0691cd200c40178089011639bc0648e7a81831a9c060400d801a0e6a0c2c5d318a100364f180651cce06dc73c84f700d239a405f8031005e08f400685b71d060304044808b1cde39ec15f80c9891e174c13c8185174103060328e67017e06dc73c84f7020634da006cce3001a103a034c0c109123a0c0648e6d00ca399c0d780871cf202fc0818029029e0ae435381cd00d236e473e81a108f639cc55591671d020c8c1978e891ce907362448e8300ca399c0d780871cf2018c05f8477091e12443448e7b1d0239f438a81cc8183122474180651cce06bc0438e7900c602fc73889e30d4a1a2438a80c1091e124473d8e811cfa07361ea84f71b621022060ce7100ca399c0648e6d0b120cbc73a8323045a058c018801b004600a40a786a300ca399c664814f02c62c8c2448e831ce208b42c48323019239b41978e7501823a04014802301ce278c0d780bf010e018c3529217221e040c0a788290776174c1b881cc818300a401180e70062006c01788291a220eec3f48bb501820e2a352c0651cce03247368589065e39d41918e71045a122474181631cf200c400d80230052053c23b848101ce39ec41485d30d470eec3f489948b1339e468d8e7113c616222e8ce811cfe12fe2488d6e845b278c2448e83019239b40328e671cf20b1415f8e751cde0cbc68d822c8913032473680651cce06bc0438e790912174425f80c91cda019473382b71cea0cbc35386a2897f1a9c73c8489019239b40328e67035e021c25f85d18ba239c225fc0651cce032473686a3065239cc1978e75097e21da351ce790912162225fce790912019473381af010e))) (q (q (ReplayFast.packedGroup 6 0xc01e91671cd60c8c0054009801a053c66480890116021c7378e7b1cd20e041da853b0c890016004800f01d2004c7388005077a127c0048036800b004c73880090002001c733800f01a2262c6dc814f004a00140d781b71cd23a046a080370cd6447c73c8d4b1d06201c19183b70782101a01bc00f1a8203a44c58db900ee36c473c4005802639c400480071cce003c074898b1b72018438d918122622a0433591c9000a01dc11284051cf100960038e67001e03a44c58db90112021c05e8e6f1cd21e4487e4009801e262c6dc823d1d55000600080131ce10006004898b1b720004121823d00c639ac0f78e6c8003003c074898b1b72001c7338e75036a00047698e6c800300244c58db9000200f4735800b83de003c06882328003001c7338e75036a262c6dc8061001e03a489880091cea001c733800f01a20224000800b1cde009473581f100c600dc335911f00ca3b647364065865e088a031c00f01a2262c6dc823d046639b201bc00f01d2262c0388db8804b00240038e671cea262c6dc8243004a39b419787fa804b3bc4004ce75006e39b401280631cee39f400680891cde07dc0458e7b001e03345e98e6b00120c8c0038e67036a03a44c58db900ca01d473840978b32047a03ad15121f630e2032c98b1b7202fc73982450f5d018e012800900020c8c0038e67036a003c074898b1b7239f420f8d7900e500960038e67036a003c07480d1131636e4030871b0cd639f400980631ce239dc01282431ae239aa031c0071cce06d44c58db900c2003c074871b0cd60c8c06680cb001a33240098e7122be39cc19a833f00c639ac6fa8e7880c707bc69a40378646001c7338e75036a003c074898b1b7201847698bdf047a39ac7388e7d006e1c6c8b3866b00063cba01bc00f1cfa001c73380e9131636e404480091cde45446a190831cee19c416e40138202003a003c00f020239e40b784eb000e19ac88a80651ce200dc73682a1131636e411e911f001a053c73e847b0812004c031822280cb262c6d78db8800f00340a78159131636e473880371cda08f40b784eb001e03a419180071d02140473f841b00ed001e150898b1b7208f400784871a8236c40e6838f000e329c35e40379ce205bc00780e90196262c6dc800d029e0564319833d068639cc12380650cd600da032ce791ce21be44c58db9029e00340ac833d1ce6091c1a28e75077e0a8c1a1816f0c660c8c00780e901a201846648d711cd6019473f921f1d02121c0648c251ace0e7c7378e7b0c9a1ab47414065931636e401e824705460c8c0078075059a3a0c05e81511a81003e0078e78804b00fc20f8db4801f39f400780251cda0a844c58db9047a278c0a78d4b02c2106423d8e8300ca39bc04882bf01ce01ac733819f0f4a05aa032c0251cda262c6dc800f047a0a8423d84191a963a0c0b081ed012e39d41628177033e399c5d2808f012639a473d83d521d601942df86c70e3e098c0b68438833f00340a78cc9035e06dc7348e810c8a067c29b818882ef0094736808908f6262c6dc8419001e0a8411e89e302d701848974097804a39b40f6808908f6262c6dc8419001e0a8411e89e300c200340a78097230223ec8e484eb0452088a04bc47b131636e420c800f004a39b4150823d001a053c0da8e67012e088c35e911f0cd62e04003815b09d6329a04bc1b51cce00947368323064a025a012c00f004a0b0c8a24151931636e420c847f13c607345e686731c36450c5b2410b85de43da012ce7d1cf2003c163898b1b72053c6b88e6b007a090c0e68673228637f421b81510d51008e14f8176801f39c40078e790342262c6dc814f1cfa3c4c20c847b004a39ec0b5917d0e62008c73780911b3239b42fd84991d06353c15782131a8608e473540239cf206844c58db91cfa009473d816b0e2643a411680231cda0a9c3808f2b044e042c191823f1cce025e5f88e72804708b41278e790342262c6dc8e7d004a39ec0b5870d10d6003c0a7806d0f520ad404b80231b32177c6948e83011e0aac2e0878b1cd2042c0b68836845b009473d8e791cfa003c0a7822d1cda0ad4354422d849e06844c58db902d61c4c874870d232607b41538f2b021608fc2fd8e731d063be455d82b7246108a6191832f1bd5089e23d898b1b7210647898061049e0a9c426823f1ce60f1473a8ef9065e0aa48e48700804b003c0a780931b3239b473e8e79131636e42fd8e83055e084c11c8e6b044e0b7c1718025002e085a113c5fb1d0639f46648645131636e41578213047239ac0f48e6f081a3a0423d8f13034214d465d8e7683d30acc431400f9cf2068400785fb1d0639f40f48cab1cd907a613d8477131636e41578213047239ac1458e6f081a07b40f44213931636e47898d2082571a7c56f8298801f068423b898b1b7217ec7418e7d1e261064109866519ae04ac7368a4b1cd600f466a81cd0cd644540b58e7b091a003c7404213931636e41bf82131cda292c73582451d51084e4c58db9047e3aa20f4c6cb1d0217042f9400f89ee003c73341cd883236d20d0c1a11cda17ec65f8e82834339f46be8e6f029e17ec74182ab056a1aa473c898b1b7211dc3d48f1308321034740848d0bba39ec1ea85c1034232ac1bf41a1931636e45258e6b007a0ad421b81e71d4235f40308cc91a5228e471382451cce) (ReplayFast.packedGroup 6 0x15c47fb8cbd0d2a43d409381931e7a06ec22043e39dc23abc0208f1d15d60c041f181f10d6e355c3628fa501c23fdc19785ff1e7a064c08288670db117fe04e844199820c6a1f1ceaf1dc2027457583011fa60f8c0c98f3d1e96047418d43e384fe03b477080411e3a041454443b1813a01543be409d8f260272183cc990bfe036c2a88441152502763ba8ee11c6600ec19090b703222bac1808f1d020a02743a481271e7a1a2c0ba869300f619c41f18fa5060e11cc7fb83b11fbd0f8e863869f1fee2d7c7e9409d9dc20c0401d8191020a049c0ba86710d1e19ec34580610636184430e8321216e2bac0ce8eaf010a03ac2e0809d013e09ec3c4878b1fbe3ffc6ac8adf07c63f4c32b8fa48e930c6c17a83210c3a42dc0c88ee10602075c0e781591e3a04143c88f3d033a3abc02081270d161a3c0ba86930cf619c43c98e3301d61e3c2e0809d1fee1d2413d8c6d20261e2c2758b8d0a4d1e4e33083208f230c843c886611c651e467708105064242dc0c883010076049c34581750d2601ec338878f1fee0c1c5af8fa50d3e3f4a3c7c3c91fbe11cc8638fa48f1707cc02e82168f13041407680411b02049c345868f0d2619ec04e827f1fa61adc6218fa5197a3fda3bac31b216e0bd422747498836401a360c5ed1a7209d2126c6c104991d061f5881f131d1c8627684ef1e451c660e3848d217a1c4e018906a8e17082440886f48e0316843ea46f98a2e12a42b287488deb0d7c6f845f38b421caa1bdc37b0dea17ca339c4af0a4219ca36ac1c722111b2e5508b988af72a1401a85a90fc514262bd85088d7b2cf41db46b5858a0eda356c23d0f251a9e06b8a850c66361468446a581d62962351c949024a236a1bdc39106f51a36328891c8d13194c4b7467d85d6094219bc3370a1500961f480248ccb199448f46738c5e316c2854347899e1d041a346698e820c32332c8b106be237a327cb351689182630886170c3a2a9a0c3c1870a9117fe08e818c8ad315a46208495190915a62b48495186d0e6e311839a897b0db46414441888212f22f9c35d16cd0876320821c82ff00bc0bf45ed89023a121e9c45307a5101e2aa84068bd311ec77a45d5851e17fa2bfc55b0afd174687085e88b87075c57d45c181d630ca2c4c2df052915c615b8bce8a8713b44224177834a05da29fc4af18b114ee0e190de87bb18cc1ee4537891a2be2289c2fb153105fe00d817e89f30c0443044f59816306c2b48c1689e715c456644bf81f23372256c0592161127e09d813f00b620fa084c1af0211052e13f814a8933150483b448b857e174c66244898c1e3792032c0651766106c20b84131c9101960328489084210747284489a05a108c722406580ca40ba23bcda3200d118e160823088730aac14d44258e32109215cc2b920e6263a217c521059e1b4a215c62d080a168411085bc85db18ac176440d83e23142205c2df05562b0a203c52509c50f6e292815b021e046c6b943c18b4227321dac3eb206e363439e406580ca40ea0cbc63f0962065c48343a1824a133a1cfc79502b10e6e2d285e30b750e3e31783330c3d0e364d389ab12950e2e2ad84e086ff1374114437580b631da1b9c50b021e1dea1a3c2eb06190d0e1a78351058205e219fc3f90c6e1e7219cc36d066b0c64195c6110c750b762d0898e85a708244e242cf895e33f4270805b07f200c41ed83d70a0a142c0e590e502b2217c03c87e2859b091c70a42c388f6126215dc04507da19f404f42b98a2640da155c21524360862154c56f0bb90a8e7a48f65065e3c02150c35d11a10a4639d85ab2146007409d427d8b4218a4304426385d61e7a0c3c187031a071c2a1422d9c921154723422383ee088c522422980b642441fd4227803a00bc09e422581a22dc2111ca3d03ee0f9451a421380b62a420fbcd49147907be44a894f024a23820f6c0f9016506e61c8839917850686083868c833f07b4195878e822b0454845419985da19a44e6417781f205be02980ae82db153c2ad897902da05bc0bb842d0a4231c20bbc55b02da05bc2aa852118f2305463d87bf18f905be2908c3a82db156c4a2893712f2153c2aa851109d6259c4ea8977095220ac0cc84f882d7294459f4161806609c413b82bf12f5030e10480c3061d0546017801b042d053e58989fd14ea362c58a41298bee2ce2066c3f310b5032660c8bdc818f0bbc18c8d010422055401a40c39b5216c205fc093091a356a05ec1bb18c501de307861d069d01d6070843680d30b7c1e640659766107c72940638c6242cc4c9834f079a1ea45328af0806f0bac105837d04b23bbc0c9830c804b049442e84ce80471a3c094401384da1772007c21102720c7a006c6411951002e23e81b90e3500261628d5e800f2c845268395073223fa002c52b085d000e02b8ae080030004007898b1b72040473882a11cda000c12180091cd5000e000800f020239c41518e75053e39bc1528e83054239b406180071cce39e401b866b1cb613ac03484f70ba100065db898b1b7200040028e6d0006002c19c8e73048e091478b8e708017003c4c58db9218e031c7354003800600dc3399143000e399c0d78e690002001473680131ce20024735800b1cde07dc14d8d2c8017003c07480228013003c0688d70800700040028e6d0012001c733800f01d2262c6dc80612262)) (q (ReplayFast.packedGroup 6 0xeac6b8884c93831b4418d481f87d2207c3ec472b8b461caa4d8cd87082238b23bbc0e52351180e18c831b00b2418a2e2c3e913822fda235c7610eee180423585c483cb07944dc4549896226c41eb8548899b180c26649c98b4a178c4e647c78122332a052cc890f8e029407349b189622a945e047bb84121eea4d5d019122d26a6117801d20c9269e7508bfb0bf926561108adc932708f47ed479194c204dc3c886fa82f705740af811902f511fe07a847e829703ac0a5406d8aba01b20bfc03102fd15fe259857e9323461c00d8f430c86190431f804b009a20ca031c36b00c506663158198931f11e45f648078c82201a1eec03107b910be317842e90270b1465047fd85de2e2a095c2a502551e8640987fc8e2f30145a1815c85ff0fa41f3893885a3035c38b41838f420b420a9c7c705160712090c2ff0976054c0c1812092f72cdc5a349458c2a191247dc3cd039e0b8a25cc03109721dea449c319063621de0a88a4e8b93172414a486f81f20a5a434c6531829219e5198a3a830f15340c34865821e34c215acd7d0569218e4f5813c90c312ec42f42b5886e0ad414a4509895e147c284484f909e01e242fc633164d17262e4829690bb159464d485b8066007c10b485980ee05e2168c2d118fd07fe0ff85da86cf0bbc1b38bdd183a0d32064cbdd0192085a426c84d06a113e627c8a0690a718fc258861e909f01fc2e843af809a139a1d6c3ad075e039a426c2ef0676056c087831a8da304e4368477585ee1dd41c34847852a211c14b484b98ae138a2bdc63d0af514c629891ee8da304c401a4669821e0d42289c5131565132e25181250cd2132a2bec4a50afa47ba365c1bf2192077225ac4f50ace15b460643918da202ac25a41b987222cec1c881b917050e46365839115422d62424c29720f6211e02a821884ef35dc13b484586be234a01bc5a3006e16ba299c55519cd06560ca85328a6305a429847358ebe1cd44e9449f97ea127a41dc121019a00d241bc1bd02bd12d62ae8d0d09c612d4419422d845a3cdc22984591b8d20ce58381aa905720ac4fc46d18aba343427184e9096a12cc58386d0887f28d45158a39087e28c2415c20b13cd1b4636883f890430c443c848198f6a221a1f1cda9060d005e00b83e28af7005c2bd44ad802e12b2353c0170d4d0aa600b82a8817f005c05f40c7802e031a08ac017022904a600b81288007005c0014817802e34d2404c01717a5002600b8008900f005c5da47fd802e21ba16bc01705ad1fee00b8b308fd3005c57047df802e1f7a1d2c01707491f9e00b8a928fbb005c54247db802e1fa21c4c01707111f4e00b87d28fa3005c6ae47cd802e35823e3c01719e91f0e00b8ce08f7f005c54642e3802e0b8a073c01701cd00d600b80348f7b3b8c77584f71d751ee62d087be8f6b049446947ab87d6249a3bacaf1069d1d2619d8bf28adf157c67344c19b121d243b4443f885a1eaa21ec02f09810e2e30f82e1802e15ba14cc3f1071509a61e48dbe8287005c05582990f520b64170855f03561dd4238843f091a10f41348b011a0a050a134c02f04d22c1a2f9c10f02b50fb654b815a845b08b46e142a3882a3ee204cc2a30132307c781416787a20fb206fc2eb02cd01b609b8cf30c3a138a035cf8f1cc208e47e5405f848a08fc7a940279d9e373c11c8ec0802f21a43e1889300be0c8c1ab80df00da009c00b8da520ae0fe43ed87c707ce21644328fb680bf1ee43e1889306ae017c036806b06960e8c42987b50fce1ef46d290b30a4a0bac3e885110fb61f3431284a30be61f723ebc54d19cd1f5611c8f0a80bf017c1ab88928f8326a4185468f8d1e3ca23dfc757131d1ea6055829a8df704dc5c680dd8c3a0c6a02fc06d00d6017c2448b770df626c206dc7a91ed1017e3e080dd01b60ee43dc805f072a1efa02fc7d51b2e017a3eac06d108e349c3fe47bf909220241ae805e8f5f08ec6ff47a98b6e3dc23d2c5550b391e7e1218e168f371a3c79346d180b6264201bc75f0ed246b436886e3006d0e0e30f838318911e4602e8cb8857f175c2ee82bf1891109e2d084268f1f11543b5478b8ec627223c4cc6f19991dd60478f5c85eb206417a8b108e931b4414243a18742049433443ef88b2011420883d102ca1c141f7453d8a7a123455a471781aa30c41db46c588f2115424b920901411ade044808501163a92356c55509d11a3e34784f709de408a347d02509e240aa23fc47f0939195e873827c884f1d5c38b87590b62109c11c85bc8bff11a466e40138026123c67845b38b5209ac2ec457184da0a5a239c48f16f111062f48cd9196d0f8e0488f068763021c3cd43078b4208242d842f5963e15b458642d18b66325a147c5670aca305204cc32901310a0627c8a07033f081c1048a7c80a301441fe412b88fe0b42078c2810001027618d82f5216e113c04e8aeb1dc23c74095808d01f20f8c7ef90b706420c6c02a83b10b9209ec14783071fa63cf40c58e3301e2067c6f48fa481e303c414f8ff7218e3e94356847287c704ac04e9203064104ae1908ee11d5e010478e8105013a2bac18083e304f60c6c17a8f4b1e7a064c0958fdf01da2a22095c09d15d60f8c18d82f51e963cf485b827b1e3a0a2c0958fd31f4a15c40cf8ff687c73b8475780411e3a041404e8aeb06020f8c7ef8a4b1f4a) (q (ReplayFast.packedGroup 6 0x213c23a832a80e30d0c1b680710c8a0b7c03481a703520a5c0e782bd125501c6038836d079a020c1a1818103aa1ddc1b2418195d606040d38ce680e30d0c1b6807117260c6a038c3bb02a20db41a18083062a216c3f3805505c6038c0ac800505e21ddc410861d05b61844624861b08762b7c10082c7077a0c042fd905b0c8a17642a9832b00e224d449384c1031e10b44964071854611dc3d68071045a227a171c2e3037e23ea21dc34306da1e421ddc34306da1fc21a1c36d000a36941dd836d068610ec16f806921c203e41d581dc8877185c18d910d0ba20d9e889860b06cd0f46321863f0c7a01e462e8a3c87770db41a1861706360c6402c8641000a278c03f86d3210e1c4c09e436181f211ba1a1c36d000a18bc369836105de1ff430184bb06850d861b680050c5e1b4c1dd82df1126020c30e908705b60d8417143bb86da0f344c181bf12560db4002862f13060f340df90870f861b4c1dd83cd0632224c02c84e719d60a5c43186ab10250eee1b683cd037e0bc41dd4361837a1f44287422d845a23b4110894286731ae4503432b8b2200c422643218bc622da165c5f90bf90afe69e8ee7082a3bb2157cd151bb10a9e6768cf71dc9085e6e582351b99065e01883fa800b065c00281e583aa08320cbc197000a085c0f2825506da04dc1b0831a842f065c10b800484ab15742af83f4842f0db431d860b0c22416c18d813707e9065e0cb800506da1bec0f2c1d70a4d065e1b68197000a1bec0eb838d1e1d065e002855d0ab2149c1b68197034e00161b68004835b32b41fc40058f2600120c6c9d310e90016002843b031a0c8467384db06710636002843b19ce063426f84d9032f0cac18d418d8876001431e8cad1896317c673818d1bd21c5c0d6885b03ca0abc31d8065221a41d4147819683cb317c31e8cad19ce18d426884db15d60c6c30d87f9057e31245f38446835b0b7c03489830f0606fc07c85710775065e45f88eb124e0954443418d97c242cc064c4db19cd001621d800501920c640b6c55506c103764338e0e819319c421d80050192213402e845b1972443406e40c9800a10ec06481450c2a312a06ecc5f03c9032621d85250009020e6188082816b430452583cc800b001419c843b06420c6430b8870800b19c421d80050c7642cc307860b0c2237a442d8cad063604e41fc80b519b620fc2709075089a0194147818c800b19c421d884d0c6a065c0028581051e1a5c0b6885b0d2e32b42268217019204e402a8de915d60374576818d914a06342fd88290f0506360d6818d0e3a1d1c60041ad9c3208b472a8e650b6e2ffa0c6c23f1f863ef47e48fc51f9a3e541e880f3131d00164268635136200140b6c01d20f6135465c40058c6a065c42d884d136232b4226847702a20ef418082170192006409c80550e2e37a457580dd05462bb40c68071045a001443b908720da1bc2002c5fb0b0205b42498005035a0b8a038c2a313fe01c2002c5810d6e31842ed89e7045a0a9c241800501de0b2c2b38568936b194449b46f18de2176a43bc2a3047627fc71289b50822388a426c05d09ba32e2378ca43147e159452046a593fe12d2338c43b09ce312c3058eb689cf0b7c03481bf151e07721b2c0090bf90ca63f389c081bb037427342af81ba1392038c3650de219c415780710d4a0ca235cc6b91c2a10847dc46b988461074708443b931610ec42686b906da2f7418c9081079a186c53e46b9909a0b7c1e586b9067121361b6843b109a2f84575831b0c3621dc1e68a7d837e1fe41dd487785be29f2426c43b044e016409e8029006221dc1e681bf0bfa112c09481d90a4e21341fd806490ef0b7c43b4875a0123d3c71a48679f4210647d24857846e3862426c38d10cd176e72688571ca90ca601f83291d150b862ec85db01260b8221dc43b109a0ce23cfc79f10ea382411e8f628f3f3e6c3cf8f5094eb38247c684191f0d272e75c8239083e3dfa3c2c05b07f510ee330884d08761e12495caeb07751e161b68a74887708444268a7f06da18ec1e690c10c161844322831b024604f401883fb19d601944148785150210ec498892b1252272c4934a8194c22292426ca7f0a4e0db42cd83cd109a2a0435c4a85926224a449389c512592a063f58ad719d529fe16f83cb14fb1ae453ac63b0c22224a35cc5270b36224c1b0c6170c890abe11f86b906c21bc433886a51d46107c75342a7854e0abc70f4a6594ca385420b8e1294cb106c2118fbe90cf219c530caaf14b3296411d823f1c51296670b82471f35281e5038e16949f293c52c8bbf1e3d296619483251e4d293e6928fb2949b385c7e084191f8d1eb619483251e42379c11f8222898329fc5a984c116590a8e15187ac948b081c70143a7874e0fea51ec475107128ce018801f027928c6668823d140f3eec20a8fc09307034407081dc85170a2c4c144f5848e091411f8f46896b381470384111c050a3e25a84f5051e30822a3c5471b1127fe11f82a38546107c20c8fb685470a8c7df49fd807600e400049e79b8637242088dc4800b394472c8df9000a37b2038c3650de219c403886a501e63ad420a8eb28ba317441e649e38d960f324d8c6850cfe1044340447788ee26c474a8e3293a7274c71984171c5d274e20d8f1a8f27453c3c949cd863e1874272484d86da2f7417786310752) (ReplayFast.packedGroup 6 0xbbc3188129022a18ec0638511025a0e2c5e581230ca224dc40f897882530d5c31885270c75029e113807706520d5c318863b0a2201a41988af5014e04a446e82091296242421d893f068e271444883ff12c104a61a2834d11a5029e1d583a905be33ac053874703e1029e67585f502521f0c053840b158609ac0c2805d06c10d363288b0916520fa46c787670e7e133c4018ca307fe2c5a1a2c209136a19444bb891112a6348c17583e907421d9c44c873f07fe200c4b343318c82018a194c07706ae0bd417790b7065200cc17786310da601d217ac22706ae18c431d85110da6317c3ba898b068a0bd41988b1e85eb16041a68af316522c3c17a84250d2e32b457e434d926e25dc4af89110df2259a1a2c3570da6317c32888dd066325ac484892f12ae2754838896085c3188c3128a52859722dc14bc9b711c909de36e8a7883ab2fdc213873c82a3238c104833082670bbc09981d5063a05440a4cab3218235c41a780e102b504ce1778bb9216e04cc0968149156501de03b82770d12247213bc65500ee4282113c771115e24741af88dc83ab089c03ac075155a19a45594075869e0d3403a85f2833f188c3128c5280ef00141ab82cb00ee08548598511131607543698277033e196482d8511033e08541ff84b4833f067c1038237041229e44718a6f14e20e6c3e4876c84ef0d5c0ea86d313161b3c10a83bd06460b8432c905b07ea088c2da875f0ece46b439f82771e0a0a5c44e88a111360df445a4277a166262c70186590da61b3c28886310a0213f47c082771eae0d145d78f7307fe192c52d4345877a0c8c1e68f5f068a1ac47a641d5a166262c10a852709f2075432c8ca889f3262c10a82e10cb2416c22dc8af115622cc4528425114d0cc6471820b13e10b2e165835706610f26318885906950cc63188983210e2ebc198834f0d6e0d2a1b1c89d115221ec45288b5024a207a165c983210e01dc16540f1800203c41418ed683ab1e2c328819e80ef0854859851106ae18f403180770ade0ffc65483f503aa17ec12d8a7706c612d41d1c207046e08241518a6e86c7085428884b505c31e2c32884f883ab073c1e681d507521fc203bc3c906ae0b849168baf00ed0b864c582150eee262c1ab83c90da604fc2758215043e35f41b1801d005e00cc3be83fb05c2178457a83a30db207bc6518d230c46347c22d43a3827e0e8c12082451b9d0f2631e83c889a3017c70543c9a166149c1ab82150c62260c4c586b90792191426886ef0eef13d457a46efa1720d8a35cc6310dde10dc35c87e68ddf00bc17c87ac89eb1bbc27a44b587ea10ec25a8a8489eb13d43d78dfa8ddf090411b82451c1919c63bb86708db3000475f8ec71d923b1407884408ce3226c10488b8874733ec4058b1886c7260c21b42bf85f62c92157c2bf055d055e3288ca280ef055c0e080771a050a5e1b186ef0db1018e17b83a300c6434a041c08312d507c614b829b03e219c23f8c0e702523fa40ff47e793b621b23ddc52521651eb667c834e8a27186430e8512860712946d9880306061cf43ab85b0884b0f9c21287008f5727a41fc84e4806f082c01b44b59ef23df420c84b48df71bec4ec47918b1616723c1cd7701f51be617586f88eef082c4e746038e0a059a16bc0e705ae2fa2063c63305de0c6410790b71466180c06390c106a11dd61d187748e8f20a405581dc8e6b12b4392c0332119000e4c38c2700051be62d086f8874b09b46778013014e0e920dcc1d303711c766d38ceb00d217d40ec80088bbb1774580452f8ada14ba2d6c2e90b591c5e1f3826287cb25044a683e5126110ee17f843a8e27138c4258c3f09c1136e2d084da8a93153c2a444b386b61eea134d11304d10a6625982988aff15fc41d4383a3c60e0a24fc54f093e343237dc3eb07ce3022362c0ef0d89177602985dc8de3133c40186a3111d1bb607286ec8dcf1e9c2878e048d7306f41a546b785f210da28fc53f095e147c42f813a8ce30e8c55e40ff81fe0a6a0dcc1d9025105ae0b581b9080a25ea2fcc6330c3e142c19d80788bbb03ec0b780d104f1176e0718a7a8ba3286c51245bb96063d92279c1b709e50e2e31e838a8b2302343cf8af70fed15a63e1906e8a1f1e9c70982351c49139e39a8d8889bf41ec65744db8c5608845b58d8a89ab1b9c3b08d8e8927124c4dd84a913791306252872485e708bc6f482f28927129425189c28653003c18c820f065107364c18230807b00f40e6448381e23afa22dc5a10b750726663898d03920e1a1dcc385038a0ee2221c4910b1510ee49487ab12610eee5198784874f09740ed418f87760e9c0c743bba03638ec20d901e874f10842098e3c86572754195436781ca3fd20b0c5a10b72347c2d741378b4e058409b416b82d62f621b2d1650a0d05ae0b5839914a22e1a1a1c343082e108c72b43439cbe106c81f432b9c86409420c902881f703ec14a431f97a228041c98395165d0b8e31f90d085b7409c7208419204508b631e8cac834f145c47a418f9c8210548114181993e322a09bc4430bb9020e328897680e319848a7831e800b262c002834306da2f84038808305be0d9a038c00506862e4c5f040058686075c1b6834300e2185c18d800505be020e0d285d0800b00141a180710c2e0db418d813702660c64321863f0c1618f430a83a7034a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6a1a6c9b90f4a0fd41a3c98b00c90d16455835b11b10cfe2a08bea828313740a0432b89a60fea078c0f109050ca600e8b9e811302245b043278846106c810431394ca2932188d0171c721064806421d8a52160203fc01f0066190431e831106260c9c03c807f07662af4002872504390c9e00f803100661fa44d84313803e0c4431f863d0c8200c4019822f0cba0c4c1938b53141a2d5c5ac8b550bc6188c34c85fb2472314433790bd0cce08d42f283771a3a151c2968b4e864f190400f8311006608bc32e83130c7a0c9c6118a37185630a41cc8575076600146348aee864f1904189863d044228e451d85e30732364c56b857486272cb450c822117290c46320818b20c2034c86583d0861b324401488ea85fb0494366830c8553157421740df81be2b9c00288691779093e1cc82ec81bf303c06f8209145d037e188824f1722037c608424f8622305460885a10552304c2f18a2f041216bc273875f049e1c8c4e48b4d1a520c4a154cc15062628bc3208301182221043228013152a362c3b486e3138e0cc45a6401384da0b7c2c48571108e3a44392805503ea0bf484c82a900260e944284311862228ba189c65317790c46014835b16990c1e20c82d6860729d46338423082e381217ac8cd05430a8444e42e5988e1672170c16923fd0b5e4fe8072859700a43ae42c391fa0b0632888f4857f1c24193832f1d390a8e0ad87df02b10a5e27a88548527017402b8b00850318546544133826620aa0c1ce311c6e14ac6f941818302060c63d42779fe23eb411f8e3a84d70f8c37a42378ca6288a107c47908a61bda0b2c1650e1a468465b820707dd067e20882c2831f1a4c88a84f7090e329428641818306060209cc139031e067c11a850f09e237820cfce0509e2377a0c7c7a7048608f46694139833e13c477f87d51bc50366390868e8123281450b40718caa28a2036ce3d082e38fa015c69f07720b047a04019800a006430b80710c820ecc2ba816b0d01006631c806d000a04e425e83170efe035406b801920ca00ac11780d90122029417285911a8e0e3209cc06d01aa001406581da80db18e40368311041e32b409c818e841f01b4188818f00ba18dc548418f80da1984032820e8273309c4c38637102d01b60c781390c7201b209cc18f0272453c3508639139904e631c8005046e063c10781391a0a34342c083b3000e0caa09cc31302720194656833e846f00140c785550a4a083c032825d074e034c31b82371a2e1e4211bc31302721e7482b83f8831f063c82d83f51316083c31c8064831f262c0c7800503bd063e31c8237041e0014682905707ea063a11bc639041e0eec8a78064844f0ee415b8f4084230894854895d0f3d083e0028c9483e32eec60141e38d3e3a8414941978036065a07fc18b01fe08320c7c3b3000e063a0cfc50f1ec1061e3078512830b3e842438fa88293418404083ae811b193434b4029829202340148357000a36945f24149811a0d5c03ac2ef0c6201d485b813102922ee203bc0770d4904a60aa81290d4e10da0a7c73b105d04b643785c8825318cc15f408d811a00a4332408d811a075c04687bb00521fcc09f90b31316166c6aa41158c623ada046c029034501de11b82a280bf134402f885680c710dc21e8178805b433c2da402980ee035c06a80290c620d5c01682ef186200140318da502b60edc1a74063800a2032016c0770196006483080d701aa00b4014802b0c620d5c4008115011a36940ad863b0a4a0fec3e78063029e0fa433f8437079209a427a406380ee045404683570c6218ec29287cf1b4a0354014815b01ae024c015833103ae369c03184370912061a046c077019603540f1807700320bd408a88010196418406b80d5005a00ac859851102520fec6d384370746208c0498019005a0fec046846f096904a685982f50a4d04563d88076818f194c468407780ee0b8c1ab863100ee18ec2928da500ea04b408a80c70252053e42289128253075c4c5859b0c8a04fc40c85ea818f1bcc28883e908ba132439e87370eae1d0c09480c7052e053c46c8a5f11c1053e1af8307124104a60eb898b0b361914673813f112e17aa031c3571b4a18c431d852500ea1bcc288814f0c82018c06382970252324a0a7c6f3033e053c1f4818515d1053e264873d0eae1fb40a783071561067e09488d3030b22fc4998937120216846c5862305d643c2099c209040e29ba094c3e909921cf439b87570e861fb409485b10b422322094c281041209dc52f8a72822b0d5c31880771b4a18ec2928075025a144409489490662045416f81d703a607644c585990b36191488482d71fd21dba08ac115026606145724133826612a44a3418594e22bfc5828b091b161d1452f4133929e240c4a982eb033e347203ac2ef026642dc03a820f177104b61ab80771b4a18c409684c10c7614440c280c7114a22cc16583e90b420b8426483030e6e27ec3a18a5e830b18c431d85250a2206140eb871d06c506162928511114a075c1f486f10e7a1d5c6c78a031ba627ba096c3570c6218ec29288a88253235c1af8916822b082463a40c7915a236c1af891a814f08242e2407786520d5c0538077216e2ee410781291296084409182ef0c6201d408a80c7025a18ec1c58511125e207c4b6412986ae01dc19480a7216e2ee410780050422) (ReplayFast.packedGroup 6 0xfc7d38fa50986028420b833309d612bc1a4810f068a163c7d4914f03820a8c2b985031c1e3a743e281dd008a00e415d8191026a3e7c1418fa30fba07c401e4349866612bc01f8d9c868b00fc7d38fa5082e24ba199c03f1f4e3e94195c4170592037a022c5e9008a116430142c989da13c47d488651e19059e3cb8e0e807f3e9401f8451059100fe7d284dd1f3e0cac26180a10f2e383c01f8c6b0cda1c1c0b38fa0865710447d042c989ba3e7c22c82c8864f1d444aa42db8b0227547d442c982ee3a72162d0611c1d0aee20d8a1f0b810a9e02581fc8547014c0d28985000a423a14fc0811c1d07c602d826903e10a0e2758d4507ba3e8c6398fa0807b024c7d0805b1a8a1414256838b007a1144603427f90021cd2138c0ef1966027a11bccf91e1907f605090608227116415d40e9814202047cf8af109d6198412d8fa103163d247cb8e9d05061102050c0a1046e3e7c06580d301a21f447cb80cf0f863a7407e8e0f01d2184430e829b1f4a35142e0866b0d860a7c22884551f460f5c19f89891e6a16fc138878703263b44089805b006a12b40fe8f491a663e42138c0e901a2032c13d828304fe3d247c881f300ba1f6c13842378196034c06887d11f2e033c3e18e9d01fa383c07486110c3a0a6c7d28d4508b208dc79a8b9d19ca064c13d82831da23d2402c8906846f033c06880d30f863a747d2845901961f447cb80fd1c1e0a6c67280e90c36184430e80d104f609fc1c18f9081d30a9c1518f9f046e032c06980a101a21f447cb80fd1c1e03a47d3829b1f4a1704672866b0cea09ec141827f0e061c3c7a48f910f3233147d585bf0ba60f4c7d142a3846e032c06980a101a21f447cb80fd1c1e0a7e14d82a319c908de0508fa508aa3e8c22c8f9f0a6a04ae6a2864481d303f407c8e9d1f4a3e84050829b01a6033c06880cb1a8a16643e8812b007a03a47cf82371f4635bc2c384eb0a521b02074c0d31f4a03a40cf873122fa35bc27585e88087341c33a403d9f2e3d2401e91ed008508de1eb859900ba16541ba832b07f235bc4be850109f615fa095c0cb01a602840688fa101f21f4474e8fa508a2115422c8fa31f3e0f5c09591bf1e8a00f2095c451014203e474e8fa508aa3e8c22c8f9f07ae0cfc79a8c070a7a032c06980d11f421f447cb847b00ce35bc6a284ff0a02187c78685cf035e206c7d5410189d609d2050c0a11f42033c06880d31f4a3ea43e18e9d01fa383c01c81011f2e0a6c11b8fa30256114422c829f1f3e3eac1eb82a5058a2fbc7a28296858b3e9422c8f9f1f2e0a8e13d828304fe3d247c8805d19b504ae11b8fa3019e03440698fa50f863a7404280fd1c1e01840808f9708fa0a6c151827b050609fc7a48f91091633147d585bf054a04ac253856b0bde1cca151c0cf01a2034c7d287c31d3a03f4707847d053603a4659876a846f3e940808f97019e034406987c31d3a03f4707847d05360f5422a82370f1e19ec33b917d0e0609d42b28432846f3e9422a829b01d2034413d828304fe3d247c88cc50b7e337a050cfa51f5211f414d8fa101f23a7407e81011c1e3e5c01c80a11f46115416d86c5059220c2050c0fd1c1e00e40808f9701423e9423e829b01d20a7c24b88310e5e0a5c8d0876b04f609fc11b429f82023e5c07e808500ce3e9423e80e901a6033c065845108b20b144078f9f1f220f5c412829f089216fc19386c723261b248df9217102a00f40d98f0d00ba3cd408b82a2864f0f5c6998f451e910b16228845908e60f5c7cf40a19f56028416241b78a522092050c08500ce3e9423e829b01d2034c0678d45058e0a9423f87310e5e1cb48df91a10e36002c1d880fd007a06dc7ce8f351c1e0b6c78680391f46045c050845108b205645788f9f06920ccc83d8808807b383c14b803d1e910b6e707803900c23e5c0428fa508fa0a6c07480d108aa1b1424b883104f609fc39682971f220ec40058d571e6a0e047ce42c582023e5a153c0f91d390a6e7d280dd1f4210443508f9e846f122c7c840a18142027c13f81911ac63e42113c5011e19088e6d491e684231ea4206846c83e31f741a941d3894a14620dcc73f099904ce01488f111560d141ae8005123104b628285070976113a086c1d315820f32036c2db064e01b2031c2f1044d00b62ce85590f4a26e40168661021a018c06cc8191251018e01689b90f4a1674330810d0ab203645718bf913721e942ce802d0cc2043410085590bc2018c859830d061e1b7c3ac80d917fa28ac5a583c117fd04361fa806480c7167401685590f4a26e403180d98bf60fd47488725042a04b46db85d508e60a9a031c59d005a19842ac87a51372018c1fa806517f9018e03183e903e1018e1fa813f0cc23ba47738dd50846249a016c34d005a037c842850709760d3c227402d8bf61674321834d131615343d289b909d600b4162806301b204e43a4829681b317843ff8a3b026606e411b402d89d617ec2ce8643069a262c4dc87a507ea15342ac80d9005a04fc08685f700c604e41118981145a1ed43de4063934e18c4031410d8bc20434414813303b642cc5fd813982721e7a099c223087d00b60de905502b600bc00d803108960e240de815f2166089410d87c30536084411185d1130228d44fc8125026600b206cc4eb069a03640de815f069f42cc64a40d981b2)) (q (ReplayFast.packedGroup 6 0xa9c74e401f80123e7c01e8ed1003e13ac0118fa11f4a002c07784590bd211ec2088191032645f479a8731018202f2011c01f012a383c0758e0f09d600247cf8003007a3b447d0840305ae19ac88a8693168203140c28acd044d007e01e8ed1010a000c5788f0d012e3ea401e8ed1020a00247cf8fa51f42104423d850d09ee1a7438a8b408013000c01e8ed1003e3a740048fa11f4a002c07781931e6a1a8470780dd05ae19ac5788f0d031e025c7d4401f80ae028423280af07ae351465483f68007020474e80230096007c7d48fa7007a3b440508fa109da000c057845108ca3e947cf85e90e0a2922001c01f1f523e9c7d0803d1da2014479a810701023a740c8804d00063e7a011c01f00463ea200fc01f01023a74233812a803f123401e8ed100a23cd408380811d3a3e9c05080b71f3e01ec05980b101ee064400f8e0f106a0684223868b017614a4543407b816e3e7c0408e9d014209ec03d801f009601544c48e0f1e9216fc05f829d04ce3e440f5825f0d8e46fc6358fa480f702dc7cf853d091a00f476880511e6a041c0408e9d1f4e02846a280af032220d4345807b0352339c41c817f07be14a40b981af03623c347ce8341089d02de29a8ce7180d01460408e9d012600f405080511f5212342a081c701ce02dc0c887a3221200bc00d8031023a2bac056849919de099415b8846816f3e947d380811d3a01447d4848d0a82209c7cf803d1da202dc7868105106a1a2c88a8bc91f4102de0288fa9038e150424680930142045c29d8b8f05ee0eb43ca405181023a740ce805101023a747d280231f4e163c2b1803d1da2333423284671f3e2a0c263859d137d01460408e9d1f4a008c7d3858f08fa0644666845108ca3e7c20e8051092e1cc48be85431f4101467d28fa701023a740c88429004633342328f9f083a00f4768804908a246242c7847d02c602e405b80f51f2e014414692031e1a3e447a484ef03d613cc2558194810300f47688081010b3cd40c9800a810302040118fa90a82383c7d38fa1083612340058191178e41fc0428f0c81033e9c7d08fa5082e3e847d3803d1da23e94005819103263cd40288f0d010a25f47d4858f010102162c680811f5215043d185970062339c83b408189e2063c3a5851c80a306ec5e39069022e2a2c2ce40239f4e00f47688e0f00763cfc7d24011943e01ca005cfa501de00f4768804100163e9c0288f9f083a131c50481130cf60044011405180163e9c7d280ef007a3b4402080951f42105c23d827108a211547d1809307ae020429a833f0a7a311c79a84e30a520144707814b060d01461eb805081033e947d0847b1f4e02847d4858f172e0a7a005cfa11f4a00f4768804108f6002c7cf8459082209c2005c0811f4a03bc01e8ed10082383c5ce8f9f01ba170409e866b0cea114422a870f1f46024c0048fa108f612742c6800b1f52047c6238f350a52052a005c0ef08f612740c78f0d19f2045c088400388ca000a004cfa500120204707400981de059c7d0803d1da20104275868700e605d433691a100123cd40c98ddd013e130c22883f4801313ac1eb8fa102ce03bc01e8ed1008201cc33a870f08f619ac88a8409002205bc78681c30a023ea40338085012602840f8848f01ce002414e800b1f3907c67d0847b007a3b4402080ef00e619ac03380851f5607c47ce82b1001507c601e8ed1008203bc03986750e1e46fc1348f9708fe206c2b5893682df1a1c841847b0212143479a8fa9250e0cfa040c0a10101059e35080dc829700f47688193020e19ac336807b234205cc01e8ed1032602840d981b11f523e7424687d30f9a052a088c4591f3e114401e8ed11e6a064c050858d092a0204707878704f606f401e80a102b6077400d893b0aa60b6a026c543135a20d201fcc6b240e083a01ecfa10072351482b80a1009a05bc74e8fa503fa3e9c01f8f9f0826013401c858d014211ec01e80ef03e2125c70787310eca45f45e48f0c82033e9c20b8fa4807f3e947d081fd1f4e01340508417007e1cc48df81111f46040474e85c102cd0406232816e807f3e84080822b03fa3e9c20b847b00b600e42c6803f1c1e03cc24b845107f908ae0268a32822307f47d3841722fa044413a41019f4207f47d3841708f6013401c858d014208ac1eb82991f46337474e80ef08aa125c398828322fa0402115c22b05073e840fe832b1f4d08ae26b84c31f4207f47d3841708f600e42c684eb0a361d2c3a691150e6209d47d187b30aee12345f5882708a23a74077849683fb028401c87971c1e35147d08fa501ba11ec0f88f9f09ba415c0f88f9f01e6013401c858d014233745a48e9d07ae17047d1867508aa34ea0f8c04d0072163401e8c6b240e1bda0a5cf9102963e5a0d2c529045504f62e080eb1735044627582c8809b35145c9403f809a07f201ec0a108a211640b78e9c807300e4050803d1f3e00fc3cb8e0f0a4e13ac7d28c6b0cd6011688a85e91f4100fe6bf8fa700720e3201ec03f007200f41c68fa6807f00f401c8526807b453c7078fa51f4213ac20c847b007a016c01c803f027a1c540d286750b823a7201fcfa1007210241e78784807b3e8408781111e1a3cd401e84eb0212420c01f914f1c1d00fe3438fa4807b00e40878f0d1f42016c01e85271f4d00f605084f101be106c16240399f42) (q (ReplayFast.packedGroup 6 0x156c01fc8e1007e2272011c8d311ca114401188dd0aaa237c47086230b421c04217875f11b201ec39184050f7616f44668221113900fe673803e810300f446f88d30e021d9c39f87290ebe1c8c37286230b42235c1f587b71b4a148c1ab889d0ca6234485988cd049e272411088cf11c616f467387d70ab2004c43f86f11172105c230407b818e2392039c69f218e0a52033c0d903de10144464063922e194c4a94061916e229c456852f1169013622185fc802b0054026800280af165c1a6402d8b36165c0164051932638aa020c0411429013611c80da809729a44fa89e10416284a004c6710011011e60289b302f5011632888fc8087065c0ac403f91c600fc31f88df008a191201fc8df11c6169447285e30c4600fc02380430eda16e42fe825b06860c4431c8e630832412a023c829041a236c47188df008a23942f180430eda0e6c10f85fb11be011c3f58645119e084461a816910fd011e10a8671052e18e418140458ab615442ab88d711b6074c46e40438ec211ac3ec855b11ad00fe01488cd054200fc01188dc807f155c01483571b4a1fac46c803f11be22e446688e1113a136c20288d2807f00a41ab82df021a33aa01ec65111b9008e32888e4803f0d5c01e801f004615cc5278a0b0ca6285201ec02306ae00fc8f5803d003e008c0038fb3047e390201ec01f06ae3d048408aeb00b200f4137828a807b0d5c575801f004600f47f18f9b064a0ab40218a0b142a0e5c8a785731c523c5487e80f31fdd010e011835715d600fe8a78a60807b0d5c00f8023007e010c01e80fd14c1010e1ab8aeb077e3ecc2b9823b149e227a020c651142100fe01f823b078600f61ab8aeb003e375c0118a0b007a293a01fc35715d6420402c801f1bae008c7d983bf007e007c0118357149e282c8308a60807f0d5c01ec1c31afe2a6a00fc3570ef20ecc00f908100762bac02c802320c22964646403b83d2018a011c3570076008c00f403b86ae37a419a8de91d4200ec34f803f153e0a5401e403f80760244117869f03f20e1201ec9df13c20d644f2403b9d4200ec12382451bd23d8a01dc9a91c5209046f48e0880470ecc8639080803f1d7417a4017835a165200acb731c71004633080fe801706fc6314009918e237c10288b080070a6c008819100163a747d28009000603cc00b400380063e8c00a8fa104ea1c5433a80110322002c74e8009007a3b4451080178862383a008c01500123e840018fa3007a3b447d2801720d2383c06e803b01e6004200bcfa50012000c01e8ed11a8a163400b801f1d3a002c0c980e91e69007e666864508d21e2200bcfa500063e8c7d084811c1e03740114015802e0054275801f0011008e0018fa3007a3b4401d80f3007e01cc7cf86750e1e125c2288455097e3a7200fc1bd0142076c859815e802f0054275800900063e8c0508cf915e2006c08d82531e6a3ea42a590650a560374496401583223514005804c80133e840508f0d003e002427b84f11f523e9c12981910316002c74e4009803e002401e8ed11e1a04140018fa31f420f5424080670116005434a886b234217b421a85290b7e005c7d4852b1e6a008c0c8819d1d3a010404f80ed0146196c7cb827b03ce095c3a78f90804706ec6dd8188802f3e840018fa307aa120478680090086103c00a869510d610d42d285bf0bda14a434d81d12342443c13a80a10382008c00b8f91008e01140258f9d00a23cd40c486d5003600c43d04051877a17840018fa30a5a1ba4315832d05a9012e24890ea808f070405080171f2200f476881050322012c79a8b5f008e3e740eb8dc08097064401e8ed1011e06743fd8e9d1f2e0104076809e808f070405080171f2200f4768810502e22d7c1b886b51f39008e7d080031f460f542408f0d0012010c20780150d2a21ac21a85bf0d36074487a91a104ea007c01e8ed1020a019c04580a11a8a3eac20085e70bc609847a480470cb6079c0118f35035e012c0228191024e080c051804d8fc23a72025c04b057a33ac139404b877a3e741ce837104f20acc1e6404583820284026402380ce000c7d1808b007a3b4408283d5008e196c0f381c1090221ac21a85bf0bda14a405080231f3a06d4022804b009b07842cc8100809700f4768804721ea46840c8819d024e3a7410180a2808b0ef41ce837117122c1a011c381157900560018fa31f423c3400483d50902007c01e8ed1020a019c04580a1029a14340848c6d06463ea479a8f9d04c23d240238023086a1c7c00a81eb0d563e42011c0a1011e1efc0018022808700f4768810500063e8c1ea848101421c34388886b210610d40a6850d021231b41918fa91e6a3e7404787bf00471aac200401f9c1e002406e803d1da200ec0018fa31f4212047d280f3008601ca004cfa508a2000c7d1845508a63a747cf84bf035204aa001cfa51f4200247cf80231c1e31ac33a870f237e03cc0308045003e3a74001804b1e1a33e457881bd00363cd4043804d03663ea42468d6e809b11ec0048f9f012602848c0829d01ce123c7d58089054a3e440cf8f9708a23592025c47b0006011402580091f3e008c7078c6b0cd61a4c8df80f300c202842868fa90b32047c05f8f35053a021c0d79180809700f47688103020a08da022c0091f3e01143358c6b0046383a022c4eb001201147cf4023803e) (ReplayFast.packedGroup 6 0x42cc477863b0c22048c18d86210c1635fc85980c507ea23c409280c70c761884859807b1346075c160407b824a01ec4ce89311696075c2d082b916a101ee092807b1342075c3288b7480f7145420284a30b4201ec1f48a0f084e400418286fc818b049482d897f1346267c062899d080a036e28a83e903a9031e31d861102460c6c305860f1afe42cc5b68b7f15a62d645bd80c716d2049403d89a520b62d8a063c40713d223d42128b62818b2b3c09289a0818337a416f8a311bde398427b8e52817f31ec5d3839317a9009e0138217048608f475e40bd9ab22adc14540b9817208ec36b40b9859a000a05bc4af06e502ce01483b2816302c447f8653122102c601b890b121a24443288909012a001401180b10412240c69185c50ed224143718da509660dac47340b19216008c48886510ca6242447f87bb11ce243401b85a1096608246d5405786b600da026c02906d619e2010c021012a00dc180867100ae085402688c301622322026c523009902c6202804d0c723da202bc02906b622ea026c98b0605008604a802106ae00a46d2803702660d6c47c8011080a1a04322859b00ad008618080b10aaa14943f58021009a351c1c8861509c2092435080370e4a082432c404d8aaa00842928301128a1c4a010c5250aaa0c0404a82991b5a26e412e80370116158c0328209060606341f98637043207cc0fa8853004219cc05982df00990086654802108e102c618080b11a8e1c9c1ff8559016e02ac7478197045220ca05bc09505fe0fd44c5867e816300dc04a8209016202dc1fa82ff060204fc05c8edd1d8a18e43308ee91baa108c77340b981620c044d58653194502de01b85570fd6082405b80b91116245c7ba895305c2252205cc20907d2098a05bc90311060fa405b40b1860204fc04a8011006e082405880b920ae155c3f586790bd60dac44b8c6904a20bac47340b9812a00dc171801105fe0fd433f8645017202dc444888f05a6144402b40b985fe082449c8263010a240c19888ee816300dc1048da7060218f4673905700260bfc05880b704c6240a05bc125014502c613188828147082418780c303721b8204ac7c5014624d431e8931126e194c3288913125e00146a38023012a22fc673853320ae1f5c009830d1252036421d892d0afa240204ac9370ca6244c00280230ca224bc498820b012a23ac05b8da506ae02c449940b7926e028c49a863d0ca224bc62580a3126a24dc49980df0ca6244c0028023012a23ac174863d0ca224bc6a38931125203642518656812b24dc3298913014624d431e8651125e351c443800500460cc41b590b30f7624046d2851112520bac04a40a3926e324c4988037000a008c10489b5125e028c480864106621c9c62588eb110e24a417482fc814724c401b800500460824186867c80c308245ad40379166018428880b70c760d5c01b88b1014607dc45488a7017a008c2d082dd0ebe1d9c3b4873f0dc61f04262865f113e42cc64640b7806e22c405181f7115202f401186210c5e18c445988ab113e168425185ac814722c445985a1006e028c455845b016e351c01b80c1114d028e01b88a705520302030c0a3024622dc03088ab0172201454e40b9916e028c05e8cb50ca222bc32981d7114501864588037114e018445483b50b4222ca030c061006e22c445985a1016e32a2030c0a3006e229c05e8cb51166018445840a3806e028c01b88b1017207dc45484cf0e7a1d5c05e80231a1626ba05cc0b9006e229c05f88ab13ba157406040bf817200dc45380bf115e345c29285550d5a22b41728ef3085a22d44cb80c0817f22c44528425116502e605f8037014702f40518357114e22c445985a10e8222a4369845b03ae02e205fc037114e02f405f813f018302f445880b9116502fe05e8023116202fc44d88b70ca222bc2ac872719ce228404788b4817f323401b80bd004622c405f80c1115207dc4d782eb05d22284198889e8183157409a8645165622dc83086510d22149445740bf817a008c45882011d2234fc187855d0dbe339c3ab8d89116900de64688b7017e02f401188b10ca222bc2ab87eb11420bac060889b001200dc18486df0eae348c45940c18aae1fac450887b1eea19144568f4302d200442f24037817a008c458820b0ca222bc2ab87eb114202fc43d83571b4a22ac01b88a5116a171411688a8817f32740eb88ae817b001464640bb800a008a05cc061115619cc2aa8af480c322dc03088b50a662a72030c5a108a222dc2df85e300c2194417188ae816f18f431f88b506420182059c2250436155c6b781c10b161f441d38569088a2a3a058c811138d028e01489ec814337a40f1408da2b6446c320863f160e006c31e90650aea00c455c80e501a606ec03c86630d321c64046409f843e272a04bc63d0c7e01fc58e40958996037a049c36b0da5012610585a305d609648f3878d0b9a1b7c36d804909361d6c8d68eef050a171c2e58a1d01da064c22b82b1090a06c48c7408f85d6082c8f386df0db61d6c8d68da10c920de2045c18b0d4211d2044c24d23cd021e4c58680810b0f9c1048f99096502061b4863105de00a435086790426354418e403f8c7219e2011c8e50046234c01e8557007d008e01188d711ca235446f88e101022364469807b97ee41cc380402380f6008c46a407b91a6)))) (q (q (ReplayFast.packedGroup 6 0x41b690b3071a01ac02f806d1d9607bc14480d880db081467d8edb048608d46ed89a91da9017e02b801309d600e41c6806b21663a8412d8691002613ac32285510b02017a035c00106da085202bc05700721984000801309d642cc1b68e9102ba1c942ca838d1eea00dc2c080c10129015e7ba804900aa00e400984eb0b02015a02fc037002613ac4ea806a80af00dc00984eb00020db485980570fe6297402f887303dd017e27584a90d46124a02bc057041206041c68ef680af004c27589d51d99012602a800106da157c3a980491eea02ac1e588331d221ea2024c0392166000400984eb008e1d4c2b78055006e0db41ab8057001202c417591e70db646b4792805f0946012446382511195012605881a323ce1b6c8d68f250dc60bac13e89750092023c3f2405f929a23044a887cb0091015e10a80570fdd015601c800106da04fc02a805f229e0d5c009803702461d4c02b865920b5017e1e587a880af0814104876314d62e1455140559d2234fa01cc00100ae017c627855b006e004c85980950072082447b8ce700da0152039c0370026000485983cb130608cc09c4039812a156c01c830280bf156c4a284e280af015c82e862680af004c2b7803700ae017c04a806d8a2e25a4634896c80bf156c01c869120b5015e00990b300aa069c04a4055995a453c3484013802600da013c4af00f61dea009c01300020db48598057004e048c02f806d0cc20154039805d0816085202ac06d024600041b6805500ee1c9470e407780020db4036866100be048c859807399fe07bc06c8a5d04420ce2036c073024642cc036807713ba33fc2ff80cf00f6056203bc06d00be0004039836d216607bc52e818b2166088432e80f9089e419c00d9057015d01b6000836d0c5e01dc0f790b30046220411080730316017c32e80f900d901ce00083cb158618bc000836d216601fc03b8cfb004601cc36f8583110101fe859800106da017c091844f003601ec8328cfb01b21e7c373841b08261fcc7278a4480f712ec018801b0f5501ce3ab807280ef12bc285407383de362c3f9405f80020db41ab90b317f61a7c6fb822f08c637a41188ea1003a00bc0fd838501a2038402f81590142367c65181ef19f6176444b80230fea02c2013c0570c5e004c000836d06ae42cc013869f1bee08bc2318de904623a8400e802f06520e1406880e102b2142c28384a1096e158c02f80a101e2008c058887d0a62231202fc2950159009e02b801300020f2c859800106da18bc02f898b0bd6009c036c62f21661614096402780be009c067806d1d220562036c0270bd6142c30e84af1aa20abc04a406988460252032c41b0129017e05b813e80af256c85988f10442262c859800111e2037c189869f1bee118c4af838500da0e6405840398d42453c274401780ca0252009c057002e01a4009862f00722514285403999ce18bc85981cf02b212ec08c817f2146017c30f40138002004c1e590b30ab2154c31781cf02b212ec03985048027004c2ac81e50aa60aa41fa85070072073c039d1650bf900e6000836d06ae42cc16382df1d42085404a800901620ce4044809f0842108c7be401380261d542e1864300e618bc00090b300ee00bc00d817d00720e244038121078a204c2fe40778ab2154c321862f21661dec30c80770bae073c0ac836480ef18bc3bd861d0c320e3c29b85da8027170c2ac855300e618bc000836d2166004c0e7807702b2141c8b28cea80ef00bc00d90a3100d01ce31790b3097101a60f2801701be01a4322825500c901a6859863d0c7e01fc226898b064e1a0a00bd05b0ade157c04583ff20ba005c02f80df010e105c342405f800242cc3058abe80af00041b680228073043c77d89ea802f262c3484001800a008c00b83010c76183c6bf90b3006e000402b838d09ca20fc041883d0f0216040638039051e01dc0c640578002015c01b8209002e0c0403d863b0c16183c0eb8145005a037409f82151d863b146e584210619000602b80370412005c180800100f618ec305860f2166017c0eb8145005a04fc10a8eca80bf03141614057806e42cc47b80db00010106110835b0005005e00b89311afe42cc18080010c76182c020802d00d21f1c32281bf04aa1b2c0ee805f105233aa020c9590602085420288f7116200241ad8f68802f015c180863b0c1642cc35080e7005a01a416f807300820a5c02e8725002d039e85980010b42015c3508301042a012c1f085b100f61da43718303061a0c3a02bc05705d200042d083e100f621e2041d14f09c9017e0098ce680030004041403980be00e404dcf6f047238da000c63b0c1e00042aa81d701760c043058cad0e25000605d83010c76182c000802d8c8a0b7c01685fc800318ec305905701760c040eb813f00f607b400088951286026c46440dd83b2083203dc07b01ba18ec3088123063607bc0eb808280f7037403d863b0c22048c18d860f13d2008c4a188b3126602144b840dba166036a06ec63b0c22048c18d802300f642cc01b80db84420d6c00180c788c63a841e640c584420d6c10480031bd23db203dc0c70c761844091831b0c4235fc859807b15962b444fa8ac7159e101406280db1591031631d86110636183c203803c80f7048c31d860f1afe42cc03d840713d223d447c88f111ee025421288ec80f7) (ReplayFast.packedGroup 6 0x15b442e4027804e38b40658ffc804f02540648e2e801f1484007862f016e1484317800f004d004e7ff8e33019a401a007c05f00261b4c29080bd0aba15543218633001e12bc019803910c2141428581cb067631141c38045091a0302022c0c101ca17d40ff40338026148432184af0da600cc01cc61b008d00ce01980130a4215743218633095e187c2d5879d029d00ce00985210aba12bc00e803306521eaa009c0df0a42004c5f284af0d5e2774022859f0c6602242d18039012e238c640805a812f011430289dd024600a4290800f095e167c18586df0eae168c35783e10da6025c31e8046812f05442da40458d5e0f84290801313ba048c007802901c201147d7809713c90386290801301be2b6202dc12f00b6003c2bd81370551037e29086331b4a0b3c29089dd0a3e1abc2848753002626e435e86450af2317206dc0db201d014e21d83e4805b001406f802d03ae015406f9057000a01dc3f98009042a0fd4029843b1ecd037e0eb80551316001465a80010c72029a06ecf691c02032c7b540dba02a14ac79e40d98ca62462045c08b017a138a06bc65312ed0256208809481ab105c04a40cd882a0252065c4190129032620f8094818f108404a40c588260252061c405012903062948586804b151401240bd8a9e009203cc1cb00f102ce00e82928073016c01c40af803e0bb2056c01f1d3d02a600f824a809b0f64026401389d6004a053c01f0cf1011602280c28143007c0cc4051803e014204fc01f0b75025e32989f28127195448c408f8c8202cc33c408b89620092044c64105ee187a042c69f045e118c5ae4031805e006c018812880eb18540c3405997820092026c4d70f09011e31983370c3d00fe2a88024807b1bec04a402580ea00940028967007a011c012803f012a01645b78c7f010a2952012c0010a2200140128047012a148c29288f3004625244aa82e90c5a128c4cb89650e56258a01fc93d00ee0004012905b131600fa023c0750176011c03a83310161011e4b1802500ea013482d8029012a011c52083e704c6080435980878fc22b0a023c0870052011a043c02500ea013482d80750662017c0148095190e2c545d68a57187a082438b404d809a2644832401980be0062012c02500e9020e1f4809480af082401b402580ae021c04a80010a4a144419880290106008c4b180b11292009444740878106008c00080570a46255400080570a22021c44788f305d2132c4b1820b0041021e00080570a4a252202bc05712cd020e002807580ea259a040c94b1122237203fc41d012901ee8f380b080f314041f64077803e00da03ac653123501ce490865512d501b64fb89951589017e04a836900be00a423b86611771017e1b480810da601d200fc073000a01cc02f835d123e0d5c4908925012a08843c9802905e61974036801f0c76148c346406d92422464215876d0ec21ce4322870117ee24542ad8916803f017c1ae835712420884039879300520bcc32e80950c2218bc31a831b1232007c48785171896247201dc3b30ef200ea035d081017a3d0202fc06d00d6163402f802280db01b400280291a9901ce022802280d701ac036c02911f901ae328802911e9011602f835b0052011202fc2cb06b600a447a800106b600a41ab8da50a4a23c447788eb014e23da02cc65112cd015e328896080ab149400040538c720002023c20904464252015c2f1005500d64248294801f014c4ee8521095e212c0238035001e18cc02a803900ae184c31f86d300b20fc40558bd71635016625785930bf1015e0298644807300e409d40558a4234aa029c047006a003c31984af0c86156c2ae87e30f3a16ac26f801d0f05011e2908035001e1abc4eb8cff0c8634ac14887e2806b003c17b82f9006a014c290804680a712bc05480cd00b22c02023c4af109615741498cff0d76177201ac2fb05f20bbc30b8047006a014c4028d470e75014e30b8cad05f20bdc177800f1952260c304821901f5011e0b68da71019003e029804705f6003c02a863d195204ea029c05500b204d4029853f1586077a02ac63d1952201404981de809311dc04a40478a42024c0238805095e189c0ef4047809218cc007863d008e12bc13f8c89071614fc09a81de8093011c319800f0c7a12bc13f8c890716014c56140478c7a1f8c0aa80c91df5003e085863d095e2aa42d385a905de003c09886d120fa032c06a80d71912369c16886a9062e0e7c680403982aa00c4319837517c5002e00583cc8003262c000803907ea005a000c001008e0a0441e4047800242cc00984eb0aba011c35080490c89000602a866100aa00041b68039002e017439283f880ab00041b6805700aa00dc00990b300be01b48a7806a80db127c27589d509ca26cc03680230412068a036cf091f1e13c47c4406b80020db4194801309d642cc602805500e5017e00083cb00be42cc02a81cc80bf1a8401b8013216613ac41b813880af015400984eb00ae153c2c04057802613ac02a80570962160202bc00106da015c01c84e100be339c2a4405f802613ac02a858080af330c4258bdb09c5015600080550aaa42cc01c83c7012e191202ac03907ea0d1c04a403980020db401180390aae3dd4322801309d600042ce825d0b160f1c246807880931a442f884f10d0100e602b804900aa00e401b801309d6)) (q (ReplayFast.packedGroup 6 0xa4023837f003d004601b80010052000c6d2801d0cf2045402380111a8e07bc00985fb05b201246478773086e0052009c0030002045402380291b4a007400982970ee60122009c001000604540148da5003a0124647844b0bf900460238001042a000c6d2801d005200ea001c003000200a400886610091004600180010052011c00880091ed23d9c04a80128023000401480110091000e00d80010062000c031800f0052011c350814107ea1dcc6e88e01004a00240a187f28007006c00780010052011c03780370026032c0248773191e3da411c8009056a000a012c0570045006e000801d00c6149c3188029008603d400d802f05f22acc02484d302f1006e03185270086004c000801d0c6200a402384370036086401c835105ee00940134039800210dc00d80630a4e007401c8073001a02f201ccaf1000200a4698805900921fa4022401b80c6149c021801300020074318802900362acc30d82f700920fcc02e802515e2056c03c80590072038c0db4025800201d40148003003a0f2403880df01ce009200ec0010c62083483280d1019e007400d843702b62acc064834a8087000401486150c8619e407e8148800301dc00081470026010c013402580b2009401f83f4808720dc0de800f0085012e329809a8083194c03340018002012c020804f0ca2029a027c00100961954020c041016a00dc47a8077009e25aa020c03711ea011c01189770082118c7508de9010a001c035404f84420e540438002809700dc02380ed009e004c0c586a100ee419400e822f041a034406780d301ca029404c804b1ed202547b3404f8316013c03e82aa8133000c11080630132040419782bf0c8e059478c40ed800202f2043c4631d4237a4035400180ee018c29280470002021c65180230ca603b2043c04700c61494000813f010e011c0318525000204fc00f41019fe202547f9400193161c9c03b8013018236940808e2f000238aa080c0c10196001c7f9406380ee262c031801281930bdc06440638202018c804410181aa032c71a40ff820203fc03480d51c79040671f902100ca409a07fce410196408a048c09101fe395406a8e6081ff01a4065904081f715942b6896e81d73e340328f84818f017c0158051018e001c80e40c780be00ac06080eb204e031c71f40eb81d2020c07540f9802618e47c64001800205aa036c00100d903de00086ec81eb000458540bf800202fa079c0010dfd03c6000899a81df00041b340ed800226aa075c0010c9d001e000800681d3000418f40e78002424a072c0010ef10386000882c81bf000485a40dd8002207206dc001123103660008916819300041db40c180020eca05ec00103bd02ee00089148173000448f40b78002221205ac001123902ce0008922814f000449240a3800227da04fc00115b50276000892081370004474409780020dba049c00114d9022600088bc8103000456a404d80020132029c00100a5004e03b801280e7000417d802f0c6210dc1a88a6713b5019e000868c8027004c809900700ca031471986a11ffd004e000804701023b84039801303be36940339006802702244c58012811301cc6c0905b07e901ce00090070a4a0224061807281130004007809312ad0206023837f229e012200cc019008d018e0348e2e80ab000400780d880a7194c4cc402d8002086c0d2400b80020362002c0630003000431c800b000200142758089005a149a00fc0551dc10016005801f000a251a00fc037001602ec00080050a4e00b400f8958800b001400580530002148c044815701010226000800500ee014c005813f0a223c440298005001604fc03b8055010f1a8476e8ee1012a3b7a00fc01f0106028a038c21d006e022404d405380a601c482d405380160fd40028053006e01dc6bd80971ece021c0044097800a01dc3308215016a38b416f8e9280ab37440658ede8017000431c80550016025c0388cad097d015602a800100161364673800505be10e43f580b280ab001403b800b0d42085401dc00901b9002e000803b04b618e404b8055001500ee00086390075025e2ae80010c8a18e4038c077131619e2023c05f008e025c0028651003e01c2023c097003e00140238a27008e298a04bc07f00a23fcc028807f131638ac0658ff680a3001402840898112291c4b740898ada025a023c04700ff001402f802b000d011e002805f008e014601583b2808f017c03f805115be01f402380890a4a01dc7158037013e0c5404e80cb1fe5027e31a8e2b1aa209dc0648ff6811301dc7158ff900ca3fca028c07f006e007c6f480030cc2014203fc05f000a420400380051316017c84083b305e6027c01b406b803e38ac7b282431fb501360cd81de8057029c015864105e218e418c8aeb0c6a02dc01dc077009100ae178800500be072401586370032003c285803b014e005a01dc2f10c8201346a88d048057029c0028aeb005635fc01d808f011100ee1dd875307e900ae01d800500be00ac03b8003014e00dc530806b047a38b403f80b880d738840638fdc80770bc418c800500be00ec03540b789ba3542053d14f0cc2341204bc56712ad024681e904900ca3972047c55d0aaa00040ef40898032011c322405b89aa02ba023c6410cf2029c0478029012215d2022c0db0073060c065900b1e7614ac802403392b6) (q (ReplayFast.packedGroup 5 0x226447e837b02d200fc322400180020022001c0d7000600dc002802b00be005c329800f0026003400c805a80070014015805f000e0054002801d131614e40418e3b0022407c0348002800b002c00280d68007000c0634019800600f200bc00301d1005600183f48027000c5b4400f80063192006c0031745002e04e8005800a25cc32980b9000b00140068023001600dc81c80a70e1602c432a872712dd00360118037001a003c10a80130ea6194c10490950ed21b8c01486070ece1cfc000862302c202ec1f584c900ca03544c58e068027003c01180370412005432986df08be0222007c00d0016048c007855f20b602ac04681aa801f008c01b8209001e005432986df0f7202ea007c00d0c82351c020400d8046002c0928653016d002e0118037212a008c01b82090ed21b8c016400580060012004c5a10141000e00880030032022c00680248007000c00880190115000e001800b1316003c0088027038232c407b849101fe002404e8393016100260618001208640fc0348e568007002c00480250aba262c009800f12de14943d2825d00320f6c0018cb11ae603dc248848d0c320d5410f8d7d0bbe25e44bb83e10c52030c2d285bd0eda1d84300897280170024012855d1316017c00780db12b6005c29287a504ba000c65883e101ee03fc005801a802f004c02a896e80271634004805f001e03844c580f113a2004400980ff0122005c013856700660f8406d801b97522c3c01b826b017d00668a7801f00050026007801900350006017804b0022178402f8031004200ec01c8215006e008c0048043006a381410f8d7d0002030c06280a90bb21afc77d806112b1010e02f8215002201a4075403b8042017c00885e10072002410a8e091f0e032c07c403984b617f2010c27b00be008c32986510172008405a40359bf616dc70240318bc6194c059402f8ca600bc00c802b006e0c8c003800f01b202e4058808300b500be32980310bc6238c2f0809f01ba0c8c31180a300da00d404985b3005e08bc0608053010202bc00886eb1f661d6468780d51f6100d6191827b015a136c10382150186033403280db0022003c7a88f7f191e08ba018c3010646006a017c63d0ac233c4136802f01de186430d860d02a600d2017c8430ac233c413680f30c360712000c33d000100b603b830e805301dc184401fa29e007c65686910d0a03543404027850e03ec0484025801e02f40168286803f023c1738177229e213c322401d80be014200dc0970001005603b807b0045004e045804d00b1004631c80008007000431c80168003000401480031b4a00740248011000636940008063003a) (ReplayFast.packedGroup 1 0xc002802b00be001c01b80b9013a02c405380010135001e03f80048007000c06b8037000a00ac02f80070ca6001400e802b1316017c2ba905b0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35251 : (runProg 6 (evenMask 217) (s35251,get4 s35251 0) p35251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h116 h118 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u120 (R u116 Z2697 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2703 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2709 116) 120) 124)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s35251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4152 u84 84),Z7744,(R u1 Z4 1)⟩,⟨Z864,(R (R Z5082 u84 84) u114 114),Z864,Z864⟩,⟨Z1767,(R Z5659 u100 100),Z1767,Z1767⟩,⟨(R u57 Z2941 57),Z6796,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4736 u12 12) u76 76),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5818 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3384,Z6898,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨Z2222,Z6192,Z2222,Z2222⟩,⟨Z3613,Z7205,Z3613,Z3613⟩⟩,⟨⟨Z635,(R (R Z4909 u84 84) u100 100),Z635,Z635⟩,⟨Z1487,(R Z5505 u127 127),Z1487,Z1487⟩,⟨(R Z2448 u127 127),(R Z6552 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3823,Z7543,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4319,(R (R Z7777 u99 99) u104 104),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5114 u84 84) u127 127),Z926,Z926⟩,⟨Z1833,(R (R Z5692 u100 100) u127 127),Z1833,Z1833⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨Z270,(R (R (R Z4754 u12 12) u76 76) u84 84),Z270,Z270⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R (R Z5856 u114 114) u115 115) u127 127),Z2083,Z2083⟩,⟨Z3443,Z6968,Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R (R Z4833 u12 12) u76 76) u115 115),Z436,Z436⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5403 u114 114) u115 115),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u124 Z2271 124),(R Z6268 u99 99),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3666,Z7257,Z3666,Z3666⟩⟩,⟨⟨Z683,(R Z4960 u114 114),Z683,Z683⟩,⟨Z1579,(R Z5541 u127 127),Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R (R Z6636 u99 99) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3884,(R Z7590 u99 99),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4480 u100 100),(R Z7827 u99 99),(R u1 Z40 1)⟩,⟨Z981,(R Z5140 u84 84),Z981,Z981⟩,⟨Z1902,(R Z5731 u127 127),Z1902,Z1902⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6852,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4774 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R (R Z5306 u115 115) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2131,(R Z6012 u104 104),Z2131,Z2131⟩,⟨Z3512,Z7084,Z3512,Z3512⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1379,Z5435,Z1379,Z1379⟩,⟨Z2336,Z6404,Z2336,Z2336⟩,⟨Z3715,(R Z7372 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5020 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u64 Z1615 64),(R Z5594 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2735,Z6721,Z2735,Z2735⟩,⟨(R (R Z3998 u12 12) u76 76),(R Z7614 u99 99),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5174 u84 84),Z1047,Z1047⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5774 u114 114) u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3322,Z6878,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R Z5351 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2183 u122 122),Z6092,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3569,(R Z7132 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z545,(R (R Z4876 u12 12) u76 76),Z545,Z545⟩,⟨(R Z1415 u12 12),Z5460,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2396,Z6472,Z2396,Z2396⟩,⟨Z3776,(R Z7515 u99 99),Z3776,Z3776⟩⟩,⟨⟨(R u80 Z808 80),(R Z5058 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1712,Z5628,Z1712,Z1712⟩,⟨Z2825,Z6751,Z2825,Z2825⟩,⟨(R (R Z4034 u12 12) u76 76),Z7693,(R (R Z4034 u12 12) u76 76),(R (R Z4034 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4186 u84 84) u127 127),(R Z7750 u99 99),(R u1 Z12 1)⟩,⟨Z879,(R Z5088 u84 84),Z879,Z879⟩,⟨Z1787,(R (R Z5671 u100 100) u127 127),Z1787,Z1787⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6802,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4740 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5227,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5824 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3390,Z6907,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4819 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5381 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2238,(R Z6208 u99 99),Z2238,Z2238⟩,⟨Z3641,Z7212,Z3641,Z3641⟩⟩,⟨⟨Z647,Z4930,Z647,Z647⟩,⟨(R Z1497 u94 94),Z5513,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2452 u127 127),(R Z6576 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3833,(R Z7549 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4340,(R Z7788 u104 104),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5126 u84 84) u127 127),Z943,Z943⟩,⟨Z1871,(R (R Z5698 u100 100) u115 115),Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z6835,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z292,(R (R (R Z4758 u12 12) u76 76) u84 84),Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5276 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5960,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1349,(R (R Z5411 u115 115) u127 127),Z1349,Z1349⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨Z3677,Z7262,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z693 80),Z4984,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1584,(R Z5558 u127 127),Z1584,Z1584⟩,⟨(R u121 Z2551 121),(R Z6656 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3939,Z7594,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4510 u100 100) u127 127),(R Z7843 u104 104),(R u1 Z44 1)⟩,⟨(R Z992 u52 52),(R Z5150 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1920,(R Z5737 u127 127),Z1920,Z1920⟩,⟨(R u64 Z3220 64),(R Z6858 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1183,Z5317,Z1183,Z1183⟩,⟨(R (R Z2157 u46 46) u58 58),Z6032,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3524,(R Z7090 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4860 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,(R Z5442 u127 127),Z1386,Z1386⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨Z3722,Z7491,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z748 71),Z5032,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1640 80),Z5609,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6726 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7624 u104 104),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4636,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z5193,Z1054,Z1054⟩,⟨Z1968,(R (R Z5782 u115 115) u127 127),Z1968,Z1968⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨Z334,(R (R Z4800 u12 12) u76 76),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5355 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u122 122),Z6120,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3575,Z7148,Z3575,Z3575⟩⟩,⟨⟨Z609,(R (R (R Z4883 u12 12) u76 76) u114 114),Z609,Z609⟩,⟨(R u124 Z1424 124),(R Z5472 u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2407,Z6492,Z2407,Z2407⟩,⟨Z3783,(R Z7524 u99 99),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z814 1),(R Z5064 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5634,Z1726,Z1726⟩,⟨Z2839,Z6756,Z2839,Z2839⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),Z7708,(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4212,Z7756,(R u1 Z16 1)⟩,⟨Z907,(R Z5095 u84 84),Z907,Z907⟩,⟨Z1819,(R (R Z5675 u100 100) u115 115),Z1819,Z1819⟩,⟨(R u121 Z2957 121),Z6810,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4744 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5243,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5834 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3417,Z6919,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨Z2242,Z6232,Z2242,Z2242⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩,⟨⟨Z652,Z4941,Z652,Z652⟩,⟨Z1554,(R Z5523 u100 100),Z1554,Z1554⟩,⟨(R u64 Z2460 64),Z6592,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3840,Z7568,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4390,(R Z7800 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5130 u84 84) u100 100),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1888,(R Z5712 u115 115),Z1888,Z1888⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6842,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z296,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5287 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5980,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3488,Z6998,Z3488,Z3488⟩⟩,⟨⟨Z476,(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),Z476,Z476⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨(R (R Z2318 u46 46) u61 61),Z6360,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3691,(R Z7283 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5001 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5565 u127 127),Z1600,Z1600⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6680 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7600 u104 104),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4532 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5157 u84 84),Z1025,Z1025⟩,⟨Z1924,(R Z5749 u127 127),Z1924,Z1924⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6864 u99 99) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4786 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R Z5322 u115 115),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2163,Z6052,Z2163,Z2163⟩,⟨Z3534,Z7097,Z3534,Z3534⟩⟩,⟨⟨Z519,(R (R Z4864 u12 12) u76 76),Z519,Z519⟩,⟨Z1391,(R Z5447 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6436,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3737,Z7497,Z3737,Z3737⟩⟩,⟨⟨(R u80 Z788 80),Z5038,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1663 1),(R Z5616 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z6738,Z2758,Z2758⟩,⟨(R (R Z4014 u12 12) u76 76),Z7643,(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4652 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1070,Z5198,Z1070,Z1070⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5795 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4804 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),(R Z5359 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6144 u99 99),Z2198,Z2198⟩,⟨Z3585,(R Z7158 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z620,(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),Z620,Z620⟩,⟨Z1447,(R Z5483 u115 115),Z1447,Z1447⟩,⟨Z2423,Z6512,Z2423,Z2423⟩,⟨Z3789,Z7530,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z843 65),(R Z5069 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5642 u114 114) u127 127),Z1743,Z1743⟩,⟨(R Z2850 u56 56),Z6766,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4088,Z7733,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4232 u114 114),Z7767,(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5103 u84 84) u100 100),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1825,(R Z5683 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z266,(R (R (R Z4750 u12 12) u76 76) u127 127),Z266,Z266⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5257 u100 100) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2053 u56 56),(R Z5843 u115 115),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3427,Z6951,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4829 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5397 u114 114),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2253,Z6252,Z2253,Z2253⟩,⟨Z3658,(R Z7250 u99 99),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4951 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,(R (R Z5531 u100 100) u127 127),Z1566,Z1566⟩,⟨(R u80 Z2487 80),Z6616,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3866,(R Z7581 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4418 u127 127),(R Z7820 u99 99),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5134 u84 84) u100 100),Z973,Z973⟩,⟨Z1897,Z5718,Z1897,Z1897⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6847,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4768 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1165 71),Z5294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5996,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3503,Z7039,Z3503,Z3503⟩⟩,⟨⟨Z486,(R (R Z4849 u12 12) u76 76),Z486,Z486⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨Z2326,Z6380,Z2326,Z2326⟩,⟨Z3708,Z7329,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z725 7),(R Z5011 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u127 127),(R Z5583 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),Z6713,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7607 u104 104),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4556,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5168 u84 84),Z1032,Z1032⟩,⟨Z1937,(R Z5768 u114 114),Z1937,Z1937⟩,⟨Z3318,(R Z6869 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4790 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z5345,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,(R Z6076 u99 99),Z2173,Z2173⟩,⟨Z3550,Z7119,Z3550,Z3550⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1395,(R (R Z5453 u100 100) u127 127),Z1395,Z1395⟩,⟨(R u126 Z2390 126),Z6456,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3756,(R Z7505 u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5046 u114 114) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1694 65),(R Z5624 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2767 u118 118),(R Z6743 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7662 u104 104),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4720 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1075,(R Z5203 u115 115),Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R Z5801 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,(R Z6894 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4808 u12 12) u76 76) u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5367 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6172,Z2210,Z2210⟩,⟨Z3606,Z7175,Z3606,Z3606⟩⟩,⟨⟨Z625,(R (R (R Z4900 u12 12) u76 76) u127 127),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5493 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,Z6536,Z2432,Z2432⟩,⟨Z3805,(R Z7539 u99 99),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5076 u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5653 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z6774 u104 104),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4128 u84 84),Z7737,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4154 u84 84),Z7745,(R u1 Z5 1)⟩,⟨Z869,(R (R Z5083 u84 84) u115 115),Z869,Z869⟩,⟨Z1770,(R (R Z5662 u100 100) u127 127),Z1770,Z1770⟩,⟨(R u57 Z2945 57),Z6798,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R (R Z4737 u12 12) u76 76),Z194,Z194⟩,⟨Z1088,(R Z5216 u114 114),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5819,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R Z4816 u12 12) u76 76),Z387,Z387⟩,⟨Z1290,(R Z5376 u114 114),Z1290,Z1290⟩,⟨Z2234,Z6196,Z2234,Z2234⟩,⟨Z3620,Z7206,Z3620,Z3620⟩⟩,⟨⟨Z637,(R (R Z4915 u84 84) u114 114),Z637,Z637⟩,⟨Z1490,(R Z5509 u100 100),Z1490,Z1490⟩,⟨Z2449,Z6560,Z2449,Z2449⟩,⟨Z3824,Z7545,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4328,(R Z7778 u99 99),(R u65 Z25 65)⟩,⟨Z938,(R (R Z5115 u84 84) u100 100),Z938,Z938⟩,⟨Z1836,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1836,Z1836⟩,⟨(R u57 Z3029 57),Z6831,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z272,(R (R (R Z4755 u12 12) u76 76) u84 84),Z272,Z272⟩,⟨(R u7 Z1137 7),(R Z5271 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5859 u114 114) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3445,Z6974,Z3445,Z3445⟩⟩,⟨⟨Z440,(R (R Z4834 u12 12) u76 76),Z440,Z440⟩,⟨Z1341,(R Z5404 u114 114),Z1341,Z1341⟩,⟨(R u124 Z2274 124),Z6272,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3670,(R Z7258 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z687,(R Z4961 u115 115),Z687,Z687⟩,⟨Z1580,(R Z5550 u127 127),Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z6640 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3895 u12 12) u76 76),Z7591,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4488 u100 100),(R Z7829 u99 99),(R u1 Z41 1)⟩,⟨Z982,(R Z5141 u84 84),Z982,Z982⟩,⟨Z1903,(R Z5732 u114 114),Z1903,Z1903⟩,⟨(R u126 Z3198 126),Z6853,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4775 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5309 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨Z3517,Z7085,Z3517,Z3517⟩⟩,⟨⟨Z491,(R (R (R Z4854 u12 12) u76 76) u115 115),Z491,Z491⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3716,(R Z7380 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z742 71),Z5021,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1624 64),(R (R Z5597 u100 100) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2738,Z6723,Z2738,Z2738⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7615 u99 99),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R Z5177 u84 84) u127 127),Z1049,Z1049⟩,⟨Z1955,(R Z5775 u114 114),Z1955,Z1955⟩,⟨Z3324,Z6880,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4795 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R Z5352 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2185 u122 122),Z6100,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3570,(R Z7145 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R (R Z4877 u12 12) u76 76) u114 114),Z599,Z599⟩,⟨(R (R Z1419 u12 12) u60 60),(R Z5463 u127 127),(R (R Z1419 u12 12) u60 60),(R (R Z1419 u12 12) u60 60)⟩,⟨Z2401,(R Z6476 u104 104),Z2401,Z2401⟩,⟨Z3778,Z7518,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5059 u84 84),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1713,(R Z5631 u127 127),Z1713,Z1713⟩,⟨Z2836,Z6753,Z2836,Z2836⟩,⟨(R (R Z4036 u12 12) u76 76),Z7701,(R (R Z4036 u12 12) u76 76),(R (R Z4036 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4190,(R Z7751 u99 99),(R u1 Z13 1)⟩,⟨Z882,(R Z5089 u84 84),Z882,Z882⟩,⟨Z1788,(R Z5672 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z6803,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4741 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R Z5229 u114 114),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5827 u114 114) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3412,Z6909,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5382,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2239 u99 99),Z6212,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3642,Z7216,Z3642,Z3642⟩⟩,⟨⟨Z649,(R Z4931 u114 114),Z649,Z649⟩,⟨(R Z1498 u94 94),(R Z5515 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2453 u127 127),Z6580,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3835,Z7554,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,Z7791,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5127 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1876,Z1876⟩,⟨(R u57 Z3033 57),Z6839,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z293,(R (R (R Z4759 u12 12) u76 76) u84 84),Z293,Z293⟩,⟨(R u7 Z1145 7),Z5278,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),Z5964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3455,Z6988,Z3455,Z3455⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1352,(R Z5414 u127 127),Z1352,Z1352⟩,⟨Z2310,Z6292,Z2310,Z2310⟩,⟨Z3679,(R Z7267 u104 104),Z3679,Z3679⟩⟩,⟨⟨(R Z703 u94 94),(R Z4985 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1585,Z5559,Z1585,Z1585⟩,⟨(R (R Z2556 u114 114) u115 115),Z6664,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨(R (R Z3976 u12 12) u76 76),Z7596,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4516,(R Z7845 u104 104),(R u65 Z62 65)⟩,⟨(R Z994 u52 52),(R (R Z5151 u84 84) u114 114),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1921,(R Z5739 u114 114),Z1921,Z1921⟩,⟨(R u64 Z3221 64),Z6859,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4780 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,Z5318,Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),Z6036,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3525,Z7091,Z3525,Z3525⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4861 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1388,(R Z5443 u100 100),Z1388,Z1388⟩,⟨Z2347,(R Z6424 u99 99),Z2347,Z2347⟩,⟨Z3725,Z7492,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z749 71),(R Z5035 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1649 80),Z5610,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6734,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R Z4009 u12 12) u76 76),Z7627,(R (R Z4009 u12 12) u76 76),(R (R Z4009 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4646 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z5194,Z1056,Z1056⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5785 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5356 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨Z3577,Z7149,Z3577,Z3577⟩⟩,⟨⟨Z612,(R (R (R Z4884 u12 12) u76 76) u115 115),Z612,Z612⟩,⟨(R u124 Z1427 124),Z5474,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2411,Z6496,Z2411,Z2411⟩,⟨Z3784,(R Z7526 u104 104),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R Z5065 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5637 u127 127),Z1729,Z1729⟩,⟨Z2842,(R Z6757 u99 99),Z2842,Z2842⟩,⟨Z4064,(R (R Z7713 u99 99) u104 104),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4216,(R Z7759 u104 104),(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R (R Z5096 u84 84) u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,(R Z5676 u100 100),Z1820,Z1820⟩,⟨(R u121 Z2958 121),(R Z6811 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5246 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5838 u114 114) u115 115),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3422,Z6922,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5391 u114 114),Z1317,Z1317⟩,⟨Z2243,Z6240,Z2243,Z2243⟩,⟨Z3649,Z7229,Z3649,Z3649⟩⟩,⟨⟨Z657,Z4945,Z657,Z657⟩,⟨Z1557,(R Z5524 u100 100),Z1557,Z1557⟩,⟨(R u64 Z2462 64),Z6600,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3841,Z7569,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4392,(R Z7808 u104 104),(R u65 Z33 65)⟩,⟨(R Z969 u115 115),(R (R Z5131 u84 84) u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u121 Z3060 121),(R Z6843 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z297,(R (R (R (R Z4763 u12 12) u76 76) u84 84) u115 115),Z297,Z297⟩,⟨(R u71 Z1158 71),Z5288,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7011 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z483,(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),Z483,Z483⟩,⟨Z1363,Z5423,Z1363,Z1363⟩,⟨(R (R Z2320 u46 46) u61 61),Z6364,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3694,(R Z7313 u99 99),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z720 7),Z5005,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1601 u127 127),(R (R Z5576 u114 114) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6688 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7601,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4536 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5160 u84 84) u115 115),Z1027,Z1027⟩,⟨Z1925,(R Z5756 u115 115),Z1925,Z1925⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6865 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5326 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2164,Z6056,Z2164,Z2164⟩,⟨Z3545,Z7098,Z3545,Z3545⟩⟩,⟨⟨Z532,(R (R (R Z4867 u12 12) u76 76) u127 127),Z532,Z532⟩,⟨Z1392,(R (R Z5448 u100 100) u114 114),Z1392,Z1392⟩,⟨(R u126 Z2384 126),Z6440,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3738,Z7498,Z3738,Z3738⟩⟩,⟨⟨(R u80 Z794 80),(R Z5041 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z6739,Z2761,Z2761⟩,⟨(R (R Z4016 u12 12) u76 76),(R Z7647 u104 104),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4660,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1072,Z5199,Z1072,Z1072⟩,⟨(R Z1975 u118 118),(R Z5796 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3357,Z6891,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4805 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),(R (R Z5362 u100 100) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6148,Z2200,Z2200⟩,⟨Z3589,Z7159,Z3589,Z3589⟩⟩,⟨⟨Z621,(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),Z621,Z621⟩,⟨Z1458,(R Z5487 u127 127),Z1458,Z1458⟩,⟨Z2425,(R Z6516 u104 104),Z2425,Z2425⟩,⟨Z3792,Z7531,Z3792,Z3792⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5072 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5643 u115 115),Z1756,Z1756⟩,⟨Z2851,Z6769,Z2851,Z2851⟩,⟨Z4096,(R Z7734 u99 99),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4236 u115 115),(R Z7769 u99 99),(R u65 Z21 65)⟩,⟨(R Z915 u114 114),(R Z5105 u84 84),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1827,(R (R Z5686 u100 100) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,(R (R (R Z4751 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨(R (R Z1128 u94 94) u118 118),Z5260,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2054 u56 56),(R (R Z5846 u115 115) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3428,Z6955,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4830 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5398 u115 115),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2264 u12 12),Z6256,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3661,Z7251,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z679 80),Z4953,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u80 Z2493 80),Z6620,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3868,Z7584,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4420 u127 127),(R (R Z7823 u99 99) u104 104),(R u1 Z37 1)⟩,⟨Z975,(R (R (R Z5137 u84 84) u100 100) u127 127),Z975,Z975⟩,⟨Z1898,(R Z5724 u127 127),Z1898,Z1898⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),Z6848,(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4769 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5297 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z6000,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3505,Z7045,Z3505,Z3505⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4850 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,(R Z5431 u100 100),Z1373,Z1373⟩,⟨Z2330,(R Z6384 u104 104),Z2330,Z2330⟩,⟨Z3710,(R Z7355 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5012,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1605 u127 127),(R Z5587 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u52 52),Z6717,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R (R Z3992 u12 12) u76 76),Z7608,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5171 u84 84) u127 127),Z1038,Z1038⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5769 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3319,(R Z6874 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4791 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R Z5346 u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨Z3563,Z7124,Z3563,Z3563⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4871 u12 12) u76 76) u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1396,Z5456,Z1396,Z1396⟩,⟨(R u126 Z2391 126),Z6460,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3757,Z7508,Z3757,Z3757⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5047 u115 115),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1695 65),Z5625,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2769 u118 118),Z6744,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R (R (R Z4026 u12 12) u76 76) u114 114),Z7688,(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z5806 u114 114) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4809 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5369,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6180,Z2216,Z2216⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩,⟨⟨Z626,(R Z4904 u84 84),Z626,Z626⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5498 u114 114) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,Z6540,Z2434,Z2434⟩,⟨Z3806,Z7540,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z853 65),(R Z5079 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5656 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6793,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4131 u84 84),Z7738,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4168 u84 84) u114 114),(R Z7748 u99 99),(R u1 Z6 1)⟩,⟨Z875,(R Z5084 u84 84),Z875,Z875⟩,⟨Z1773,(R (R Z5667 u100 100) u115 115),Z1773,Z1773⟩,⟨(R u57 Z2946 57),(R Z6799 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4738 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5822 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3386,Z6901,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4817 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1291,(R Z5377 u115 115),Z1291,Z1291⟩,⟨(R Z2236 u99 99),Z6200,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩,⟨⟨Z644,Z4921,Z644,Z644⟩,⟨(R Z1495 u94 94),Z5511,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2450 u127 127),Z6568,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3825,(R (R Z7547 u99 99) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4332,(R Z7779 u99 99),(R u65 Z26 65)⟩,⟨Z940,(R Z5117 u84 84),Z940,Z940⟩,⟨(R Z1839 u52 52),(R (R Z5694 u100 100) u114 114),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3030 57),(R Z6832 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z287,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z287,Z287⟩,⟨(R u7 Z1139 7),(R Z5272 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5865 u115 115) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,Z6976,Z3446,Z3446⟩⟩,⟨⟨Z459,(R (R (R Z4837 u12 12) u76 76) u127 127),Z459,Z459⟩,⟨Z1346,(R (R Z5407 u114 114) u127 127),Z1346,Z1346⟩,⟨(R u124 Z2280 124),(R Z6276 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3674,Z7259,Z3674,Z3674⟩⟩,⟨⟨(R u80 Z689 80),(R Z4965 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1581,Z5551,Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z6644 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z3903 u84 84),(R Z7592 u104 104),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4492 u100 100) u114 114),(R Z7831 u99 99),(R u1 Z42 1)⟩,⟨Z984,(R (R Z5142 u84 84) u114 114),Z984,Z984⟩,⟨Z1905,(R Z5733 u115 115),Z1905,Z1905⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z6856 u99 99),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4776 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5314,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6020,Z2140,Z2140⟩,⟨Z3519,Z7087,Z3519,Z3519⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1384,(R Z5437 u114 114),Z1384,Z1384⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨Z3718,Z7392,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z745 71),(R Z5028 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5607 u127 127),Z1637,Z1637⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6724 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),Z7620,(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4624,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R (R Z5182 u84 84) u114 114) u127 127),Z1051,Z1051⟩,⟨Z1957,(R (R Z5778 u114 114) u127 127),Z1957,Z1957⟩,⟨Z3326,Z6882,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5353 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u122 122),Z6104,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩,⟨⟨Z602,(R (R Z4879 u12 12) u76 76),Z602,Z602⟩,⟨(R (R Z1420 u12 12) u60 60),Z5464,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨Z2402,Z6480,Z2402,Z2402⟩,⟨Z3780,Z7522,Z3780,Z3780⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5060 u84 84),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1723,(R Z5632 u114 114),Z1723,Z1723⟩,⟨Z2837,Z6754,Z2837,Z2837⟩,⟨(R (R (R Z4045 u12 12) u76 76) u127 127),(R Z7705 u99 99),(R (R (R Z4045 u12 12) u76 76) u127 127),(R (R (R Z4045 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R Z7753 u99 99),(R u1 Z14 1)⟩,⟨Z885,(R (R Z5090 u84 84) u100 100),Z885,Z885⟩,⟨Z1790,(R Z5673 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2955 121),Z6807,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4742 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5231,Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5828 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3413,(R Z6912 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5383,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2240 u99 99),(R Z6216 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3644,Z7217,Z3644,Z3644⟩⟩,⟨⟨Z650,Z4933,Z650,Z650⟩,⟨Z1499,(R Z5516 u115 115),Z1499,Z1499⟩,⟨Z2454,(R Z6584 u104 104),Z2454,Z2454⟩,⟨Z3837,(R Z7557 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4348 u114 114),(R (R Z7798 u99 99) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5128 u84 84) u100 100),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1879,(R (R Z5704 u100 100) u127 127),Z1879,Z1879⟩,⟨(R u57 Z3034 57),Z6840,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,(R (R (R Z4760 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u7 Z1146 7),(R Z5284 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2102 57),Z5968,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩,⟨⟨Z472,(R (R (R Z4841 u12 12) u76 76) u100 100),Z472,Z472⟩,⟨Z1353,(R Z5419 u100 100),Z1353,Z1353⟩,⟨Z2313,Z6352,Z2313,Z2313⟩,⟨Z3689,(R (R Z7273 u99 99) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z705,Z4987,Z705,Z705⟩,⟨Z1590,(R Z5561 u115 115),Z1590,Z1590⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6672,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7597,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4520,(R Z7847 u104 104),(R u65 Z63 65)⟩,⟨(R Z996 u52 52),(R Z5153 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1922,(R (R Z5742 u114 114) u127 127),Z1922,Z1922⟩,⟨Z3231,Z6860,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4784 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,Z5320,Z1203,Z1203⟩,⟨(R (R Z2161 u46 46) u58 58),Z6040,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3530,Z7092,Z3530,Z3530⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4862 u12 12) u76 76) u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1389,(R Z5445 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3727,Z7493,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z751 71),(R Z5036 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5612 u115 115),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2745 u61 61),Z6735,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R (R Z4010 u12 12) u76 76),Z7631,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z5195,Z1058,Z1058⟩,⟨(R Z1972 u104 104),(R Z5790 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4802 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5357 u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6128,Z2194,Z2194⟩,⟨Z3579,(R (R Z7153 u99 99) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z615,(R (R Z4885 u12 12) u76 76),Z615,Z615⟩,⟨(R u124 Z1433 124),(R Z5480 u127 127),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2413,Z6500,Z2413,Z2413⟩,⟨Z3786,Z7527,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z823 1),(R Z5066 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,(R (R Z5638 u114 114) u115 115),Z1734,Z1734⟩,⟨(R Z2848 u56 56),(R Z6759 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4076 u100 100),(R Z7714 u99 99),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R Z7760 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R Z5101 u84 84) u127 127),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1822,(R (R Z5679 u100 100) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R Z6813 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R (R (R Z4746 u12 12) u76 76) u115 115),Z247,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5249 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2041,(R Z5839 u114 114),Z2041,Z2041⟩,⟨Z3424,Z6924,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4827 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5392 u115 115),Z1322,Z1322⟩,⟨Z2244,Z6244,Z2244,Z2244⟩,⟨Z3651,Z7244,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4946 u114 114),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1560,(R (R Z5527 u100 100) u115 115),Z1560,Z1560⟩,⟨(R u64 Z2471 64),(R Z6604 u99 99),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3854,Z7575,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4402 u115 115),(R Z7809 u104 104),(R u65 Z34 65)⟩,⟨Z971,(R (R (R Z5132 u84 84) u100 100) u114 114),Z971,Z971⟩,⟨Z1894,(R Z5716 u127 127),Z1894,Z1894⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6844,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z298,(R (R (R Z4764 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨(R u71 Z1161 71),(R Z5291 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5988,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R (R Z7017 u99 99) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z484,(R (R (R Z4845 u12 12) u76 76) u100 100),Z484,Z484⟩,⟨Z1369,(R Z5425 u114 114),Z1369,Z1369⟩,⟨Z2323,Z6368,Z2323,Z2323⟩,⟨Z3696,Z7322,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R Z5007 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u127 127),(R Z5577 u115 115),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6700,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R (R Z3986 u12 12) u76 76),Z7602,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4552 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,(R Z5165 u84 84),Z1028,Z1028⟩,⟨Z1928,(R Z5760 u127 127),Z1928,Z1928⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6866 u99 99),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4788 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1208 u56 56),Z5327,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨Z3546,Z7103,Z3546,Z3546⟩⟩,⟨⟨Z535,(R (R Z4868 u12 12) u76 76),Z535,Z535⟩,⟨Z1393,(R (R Z5449 u100 100) u115 115),Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6448,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3739,Z7500,Z3739,Z3739⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5042 u114 114) u115 115),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1672 1),(R Z5619 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2764,Z6740,Z2764,Z2764⟩,⟨(R (R Z4020 u12 12) u76 76),Z7649,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4672 u127 127),Z164,Z164⟩,⟨Z1073,Z5200,Z1073,Z1073⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5797 u115 115),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3359,Z6892,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4806 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5363,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,(R Z6152 u104 104),Z2206,Z2206⟩,⟨Z3591,(R Z7163 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z623,(R (R (R Z4894 u12 12) u76 76) u115 115),Z623,Z623⟩,⟨Z1461,(R Z5488 u114 114),Z1461,Z1461⟩,⟨Z2427,Z6524,Z2427,Z2427⟩,⟨Z3801,(R Z7532 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z847 65),(R Z5073 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5646 u115 115) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u120 Z2854 120),Z6770,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨(R Z4121 u84 84),Z7735,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4264,(R Z7771 u104 104),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5107 u84 84),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1829,(R (R Z5687 u100 100) u114 114),Z1829,Z1829⟩,⟨(R u121 Z2963 121),(R Z6822 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R (R (R Z4752 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R Z5849 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3430,Z6961,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4831 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),Z5399,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6260,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3663,(R Z7252 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u80 Z680 80),(R Z4954 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1577,(R Z5537 u115 115),Z1577,Z1577⟩,⟨(R (R Z2501 u104 104) u128 128),Z6628,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3875,Z7588,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4472 u100 100),(R (R Z7824 u99 99) u104 104),(R u1 Z38 1)⟩,⟨Z976,(R Z5138 u84 84),Z976,Z976⟩,⟨Z1899,(R Z5727 u115 115),Z1899,Z1899⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6849 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4771 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5299 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),(R Z6004 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3506,Z7082,Z3506,Z3506⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4851 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,⟨Z3712,(R Z7357 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5013,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1606,(R Z5589 u100 100),Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z6719,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R (R Z3994 u12 12) u76 76),Z7609,(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4568 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R (R Z5172 u84 84) u114 114),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),Z5770,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3320,(R Z6875 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4792 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5347 u115 115),Z1222,Z1222⟩,⟨Z2177,(R Z6084 u104 104),Z2177,Z2177⟩,⟨Z3566,Z7129,Z3566,Z3566⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4872 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1399,Z5457,Z1399,Z1399⟩,⟨(R u126 Z2393 126),Z6464,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3763,Z7512,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5053 u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u65 Z1703 65),(R Z5626 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u118 118),Z6745,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R (R (R Z4030 u12 12) u76 76) u115 115),Z7689,(R (R (R Z4030 u12 12) u76 76) u115 115),(R (R (R Z4030 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4734 u12 12) u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1077,(R Z5207 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R Z5810 u115 115) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3380,(R Z6896 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5372 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,⟨Z3610,Z7202,Z3610,Z3610⟩⟩,⟨⟨Z631,(R Z4905 u84 84),Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5499 u115 115),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2438,(R Z6544 u99 99),Z2438,Z2438⟩,⟨Z3808,(R Z7541 u104 104),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z854 65),(R Z5080 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),(R (R Z5657 u100 100) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6794,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨(R (R Z4142 u84 84) u100 100),(R Z7741 u99 99),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4171 u84 84) u115 115),(R (R Z7749 u99 99) u104 104),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5087 u84 84) u127 127),Z877,Z877⟩,⟨Z1779,(R Z5668 u100 100),Z1779,Z1779⟩,⟨(R u57 Z2947 57),(R Z6801 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5224,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5823 u114 114) u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3388,Z6904,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4818 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z5378,Z1302,Z1302⟩,⟨(R Z2237 u99 99),Z6204,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3633,(R Z7208 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z646,Z4926,Z646,Z646⟩,⟨(R Z1496 u94 94),Z5512,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2451 u127 127),Z6572,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3830,(R Z7548 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4336,(R Z7787 u104 104),(R u65 Z27 65)⟩,⟨Z942,(R Z5120 u84 84),Z942,Z942⟩,⟨(R Z1842 u52 52),(R (R (R Z5697 u100 100) u114 114) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3031 57),(R Z6834 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z289,(R (R (R Z4757 u12 12) u76 76) u84 84),Z289,Z289⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z5956,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3449,(R Z6977 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1347,(R Z5408 u115 115),Z1347,Z1347⟩,⟨(R (R Z2290 u76 76) u100 100),Z6280,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z691 80),Z4980,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1582,(R Z5553 u114 114),Z1582,Z1582⟩,⟨(R u121 Z2550 121),(R Z6652 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3915,Z7593,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4494 u100 100) u115 115),(R Z7834 u104 104),(R u1 Z43 1)⟩,⟨Z987,(R Z5148 u84 84),Z987,Z987⟩,⟨Z1919,Z5734,Z1919,Z1919⟩,⟨(R u64 Z3219 64),Z6857,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5315 u100 100),Z1182,Z1182⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨Z3521,(R Z7088 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z493,(R (R Z4859 u12 12) u76 76),Z493,Z493⟩,⟨Z1385,(R Z5438 u115 115),Z1385,Z1385⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3719,Z7490,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z746 71),(R Z5030 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1638 80),Z5608,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6725,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7623 u104 104),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4631 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R Z5189 u84 84) u127 127),Z1053,Z1053⟩,⟨Z1959,(R Z5779 u115 115),Z1959,Z1959⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4799 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5354 u100 100),Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z6108,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3574,(R Z7147 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z606,(R (R (R Z4882 u12 12) u76 76) u127 127),Z606,Z606⟩,⟨Z1421,Z5469,Z1421,Z1421⟩,⟨Z2404,Z6484,Z2404,Z2404⟩,⟨Z3782,Z7523,Z3782,Z3782⟩⟩,⟨⟨Z811,(R (R Z5061 u84 84) u100 100),Z811,Z811⟩,⟨Z1724,(R Z5633 u115 115),Z1724,Z1724⟩,⟨Z2838,Z6755,Z2838,Z2838⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7707 u104 104),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4208 u100 100),(R Z7754 u104 104),(R u1 Z15 1)⟩,⟨Z895,(R Z5091 u84 84),Z895,Z895⟩,⟨Z1791,(R (R Z5674 u100 100) u114 114),Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z6808,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4743 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z5831 u115 115) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,Z6914,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4822 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5389 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2241 u99 99),Z6224,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩,⟨⟨Z651,(R Z4936 u127 127),Z651,Z651⟩,⟨Z1553,(R Z5520 u127 127),Z1553,Z1553⟩,⟨Z2459,Z6588,Z2459,Z2459⟩,⟨Z3839,Z7561,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4368 u127 127),(R Z7799 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5129 u84 84) u100 100),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1885,Z5710,Z1885,Z1885⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z6841 u99 99),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z295,(R (R (R Z4761 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5976,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3458,(R Z6996 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z473,(R (R (R Z4842 u12 12) u76 76) u100 100),Z473,Z473⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6356,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3690,(R Z7274 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z716 7),(R Z4990 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5562,Z1591,Z1591⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6676 u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),Z7599,(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5156 u84 84) u127 127),Z1023,Z1023⟩,⟨Z1923,(R (R Z5746 u115 115) u127 127),Z1923,Z1923⟩,⟨(R Z3237 u61 61),(R Z6863 u99 99),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4785 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R Z5321 u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6048,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3531,Z7096,Z3531,Z3531⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4863 u12 12) u76 76) u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1390,(R Z5446 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R Z6432 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3733,(R Z7494 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u80 Z787 80),(R Z5037 u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1659,Z5613,Z1659,Z1659⟩,⟨Z2757,Z6737,Z2757,Z2757⟩,⟨(R (R Z4012 u12 12) u76 76),Z7639,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4650 u114 114),Z141,Z141⟩,⟨Z1067,(R Z5196 u100 100),Z1067,Z1067⟩,⟨(R (R Z1973 u104 104) u118 118),Z5792,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4803 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R (R Z5358 u100 100) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6136,Z2196,Z2196⟩,⟨Z3581,(R Z7154 u99 99),Z3581,Z3581⟩⟩,⟨⟨Z618,(R (R (R Z4888 u12 12) u76 76) u127 127),Z618,Z618⟩,⟨(R (R Z1441 u76 76) u84 84),Z5481,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2417,(R Z6508 u99 99),Z2417,Z2417⟩,⟨Z3787,Z7528,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5068 u84 84) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5639 u114 114),Z1735,Z1735⟩,⟨(R Z2849 u56 56),Z6760,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4084,(R Z7723 u104 104),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R Z7762 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5102 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1823,(R Z5680 u100 100),Z1823,Z1823⟩,⟨(R u121 Z2960 121),Z6814,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z263,(R (R Z4747 u12 12) u76 76),Z263,Z263⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5254 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2052,(R (R Z5842 u114 114) u127 127),Z2052,Z2052⟩,⟨Z3425,Z6929,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4828 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5396 u127 127),Z1328,Z1328⟩,⟨Z2247,Z6248,Z2247,Z2247⟩,⟨Z3656,Z7249,Z3656,Z3656⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4948,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1563,(R Z5528 u100 100),Z1563,Z1563⟩,⟨(R u80 Z2484 80),(R Z6612 u104 104),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3861,Z7578,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,Z4408,(R (R Z7818 u99 99) u104 104),Z35⟩,⟨Z972,(R (R (R Z5133 u84 84) u100 100) u115 115),Z972,Z972⟩,⟨Z1895,Z5717,Z1895,Z1895⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6845,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5292 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5992,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3501,(R Z7018 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z485,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z485,Z485⟩,⟨Z1370,(R Z5426 u115 115),Z1370,Z1370⟩,⟨Z2325,(R Z6376 u99 99),Z2325,Z2325⟩,⟨Z3707,Z7328,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z723 7),Z5008,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u127 127),(R (R Z5580 u115 115) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,Z6708,Z2632,Z2632⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7605 u99 99),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4554,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5167 u84 84) u115 115),Z1030,Z1030⟩,⟨Z1931,(R Z5767 u127 127),Z1931,Z1931⟩,⟨Z3317,(R Z6868 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4789 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z5341,Z1210,Z1210⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨Z3547,Z7107,Z3547,Z3547⟩⟩,⟨⟨Z538,(R (R Z4869 u12 12) u76 76),Z538,Z538⟩,⟨Z1394,(R Z5450 u100 100),Z1394,Z1394⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3754,Z7504,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z800 80),(R Z5043 u114 114),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),Z5621,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2766 u118 118),(R Z6741 u99 99),(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R (R Z4022 u12 12) u76 76),Z7656,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4707 u115 115) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1074,Z5201,Z1074,Z1074⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5366,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6168,Z2207,Z2207⟩,⟨Z3593,Z7167,Z3593,Z3593⟩⟩,⟨⟨Z624,(R (R (R (R Z4897 u12 12) u76 76) u115 115) u127 127),Z624,Z624⟩,⟨Z1464,Z5490,Z1464,Z1464⟩,⟨Z2428,Z6532,Z2428,Z2428⟩,⟨Z3803,Z7535,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z849 65),(R Z5075 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),(R Z5649 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2855 120),(R Z6772 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4124 u84 84),(R Z7736 u104 104),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4292 u114 114),Z7772,(R u65 Z23 65)⟩,⟨Z917,(R Z5111 u84 84),Z917,Z917⟩,⟨Z1831,(R (R Z5688 u100 100) u115 115),Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u122 122),Z6828,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z269,(R (R (R Z4753 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5267 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u56 56),(R (R Z5853 u114 114) u115 115),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3441,Z6963,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5402 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2269,Z6264,Z2269,Z2269⟩,⟨Z3665,Z7253,Z3665,Z3665⟩⟩,⟨⟨(R u80 Z682 80),Z4957,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1578,Z5538,Z1578,Z1578⟩,⟨Z2507,(R Z6632 u99 99),Z2507,Z2507⟩,⟨Z3881,Z7589,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u100 100),(R (R Z7826 u99 99) u104 104),(R u1 Z39 1)⟩,⟨Z978,(R Z5139 u84 84),Z978,Z978⟩,⟨Z1900,Z5728,Z1900,Z1900⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6851 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R Z5302 u114 114) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6008,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3509,Z7083,Z3509,Z3509⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4852 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1376,Z5434,Z1376,Z1376⟩,⟨Z2334,Z6400,Z2334,Z2334⟩,⟨Z3713,Z7359,Z3713,Z3713⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5014,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1611,(R (R Z5593 u100 100) u115 115),Z1611,Z1611⟩,⟨Z2719,Z6720,Z2719,Z2719⟩,⟨(R (R Z3996 u12 12) u76 76),(R (R Z7613 u99 99) u104 104),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4594,Z88,Z88⟩,⟨Z1046,(R (R Z5173 u84 84) u115 115),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5773 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3321,(R Z6877 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),Z5348,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨Z3568,(R Z7130 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4875 u12 12) u76 76) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1405,(R Z5459 u115 115),Z1405,Z1405⟩,⟨(R u126 Z2394 126),(R Z6468 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3775,Z7514,Z3775,Z3775⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5057 u84 84),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5627 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2771,Z6750,Z2771,Z2771⟩,⟨(R (R (R Z4032 u12 12) u76 76) u115 115),(R Z7692 u104 104),(R (R (R Z4032 u12 12) u76 76) u115 115),(R (R (R Z4032 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4735 u12 12) u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z5210 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5817 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3382,Z6897,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4813 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6188,Z2221,Z2221⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩,⟨⟨Z632,(R Z4906 u84 84),Z632,Z632⟩,⟨Z1484,(R (R Z5502 u115 115) u127 127),Z1484,Z1484⟩,⟨Z2440,Z6548,Z2440,Z2440⟩,⟨Z3809,Z7542,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z856 65),(R Z5081 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5658 u100 100) u115 115),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2940 57),Z6795,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4144 u84 84) u100 100),(R Z7743 u104 104),(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35251 ok35251)
