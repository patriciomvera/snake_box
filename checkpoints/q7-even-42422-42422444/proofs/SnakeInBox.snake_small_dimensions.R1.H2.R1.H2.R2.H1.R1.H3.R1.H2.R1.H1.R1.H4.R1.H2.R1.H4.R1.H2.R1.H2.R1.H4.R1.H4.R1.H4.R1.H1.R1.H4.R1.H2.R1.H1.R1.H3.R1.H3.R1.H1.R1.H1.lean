import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 8486529193584326639668) (lf 123705863938201) (lf 123705863938201)) (node (lf 112713432342723) (lf 134702925807678) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 8781442895090918227990) (lf 7181492323) (lf 7181492323))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351817) (lf 1053965465221333056) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 7453178234893030866952) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 891800694129475616) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 29139004465171) (lf 136347495825415) (lf 29139004465171) (lf 29139004465171)) (node (lf 167133284139057) (lf 1026938370301657174) (lf 167133284139057) (lf 167133284139057)) (node (lf 14027448523) (lf 666609717644263436) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 891817185730150462) (lf 2040053) (lf 2040053))) (node (node (lf 85232590957988797898440714) (lf 1116978477548437532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911276715) (lf 1103472078725873686) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761367) (lf 6493947549655459119124) (lf 1761367) (lf 1761367)) (lf 3211535))) (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9150539923744552026166) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1103512764146368586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 6493992588950267789338) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167022243) (lf 954873079682203720) (lf 129205167022243) (lf 129205167022243)) (node (lf 50032947060803) (lf 7305658325498614562824) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726061) (lf 7674755351953225105444) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670533) (lf 963870386016665654) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 1117021358502314090) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 8781343810401557757964) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 1071964470836396100) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635340) (lf 9150620974244193681436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 134700509888538) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526963769429) (lf 7674638249566820237332) (lf 66526963769429) (lf 66526963769429)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 1116994970222854202) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 630578721601978376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 7674611231267590848538) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 116558434197588) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 9150639012831959007304) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 7453340364479616499720) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994799) (lf 909818391173873702) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256777044239291965446) (lf 963886878691082324) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65425170161703) (lf 134699302060040) (lf 65425170161703) (lf 65425170161703)) (node (lf 941365585509941392) (lf 8781415867995595816972) (lf 941365585509941392) (lf 941365585509941392)) (lf 1958079)) (node (node (lf 8117414157133615939732) (lf 9150548925446248644652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362477601) (lf 1103492970386636836) (lf 4362477601) (lf 4362477601)) (node (lf 990912328639266970) (lf 6125012669280108625942) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260711))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 963886874261880896) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964805) (lf 6272568599774962565128) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 909811793030365210) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7674638256168252833928) (lf 136347495432199) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1008922872280514644) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 936823496263729160) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 936842186887659562) (lf 974899) (lf 974899))) (node (node (lf 10268893321) (lf 1035953268822163556) (lf 10268893321) (lf 10268893321)) (node (lf 1499289) (lf 1103512759985618956) (lf 1499289) (lf 1499289)) (node (lf 8043744303020015894674) (lf 909804097522712588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3449251)) (node (node (lf 12819095707) (lf 98963563216948) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1103486373719425066) (lf 15235375299) (lf 15235375299)) (node (lf 1843407) (lf 7231871356900223533078) (lf 1843407) (lf 1843407)) (lf 3326257)))) (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 8264866511433774596240) (lf 9150620987438333214772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377182403) (lf 1103496271069052996) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 882787996242837526) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3162479) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 125351842578496) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455614661) (lf 8781343808202534502408) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245291) (lf 8781559994178788212768) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10182836931262867980292) (lf 1116978479696379932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 1008926170815397978) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 6493929530858903093260) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 909831585313407038) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 9150485866255372320796) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 1103486372377247766) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14430134471) (lf 7674539170375017906196) (lf 14430134471) (lf 14430134471)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 981884781841825846) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 16442523736) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 6272640667264605274138) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064422562) (lf 963880278936961096) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291233317385855918090) (lf 7453250292487068925960) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1067481769849749676) (lf 90166933520420) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822122132367603810436) (lf 116558433779776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 169328347856932) (lf 1103466580228128776) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396716465226540220488) (lf 7453223273088327909388) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121032793) (lf 936857580050448454) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914654638235) (lf 9150404810258172526636) (lf 103914654638235) (lf 103914654638235)) (node (lf 11732417495893935570974) (lf 1103478676466827296) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12691900407449987498056) (lf 7305793440084505690132) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 9150611983537613340730) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520195) (lf 6493920521460625080328) (lf 127007083520195) (lf 127007083520195)) (node (lf 127008828350631) (lf 7453277323980437848090) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695919) (lf 10201653360) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 9150548943038434689100) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104460) (lf 7674728314962298044424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040911023) (lf 792726998811541546) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 116558434009172) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512780695877238806) (lf 1103469879031496716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167571) (lf 792710506137124876) (lf 5839167571) (lf 5839167571)) (lf 991297)) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1103512761596231716) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 7305604289999667413014) (lf 15101305045) (lf 15101305045)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 1053958868151468096) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 7453160220494521352200) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 936833391868379162) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 1117002667811340360) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 9150611997831264501844) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 5682263784414951669772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 882802289893998640) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805780617) (lf 126454038659174) (lf 10805780617) (lf 10805780617)) (node (lf 2039961) (lf 1103473178103300116) (lf 2039961) (lf 2039961)) (node (lf 48933972254741) (lf 6124994653782087483412) (lf 48933972254741) (lf 48933972254741)) (lf 3178761)) (node (node (lf 1564831) (lf 8265042163909842763828) (lf 1564831) (lf 1564831)) (node (lf 46734412128323) (lf 134701583761450) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 8781397859094644441110) (lf 1843297) (lf 1843297)) (lf 3473717)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 1008894837687255184) (lf 9150422830154240180278) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377215173) (lf 1103492972668338246) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 909809594007109654) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797112474035109892) (lf 3309935) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 10994736881380117200906) (lf 128650377510976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114362699792580) (lf 720650713075810312) (lf 114362699792580) (lf 114362699792580)) (node (lf 129207851638955) (lf 765702103586127908) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108257235091) (lf 1053936881006100524) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 1053965465624068192) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 8781325796003048243212) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 891820484265033796) (lf 7986798679) (lf 7986798679))) (node (node (lf 981886983952629915) (lf 9150539909450900865052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 134700241453078) (lf 12685107381) (lf 12685107381)) (node (lf 1108003719927611542) (lf 7453205263087864905748) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 1026920778115612726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 5534653800828964536328) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 7453232287984164061210) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647179) (lf 3219847) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 8486529204579442917448) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 7010555456314998652936) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856897103) (lf 7453367402570055188518) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7822230220957885309060) (lf 10201464896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170917) (lf 1103475376321282056) (lf 12148170917) (lf 12148170917)) (node (lf 114912858317001) (lf 7674593209172499939340) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007261) (lf 1071965570348154950) (lf 2007261) (lf 2007261))) (node (node (lf 88521223348365) (lf 94565516705836) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325111) (lf 134700912541728) (lf 12819325111) (lf 12819325111)) (node (lf 190221619183690) (lf 891794095985967124) (lf 190221619183690) (lf 190221619183690)) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 963880277192015936) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 7674512142180183867400) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 7453340374375221149722) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 11879456909) (lf 11879456909)) (node (lf 103915460010125) (lf 9150639015030982262860) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 7674737322161552801800) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913457) (lf 882798991359115306) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7895918115861830975622) (lf 1035945572240769110) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292311) (lf 1103478675124649996) (lf 12819292311) (lf 12819292311)) (node (lf 5839151171) (lf 7305793435686459179020) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 2080595991) (lf 819754095744565300) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1103489671985922086) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 7010483406417541988374) (lf 14832803997) (lf 14832803997)) (lf 3375405))) (node (node (node (lf 145136138895364) (lf 3424613) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879637157) (lf 1026938369496236096) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 8781325793804024987656) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7453223284083444187168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14161191059) (lf 1117009264881107028) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1053958868554301524) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 909823887658270768) (lf 2007219) (lf 2007219))) (node (node (lf 50029859676187) (lf 9150359765465805717532) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 1103489670777962516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1531272257522401300) (lf 7453160227091591118868) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293449)) (node (node (lf 1297071879269629980) (lf 954862084565925940) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 55530505183301) (lf 1103492971191943216) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101206689) (lf 7674611229068567592982) (lf 15101206689) (lf 15101206689)) (lf 3408183)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 100063074844726) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1103512763877933126) (lf 125907840311429) (lf 125907840311429)) (node (lf 8634112179769926238370) (lf 82470352125974) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 9150503904843137646664) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362699792520) (lf 738665111585325064) (lf 114362699792520) (lf 114362699792520)) (node (lf 1062978719843958954) (lf 7453340379872779288612) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 99516339658901) (lf 963869286505037876) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 1053967664647323748) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 7305604284502109274124) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130775) (lf 909834883848290372) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236557) (lf 1008892085954936860) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 1103478676064174106) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348809) (lf 7453250299084138692628) (lf 53332287348809) (lf 53332287348809)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1053942375879884854) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 7305541231908302716936) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 6494019610548032061466) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 98966248153140) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 8634112164368642523208) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173263995074) (lf 792708307113869320) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1648379043718676558) (lf 891803991590617126) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 47832447049751) (lf 1053952274168889416) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 1103490769484300296) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 7305676342096147333132) (lf 114912724066449) (lf 114912724066449)) (node (lf 1810621) (lf 1071967769371279434) (lf 1810621) (lf 1810621))) (node (node (lf 103914386137229) (lf 9150485875051465343020) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 1103478676735262756) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853195) (lf 8781559987581718446100) (lf 14832853195) (lf 14832853195)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368157466630) (lf 954875276826345536) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8486466157489772093574) (lf 5682272789415183171592) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 8781532969282489057306) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940553) (lf 109960223064128) (lf 14026940553) (lf 14026940553)) (node (lf 8707655931444491223180) (lf 963886876006727764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 909801897425715208) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161841) (lf 7674755355251759988778) (lf 7584161841) (lf 7584161841))) (node (node (lf 84122774184073) (lf 119856968892506) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 1103492968776024076) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 891789697939456012) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 10805829783) (lf 963869282075672628) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 134701315194918) (lf 13624729795) (lf 13624729795)) (node (lf 15101288607) (lf 6493992586751244533782) (lf 15101288607) (lf 15101288607)) (lf 3211569))) (node (node (node (lf 10268778629) (lf 3359079) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 1035947767908483136) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745221) (lf 6272586614173472079880) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 7453340377673756033056) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 123154362925152) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 9150566962934502342742) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 7305577262904345001996) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1071953475720118320) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 9150422815860589019164) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559987) (lf 134700107235348) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098999269653364884) (lf 8781325800401094754324) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244301)) (node (node (lf 1297089473536073756) (lf 981883682330198068) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 97926090784102505085681668) (lf 1103512762401538096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 7453277321781414592534) (lf 6913040483) (lf 6913040483)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 1026919678603984948) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 134702925938750) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024067) (lf 7453340372176197894166) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 123152819290176) (lf 1450121) (lf 1450121)) (node (lf 57729796874249) (lf 7674539163777948139528) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 7674755349754201849888) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801122323) (lf 136348502524016) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 9150611998930776129622) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 8781316788803793485836) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 891817186803892286) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897410068490) (lf 7822320292945868685340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 1103473178237517846) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106587159) (lf 7231817312605183361044) (lf 48934106587159) (lf 48934106587159)) (lf 3244303))) (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8486466144289054965814) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 134704133767248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603338648727339076) (lf 7305649328194964455450) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654370) (lf 9150539933640156676168) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979623499) (lf 7453232278088559411208) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 909817290588504100) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136348821) (lf 1053942378564239414) (lf 117110136348821) (lf 117110136348821)) (node (lf 6863008549520194945170) (lf 1103458883646619656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 7305631306099873546252) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 1071964470836527172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305586188) (lf 1116978477548830748) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244511) (lf 134700510019610) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426865737) (lf 792714904183635988) (lf 66526426865737) (lf 66526426865737)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 918836586081779770) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 8781280757807751200776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 765696604954247194) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 117657945825366) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 1117002666804641864) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 855758701897170952) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 8781559997477323096102) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279781031942) (lf 1008922874964869204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 1103512759717183496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322190992) (lf 7010555458514021908492) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16510730430)) (node (node (lf 8117414157133615939724) (lf 981879284283686956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1441187619047604256) (lf 1103496268921569316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305051) (lf 6272586621870053474326) (lf 15101305051) (lf 15101305051)) (lf 3309863))) (node (node (node (lf 319495) (lf 3473755) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 981901273039798336) (lf 15503515811) (lf 15503515811)) (node (lf 57729259987013) (lf 6493929528659879837704) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 909811794104107034) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 136348502523968) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 9150593983432754987092) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 8781587002582412951560) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 93465468403754) (lf 811091) (lf 811091))) (node (node (lf 88520954912905) (lf 1053967667331678308) (lf 88520954912905) (lf 88520954912905)) (node (lf 2039991) (lf 1103464382010146836) (lf 2039991) (lf 2039991)) (node (lf 1744981) (lf 8781559983183671934988) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 1302683) (lf 1116991671687970868) (lf 1302683) (lf 1302683)) (node (lf 8338874188302428700867) (lf 1103489672254357546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843359) (lf 7453232285785140805654) (lf 1843359) (lf 1843359)) (lf 3375413)))) (node (node (node (node (lf 548871) (lf 3277119) (lf 548871) (lf 548871)) (node (lf 1008894837821505688) (lf 9150639001836842729524) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 117111747322053) (lf 134703328460868) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 891795195497594902) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 10994520700901422022666) (lf 1117018059967332416) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 110514274869385) (lf 6493974564656153624584) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 87967910264864) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182981046450943836164) (lf 900814493675225132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 1026940569324912730) (lf 3691421747) (lf 3691421747)) (node (lf 1695947) (lf 7305586270103599759372) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 104460584681534) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 9150503880653881835548) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844155546) (lf 1103489670912180246) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 118211661586583) (lf 693635712381304852) (lf 118211661586583) (lf 118211661586583)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 9150566945342316298294) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 134706147213400) (lf 43435608825923) (lf 43435608825923)) (node (lf 1099008066820260036) (lf 6494001596149522546714) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918828892453732493) (lf 3506553) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417261) (lf 9150548940839411433544) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 7674611221371986198536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7453250308979743342630) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 117657945423936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 169328347856916) (lf 1103469878763061256) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396716473473078771788) (lf 738667311682322444) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1693419988264484952) (lf 936857581124190278) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 86322065875085) (lf 954857684640202796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1432179870104240158) (lf 1103486373048336416) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 12691900407449987481672) (lf 7453367392674450538516) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3440925))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 1116994970223247418) (lf 15369347237) (lf 15369347237)) (node (lf 118211393167559) (lf 7231790284410349322248) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941383) (lf 7674638252865355120666) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 927837191354318982) (lf 136349643497592) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 9150593979034708475980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 882780299661443080) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1076488969238724782) (lf 792726999885283370) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171548823) (lf 1117009266021957716) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388647) (lf 1103472078054785036) (lf 12282388647) (lf 12282388647)) (node (lf 6107603027) (lf 792710507210866700) (lf 6107603027) (lf 6107603027)) (lf 925793)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 1103475378334548006) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 7453178242589612261398) (lf 15101305037) (lf 15101305037)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 116555749425216) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 8781587012478017601562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 8634112170965712289876) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132620) (lf 5903624713299868942348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 7453376415266868084784) (lf 2023669) (lf 2023669))) (node (node (lf 720660063086346376) (lf 1117019161626607718) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136351657132184) (lf 1103475377126588436) (lf 136351657132184) (lf 136351657132184)) (node (lf 1531272257522516036) (lf 6272568606372032331796) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211529)) (node (node (lf 1318945) (lf 9150485879449511854132) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 1103486374122078256) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332287299617) (lf 6494019608349008805910) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 963870381587300406) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1103496271203270726) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 909809595080851478) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887797121270128132100) (lf 3342703) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816082665643) (lf 1117021358502264896) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 720650714149552136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690250) (lf 7010555471708161441828) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 117108525670547) (lf 94568201453612) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 1117015860944175200) (lf 12550840499) (lf 12550840499)) (node (lf 1958095) (lf 6125012663782550487052) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 891820485338775620) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983952621714) (lf 8265105201110486532124) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 134700241584150) (lf 12685107373) (lf 12685107373)) (node (lf 53332287348821) (lf 7453223277486374420500) (lf 53332287348821) (lf 53332287348821)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 5682227753418909384712) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 7674593216869081333786) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 8634103157169387765832) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982156300482) (lf 7305703361494888349704) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1648379043718709350) (lf 882796792335859750) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1237015) (lf 136349643374656) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 1103478674856214536) (lf 12685058197) (lf 12685058197)) (node (lf 123709085573325) (lf 747674509863337996) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 936859779073704010) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638229) (lf 1116987273641459756) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325103) (lf 134700912672800) (lf 12819325103) (lf 12819325103)) (node (lf 190221619183642) (lf 7674755343157132083220) (lf 190221619183642) (lf 190221619183642)) (lf 3244321))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1026930672914726976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 666607517547266056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 7305793443383040573466) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14026940557) (lf 1035927978913873974) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 1117004865827897420) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 891787498916200456) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210993) (lf 7453376411968333201450) (lf 7584210993) (lf 7584210993))) (node (node (lf 7896026205551489900678) (lf 1053959970750283862) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282290327) (lf 1103486371706159116) (lf 12282290327) (lf 12282290327)) (node (lf 6107586627) (lf 7453367388276404027404) (lf 6107586627) (lf 6107586627)) (lf 3187075)) (node (node (lf 4228112411) (lf 9150404814656219037748) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1103490771497566246) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 7453205264187376533526) (lf 14832738461) (lf 14832738461)) (lf 3440941))) (node (node (node (lf 1188989884648439812) (lf 3457381) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1368229) (lf 117655261069376) (lf 1368229) (lf 1368229)) (node (lf 48933703852101) (lf 5903651732698609958920) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960349040712) (lf 7453232291282698944544) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 9150639019429028773972) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 6493920523659648335884) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 909823888732012592) (lf 2023651) (lf 2023651))) (node (node (lf 50029725442067) (lf 9150395794262824747036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814629418) (lf 1103490770289606676) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 117112149942421) (lf 7674521155976508391444) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 1297089471455674396) (lf 9150539922645040398388) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 55531042054213) (lf 1103496269726875696) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 765694405930991638) (lf 123709890896033) (lf 123709890896033)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 1116992771199598646) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 1103496271471706186) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 7010483408616565243930) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 7896161336625625464904) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362699776136) (lf 738665112659066888) (lf 114362699776136) (lf 114362699776136)) (node (lf 1071985919098699946) (lf 7453367401470543560740) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525703317) (lf 98966247964724) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 9150639028225121796196) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412361) (lf 7453178237092054122508) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 936856480538820676) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 1103486372645683226) (lf 12684992669) (lf 12684992669)) (node (lf 66526963769431) (lf 7674611227969055965204) (lf 66526963769431) (lf 66526963769431)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 9150639002936354357302) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 7453115184498247565320) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 7231889373497756303386) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 100065759780918) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 1035937872975020104) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173398212802) (lf 792708308187611144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1648378493627318350) (lf 891803992664358950) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10256632915856606773254) (lf 109961364242504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 1103492968507588616) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 7453250294686092181516) (lf 123709085556881) (lf 123709085556881)) (node (lf 134156258083004) (lf 114356189331536) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 121506572181645) (lf 9150503889449974857772) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 1103486373316771876) (lf 35738356162593) (lf 35738356162593)) (node (lf 14698569931) (lf 8781587009179482718228) (lf 14698569931) (lf 14698569931)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114369164140550) (lf 1026932871938015296) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8486466157489704943750) (lf 5903633718300100444168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 7453376403172240179226) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879587985) (lf 126450682822667) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 9150548947436481200212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 909801898499457032) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 909820589123387434) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 1117012564556841050) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 1103496267310956556) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 891789699013197836) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 12819112095) (lf 981883680853590068) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 134701315325990) (lf 14161600707) (lf 14161600707)) (node (lf 15101255887) (lf 7453223278585886048278) (lf 15101255887) (lf 15101255887)) (lf 3244337))) (node (node (node (lf 10268844169) (lf 3408231) (lf 10268844169) (lf 10268844169)) (node (lf 1368201) (lf 1053962166686400576) (lf 1368201) (lf 1368201)) (node (lf 48933166948361) (lf 6493947543058389352456) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801067) (lf 882793493800976416) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 167130062790700) (lf 8412724221582542372950) (lf 167130062790700) (lf 167130062790700)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7453367415764194721854) (lf 1859763) (lf 1859763))) (node (node (lf 85231410240267290920763402) (lf 963856087936139292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 134700107366420) (lf 105016045559979) (lf 105016045559979)) (node (lf 1098995421161226388) (lf 6051225691885624573972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293453)) (node (node (lf 88521357631641) (lf 9150566944242804670516) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926681079912863791333380) (lf 1103489673596534846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 7674638250666331865110) (lf 7181475939) (lf 7181475939)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 9150611980239078457396) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 1103490773510832196) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459523) (lf 7453367393773962166294) (lf 7181459523) (lf 7181459523))) (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 1117015860944044096) (lf 96768164659336) (lf 96768164659336)) (node (lf 57730333745161) (lf 693629115311538184) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 909815091565248544) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29139004465157) (lf 136347495825419) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 9150621006130030886998) (lf 11879686289) (lf 11879686289)) (node (lf 1712335) (lf 6124994649384040972300) (lf 1712335) (lf 1712335)) (node (lf 2007253) (lf 7674755366246876266558) (lf 2007253) (lf 2007253))) (node (node (lf 102815008792731) (lf 7896107269240841109532) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1103475377260806166) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 7305604288900155785236) (lf 48934106488855) (lf 48934106488855)) (lf 3260687))) (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 963870383332311094) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 134704133898320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 7453223280784909303834) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1053937981860438178) (lf 8265105225299742343240) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 58829979639883) (lf 747672310840082440) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 909817291662245924) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283269) (lf 1116992773347541046) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 1103463281693196296) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487368) (lf 7453205258689818394636) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577650871) (lf 7674755370644922777670) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397525) (lf 9150395803058917769260) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 1103472079396962336) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769417) (lf 8781442893991406600212) (lf 66526963769417) (lf 66526963769417)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 9150539925943575281722) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 5534689829625983565832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 8781415875692177211418) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 123155503964256) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 954875278705459276) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7305793433487435923464) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 91266445148198) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 1026937273474383956) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 1103463281961631756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322158224) (lf 7453277316283856453644) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 991345)) (node (node (lf 8117414155484147122316) (lf 9150566939844758159404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 134701180977188) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 6493947550754970746902) (lf 14832853205) (lf 14832853205)) (lf 3326247))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 1008922871206674496) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 8781559990880253329434) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 136347495432203) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8486529211176512684116) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132676) (lf 74773770731528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 7453340386469849055280) (lf 811059) (lf 811059))) (node (node (lf 10805780629) (lf 125354527031396) (lf 10805780629) (lf 10805780629)) (node (lf 1482905) (lf 1103469879568367636) (lf 1482905) (lf 1482905)) (node (lf 48933972369477) (lf 76972793987084) (lf 48933972369477) (lf 48933972369477)) (lf 3547567)) (node (node (lf 12819095703) (lf 7822320306140008218676) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1103492970789290026) (lf 1613893) (lf 1613893)) (node (lf 1794263) (lf 7674593214670058078230) (lf 1794263) (lf 1794263)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3309887) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 1116991671688364084) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 134703328591940) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 891795196571336726) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3244399) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 126451354222656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614601) (lf 7305631303900850290696) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 7453232293481722200100) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10182981059645083369476) (lf 954857689203769388) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 1117012562409291866) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 7453160222693544607756) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7453376426261984362564) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759250) (lf 7896161312436369653788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846779546229620890) (lf 1103490770423824406) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577650887) (lf 8781343814799604269076) (lf 16577650887) (lf 16577650887)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1008906379606097974) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 134706147213416) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099008066820260004) (lf 7231871359099246788634) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 918828892453707908) (lf 3539321) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941055131685) (lf 9150566955237920948296) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 765686709349597192) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929895) (lf 7453277330577507614758) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230218758660702340) (lf 123155503644736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 1103472077786349576) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716473473078771784) (lf 7305658327697637818380) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712122612) (lf 108858631192646) (lf 16712122612) (lf 16712122612))) (node (node (lf 103914386186389) (lf 963864884029161516) (lf 103914386186389) (lf 103914386186389)) (node (lf 1432179870104207390) (lf 1103490771094913056) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1794139) (lf 7453376399873705295892) (lf 1794139) (lf 1794139)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 918844280247222336) (lf 12148056197) (lf 12148056197)) (node (lf 127007486189767) (lf 7305577260705321746440) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941351) (lf 792718202718519322) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 954848891969896476) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 1026932872743518284) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920055308) (lf 882780300735184904) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584211049) (lf 7453340383171314171946) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782161559) (lf 1008923974476496982) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388631) (lf 1103473177566429196) (lf 12282388631) (lf 12282388631)) (node (lf 5704933443) (lf 7305766414088694906892) (lf 5704933443) (lf 5704933443)) (lf 925761)) (node (node (lf 2214846487) (lf 9150638997438796218412) (lf 2214846487) (lf 2214846487)) (node (lf 5570650179) (lf 1103478676869480486) (lf 5570650179) (lf 5570650179)) (node (lf 15101304989) (lf 7674539171474529533974) (lf 15101304989) (lf 15101304989)) (lf 3260715))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1117009263874179136) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 675614716802023432) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454227529) (lf 84669375381530) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 981901276059746388) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 1035944470044786772) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 6051198665889813790732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 891809489148756016) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 128653061914730) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1103478675661520916) (lf 1531963) (lf 1531963)) (node (lf 1531272257522515988) (lf 6493929535256949604372) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227913)) (node (node (lf 53330676293663) (lf 9150503893848021368884) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 1103489672657010736) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 7231889371298733047830) (lf 15101305041) (lf 15101305041)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3424579) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1026920777310011446) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 134703462678598) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 8781559988681230073878) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136196747268) (lf 3482023) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204361732267) (lf 136347495825472) (lf 129204361732267) (lf 129204361732267)) (node (lf 936859236700815496) (lf 7305649318299359805448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690218) (lf 7453277329477995986980) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 117110136283283) (lf 1116987275789402156) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1035953266137808996) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7674755369545411149892) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 963856089681149980) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 1103512760656707606) (lf 12685107357) (lf 12685107357)) (node (lf 48934106603593) (lf 8781388850795878055956) (lf 48934106603593) (lf 48934106603593)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338083) (lf 1035927977370370102) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834057990211) (lf 5903588682303826657288) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892455) (lf 747682206444732442) (lf 1892455) (lf 1892455))) (node (node (lf 1216014782356865030) (lf 3383707) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 1351106279510458404) (lf 1026930673720262728) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053955576194228418) (lf 7453277314084833198088) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13503521126143666995278) (lf 882796793409601574) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 30238650327059) (lf 1026930676404617288) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148056213) (lf 1103486371437723656) (lf 12148056213) (lf 12148056213)) (node (lf 123709085573321) (lf 6494019602851450667020) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 936859780147445834) (lf 1941725) (lf 1941725))) (node (node (lf 103914654638221) (lf 8486403088396713525292) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325087) (lf 1103512761327796256) (lf 12819325087) (lf 12819325087)) (node (lf 190221619118106) (lf 909808494495481876) (lf 190221619118106) (lf 190221619118106)) (lf 3277089))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 109958679560256) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 666607518621007880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 7453367395972985421850) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715081) (lf 954865384644313146) (lf 10805715081) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 8265105231896812109908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 891787499989942280) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 891806190613872682) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 117657945636950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16577388711) (lf 1103489670241091596) (lf 16577388711) (lf 16577388711)) (node (lf 14430150867) (lf 882782498684698636) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 4228112407) (lf 837768491032854580) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 1103492970520854566) (lf 14161584323) (lf 14161584323)) (node (lf 15101288663) (lf 6125057705276382412822) (lf 15101288663) (lf 15101288663)) (lf 3457325))) (node (node (node (lf 1188989884648439812) (lf 3506533) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11208532105) (lf 1117010363385823296) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 6051225685288554807304) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 7453250305681208459296) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1117009263874408532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8781560002974881234992) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 819740901605031964) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 1103492969312894996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510330671253) (lf 675621313871790100) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 10625756967207516225564) (lf 963869283820683316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042086981) (lf 134701986283568) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709823778976) (lf 8781415873493153955862) (lf 123709823778976) (lf 123709823778976)) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 918834387058524214) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167502018) (lf 134703731114058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139264581) (lf 7305631313796454940698) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 8265096218100487585864) (lf 129204361715875) (lf 129204361715875)) (node (lf 1663051) (lf 8781388844198808289288) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 7453376408669798318116) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108257235077) (lf 1116991673835913268) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 1117018059967430756) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 7674539165976971395084) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023639) (lf 936856481612562500) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 1026906484464451612) (lf 18143888187405) (lf 18143888187405)) (node (lf 851282596235411612) (lf 1103489671180615706) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 66526426882121) (lf 8781415872393642328084) (lf 66526426882121) (lf 66526426882121)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1116992771199991862) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 7674476113383164837896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 7305676349792728727578) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 102264783036474) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 9150620998433449492552) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8781442887394336833544) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 7674755353052736733222) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256777031044682629126) (lf 1117002668952191048) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 1103496267042521096) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085524113) (lf 7674611223571009454092) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023663) (lf 130849266532440) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 954857686519414828) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362592305) (lf 1103489671851704356) (lf 4362592305) (lf 4362592305)) (node (lf 14698569883) (lf 81370840498196) (lf 14698569883) (lf 14698569883)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 112157702848576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 6051207670890045292552) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 891797395594592282) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 9060614208) (lf 14027071633) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 9150566961834990714964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 8781559980984648679432) (lf 121510062301325) (lf 121510062301325)) (node (lf 7583965233) (lf 909820590197129258) (lf 7583965233) (lf 7583965233))) (node (node (lf 88520954929289) (lf 123155503775840) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 134699570364428) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602707) (lf 7674755338759085572108) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 1319071) (lf 1026919677798383668) (lf 1319071) (lf 1319071)) (node (lf 15235342531) (lf 1103512761730449446) (lf 15235342531) (lf 15235342531)) (node (lf 1843415) (lf 7674584207470803320854) (lf 1843415) (lf 1843415)) (lf 3260721))) (node (node (node (lf 13490069641) (lf 3228009) (lf 13490069641) (lf 13490069641)) (node (lf 1450149) (lf 119854284357696) (lf 1450149) (lf 1450149)) (node (lf 57729259970569) (lf 7231817306008113594376) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 7453376406470775062560) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7748434236364146507923) (lf 126452897808486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167133284016172) (lf 1008923971792142422) (lf 167133284016172) (lf 167133284016172)) (node (lf 7449731143) (lf 7674512144379207122956) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 882809986475393086) (lf 1728691) (lf 1728691))) (node (node (lf 85232590831888008332066826) (lf 1026906483658850332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 1103512760522489876) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002017000365523092) (lf 6125012668180596998164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 123705863954589) (lf 1008905280094470196) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115941660810297348) (lf 1103490773108179006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778806339) (lf 792716003695263766) (lf 6778806339) (lf 6778806339)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 1035926877858742324) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311491) (lf 1103492972534120516) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 7674728322658879438870) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1035953265466703936) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 693629116385280008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407546245323) (lf 909815092638990368) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 46732801187861) (lf 85772108431388) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 1117010363386036310) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730831) (lf 6272568601973985820684) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 909831584239665214) (lf 2007221) (lf 2007221))) (node (node (lf 102814874558611) (lf 8265042150715703230492) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 1103478675795738646) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12618104419557713788998) (lf 7453178241490100633620) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3293455))) (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 9150548930943806783542) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1103512764549021776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603336999258325028) (lf 8781388854094412939290) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1053944579064430763) (lf 8412679177889687191624) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99740291179273090748661770) (lf 7305676339897124077576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906480301) (lf 8781559996377811468324) (lf 15906480301) (lf 15906480301))) (node (node (lf 6641530511650192507012) (lf 102264782848058) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 1103464381204840456) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502292552) (lf 7010501415318493364236) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2039929) (lf 909835983359918150) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 819749697698054188) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148511) (lf 1103473178908606496) (lf 34638576148511) (lf 34638576148511)) (node (lf 12691900403601495457864) (lf 7453340371076686266388) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 9150548933142830039098) (lf 125905692565667) (lf 125905692565667)) (node (lf 118210990497987) (lf 5682263782215928414216) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526567) (lf 7231916395095520575514) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695903) (lf 126454038847590) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 9150539935839179931724) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495239061920104516) (lf 7453367386077380771848) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 7453277332776530870314) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 1035944472729141332) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 1103466580496564236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 7674638245168773726220) (lf 1728595) (lf 1728595)) (lf 991329)) (node (node (lf 8117414157133615890572) (lf 9150593961442522431532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294659) (lf 134701181108260) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 7010456384819777716246) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 1122439) (lf 3539291) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 1026937269984591936) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 7305586267904576503816) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 936833390794637338) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 963880280480464968) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 1026937270790029396) (lf 16040468655) (lf 16040468655)) (node (lf 8117504253868195217548) (lf 5534689831825006821388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 7453367408067613327408) (lf 679987) (lf 679987))) (node (node (lf 10268876937) (lf 1117018062114979940) (lf 10268876937) (lf 10268876937)) (node (lf 2039989) (lf 1103472078591655956) (lf 2039989) (lf 2039989)) (node (lf 48933972369429) (lf 6051207677487115059220) (lf 48933972369429) (lf 48933972369429)) (lf 3383707)) (node (node (lf 1302679) (lf 7896107282434980642868) (lf 1302679) (lf 1302679)) (node (lf 42336097181763) (lf 134701583630378) (lf 42336097181763) (lf 42336097181763)) (node (lf 1008926177661403294) (lf 747680007421476886) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 837769593765707830) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 1103512763743715396) (lf 112713432342661) (lf 112713432342661)) (node (lf 15772475619) (lf 7674755344256643710998) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887652997285959254020) (lf 3285391) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10994736881380184383498) (lf 1117019159478976576) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912455598217) (lf 7453205256490795139080) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 7453250307880231714852) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 86321931657363) (lf 963864888458526764) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 9150612004428334268512) (lf 3557187619) (lf 3557187619)) (node (lf 1695943) (lf 7674521151578461880332) (lf 1695943) (lf 1695943)) (node (lf 8121147447) (lf 7674737355146901635140) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590655615122) (lf 8265096193911231774748) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855786745484361882) (lf 1103492969447112726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14430036119) (lf 7305631310497920057364) (lf 14430036119) (lf 14430036119)) (lf 3277077))) (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 8486529194683838267446) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 5460866824533992112136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099004218327990436) (lf 7305658335394219212826) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 9150593976835685220424) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 8781415865796572561416) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929871) (lf 7453340380972290916390) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957683957892) (lf 128653061865536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347742228) (lf 1103473177297993736) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396716473473078755400) (lf 7453232280287582666764) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2007277) (lf 1071965570348023878) (lf 2007277) (lf 2007277))) (node (node (lf 121506572230797) (lf 1053936877918748716) (lf 121506572230797) (lf 121506572230797)) (node (lf 1432179320012849182) (lf 1103492970118201376) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 50033349713947) (lf 7674737328758622568468) (lf 50033349713947) (lf 50033349713947)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 954873077803057216) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 7453151213295266594824) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 8781442897289941483546) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 963856091224653852) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 9150611993433217990732) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 7453376393276635529224) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913489) (lf 7453367404769078444074) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 1026938372986011734) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292327) (lf 1103475376589717516) (lf 12819292327) (lf 12819292327)) (node (lf 6107619411) (lf 7453340366678639755276) (lf 6107619411) (lf 6107619411)) (lf 794689)) (node (node (lf 4228128799) (lf 1116987273641852972) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 1103486373450989606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832804045) (lf 8781343815899115896854) (lf 14832804045) (lf 14832804045)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 981902372551442496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 675614717875765256) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738633) (lf 1071941381092212762) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 9150621005030519259220) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 6124985642184786214924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 7674755358550294872112) (lf 2007251) (lf 2007251))) (node (node (lf 32437673631771) (lf 136349643374704) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 1103486372243030036) (lf 34638576050203) (lf 34638576050203)) (node (lf 1531270608053633044) (lf 7231799298206673846292) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 53330676293661) (lf 8265096207105371308084) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 1103490772168654896) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 7453250300183650320406) (lf 15101304993) (lf 15101304993)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3457347) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1053942375476887606) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 134703462809670) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442787) (lf 936831191771381782) (lf 15772442787) (lf 15772442787))) (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204227498147) (lf 918844282663174216) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514207752328) (lf 7453223270889304653832) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458493610) (lf 792723701350400036) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321931657349) (lf 900818891721736244) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 9150621013826612281444) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 6493947545257412608012) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 909834882774548548) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 9150548916650155622428) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 1103469879971020826) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882133) (lf 7453232284685629177876) (lf 66526426882133) (lf 66526426882133)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 9150620988537844842550) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630151012419) (lf 6493884492663606050824) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273482279) (lf 8781397861293667696666) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1187975) (lf 85772108619804) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 9150611991234194735176) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173398221003) (lf 7674638242969750470664) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1648379043718709326) (lf 7453376409769309945894) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 47832446984211) (lf 1035937875659374664) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857884217955877012) (lf 1103489669972656136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556937) (lf 7010528436916257636364) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 111057654448202) (lf 1941693) (lf 1941693))) (node (node (lf 121506840682637) (lf 900814490990870572) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292335) (lf 1103475378200330276) (lf 12819292335) (lf 12819292335)) (node (lf 1558295504352788506) (lf 909808495569223700) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 1324087979878400006) (lf 1117002666804314176) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8486466154191170060422) (lf 8781316786604770230280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 882790195266093082) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456905) (lf 963872583899070522) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 8412679184486756958292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 7674755336560062316552) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161873) (lf 891806191687614506) (lf 7584161873) (lf 7584161873))) (node (node (lf 88520954929301) (lf 1117010365533585494) (lf 88520954929301) (lf 88520954929301)) (node (lf 16577388695) (lf 1103490769752735756) (lf 16577388695) (lf 16577388695)) (node (lf 14698586323) (lf 7453376395475658784780) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 10805829787) (lf 954862082686713908) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 1103496269055787046) (lf 15235326147) (lf 15235326147)) (node (lf 1843419) (lf 6272631657866327261206) (lf 1843419) (lf 1843419)) (lf 3178801))) (node (node (node (lf 145140366778374) (lf 3539301) (lf 145140366778374) (lf 145140366778374)) (node (lf 1450151) (lf 1026940568519524416) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 6125012661583527231496) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044872) (lf 7453277327278972731424) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14161207443) (lf 1117010364392734806) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 981902374027870294) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 7231790286609372577804) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 936845485422542896) (lf 2023603) (lf 2023603))) (node (node (lf 32437673615379) (lf 9150404801462079504412) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414162721943142426) (lf 1103496267847827476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1098999269653364932) (lf 675621314945531924) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195149)) (node (node (lf 1297089473536073758) (lf 9150548929844295155764) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 55530505150469) (lf 134701986414640) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 7231916392896497319958) (lf 1859683) (lf 1859683)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9150503894947532996662) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 134703731245130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531981545509) (lf 7453205266386399789082) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 8412670170690432434248) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081294923) (lf 6494001586253917896712) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726093) (lf 891802892078989348) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516339626117) (lf 900819991233364022) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 1117019159479058534) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 693631314334793740) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 107759119564868) (lf 2023607) (lf 2023607))) (node (node (lf 1279039888305635348) (lf 9150611967044938924060) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 1103492969715548186) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 7453277320681902964756) (lf 53332287332425) (lf 53332287332425)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 102262098100282) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 630578720528236552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 7453250302382673575962) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302663) (lf 112160387686476) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 1053952271484534856) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 7305766411889671651336) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 909818390100131878) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777044238822162438) (lf 112160387498060) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 134699301928968) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 765688909446594572) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023615)) (node (node (lf 8117288054694580748428) (lf 9150539918246993887276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592289) (lf 1103490771363348516) (lf 4362592289) (lf 4362592289)) (node (lf 14698504347) (lf 5903651740395191353366) (lf 14698504347) (lf 14698504347)) (lf 3227943))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 1117004865827602496) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 6124994647185017716744) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243941) (lf 7674755346455666966554) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 7516717067) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 8412724220483030745172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 936823495189987336) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 8781559999676346351658) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 1117015863091724384) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 134699570495500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 909804096448970764) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 10671579287) (lf 1053941275965259828) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1103478677137915946) (lf 14161633475) (lf 14161633475)) (node (lf 15101255839) (lf 6494001593950499291158) (lf 15101255839) (lf 15101255839)) (lf 3309873))) (node (node (node (lf 13490135177) (lf 3309929) (lf 13490135177) (lf 13490135177)) (node (lf 11879620745) (lf 1117012562409111616) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 7305604282303086018568) (lf 57730333810761) (lf 57730333810761)) (node (lf 1630363545429098570) (lf 891800693055733792) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1220629) (lf 126451354222603) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154988) (lf 9150593984532266614870) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12322920481182758551622) (lf 666609716570521612) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1108019663920054450) (lf 7453376422963449479230) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897477251082) (lf 85769423683612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399583387) (lf 1103469879702585366) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098999269653250196) (lf 6272586620770541846548) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162383)) (node (node (lf 88521223381137) (lf 9150593965840568942644) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681115943860034904068) (lf 1103492972131467326) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806307) (lf 792716004769005590) (lf 6778806307) (lf 6778806307)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p36217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a875d039012543a610a82568f1f223c3c750e788d6439636a8528a1c70eec0f850e1810e414286fc81f0ed143760ca820690f7190c44c887aa10342040fb50db915e1da403b50d9800e01c280dd01b016920be41088b1105d435e17080caa19f017c05a877f115e1da403a80071fcd407605a901d0279208e05a877f0f0622bc45187691046433c21e50d580d60b8c06550d380ee41540fb50d180be433e0048074a19b0cfc7f950cb867e4142864c291002605ea863c0330125431682987caa18713e485950c189e6017c1e5846b087d42fe3b688a30fb642ea85ec83d0a5142ee1de8300a173017c09e50b7874207c285ad053108142ce238875980be1d62858c2ad05f542be3bf80b49fcf3f9c12c48999166226437450a580be4292856d0530fb542ae1e88452a153017c03b50a78b2607ca852c03700e1428e3a781f2a143017c01c847d00e5427e1dd83009fe7017c81588690f86095c00980071fe540ae02f87710f3640aa80dd01b04b542760ca81f29017223c405509b81d20744043836f067e05ec8429099a03e1e8a7fec019016a3ff43aa509790d21f3a84ac1d3010a425240dc8a31035417e075905e9053203c4145095875205ec406909390d21e9a848cfd720cd40e681c80b4a11f1e0405a508d86de3ffe05a8fff02f53dbe05a852d1ede1dfa845d05503e1422602f808f00e6421e8298778a10b03a409d428b810e0a2a3f2c8b30fc91ff645987fca107017c0e681f10276420680f87b2a0ff223c3e6477d908a203c3be507d851a41ee04790798f9e21a43bd507781a20b2c822507591161aea7eec0b51fba01ca3b1c763109d217e459885ea0e7407c3e550718f0e02d2424c8b3109141be186832aa0db0c341ba4f978f8e3e5c17d506b843241068208fe2a0d3228c3df8fe2a0cf0c341945015819e4052832c78b11621daa831c5070195418606690169fb702e47ed505f80d207941a8814ea0bb05a406a8206a09f0c34827505b816a3ff43e45059915e1f1a82bc8a30f7d41563d9905391461db2825c0632095414603080b5203a050a827c3291f9a0dd23fdc8b50ff541363e4902505f93e360248f8ca09700d403847e58fca0ca23bbc8b10eed3f7e7ef82fca0931dfc3e380b502f20a427f5c6e91fd621b2823c0d3208b01440525043810e018c10c902d20830a343de903f91621f2280dd01b0f7d40f6031902ca077072c0cc80b5012240e63bf88af0ee940de15982fca02f011c052475f808e01240e247538f761f0c3a9875f0ed2209c80b50358f0602d23acc0b50efe1e0c3a987590ed2208c80bd01700e940ce4518822a0631eec816502f8f8621a4413502d84320962815c071000a04ea814c08f05f6409e3bb902591621f62811c5010195408680e80b4a033406405a501f91461e5a80ec7972037228c3c150198f0a3e2c09d47df8ebe1f7a80bc009087d40560d88fdaa02722bc3c9501180c2403e01b900d80e2402e05a8fdd9fba1da2804c88f0f493e667cc82fa9fdf3fbc3dd500783a204ea802c8af0f75400e45887a0903f22bc40f500182fa02d47ffc7a11ffb22c43c04ffb8ea63fe63d781f29fef03ac0a74ff58f32223c3e04ff3827601c47f8c7931fdf22bc3b44fed91621e2a7f5c8b5112d3fa63af87c29fcf1f0c05a875f0f0d3f9617582a69fc7086412b4fe185f63f7e05a87d71fbb22bc3bf4fdb809e02923fcc7050816173c2bb47658eca1fe27e6cfcd0ff53f66114822b0dfd22ae380872c8ec71d8c455419f82ea067a7ebc8a71fab22cc3f24fd38e2210cc2c34fd1844600ba3f7c8b50fdd3f3e38285550ba2046c2bc4fcd916a1f8a7e5c54b0ad9226e44d86e8909722a44254fc990ba22d43d44fc781f63f1607c86fe8ecf1d9c42e85b09f8716cc1ba8fc190ca21ac4004fbf908e215e45a885c8ec3161c25188570b621d844304fbd8dd22184454889a90a722d442947e791521f9a7ddc54f0b653ee6014802b0c313ede2e9809b0406070a7dac22f05da0a927d9c2eb05453ec617482a49f5f173c351841509c93eb62ca8fab8a9215aa7d4c01d0056107a7d3c389071a08847d2c2eb05493e8e11082c305453e862c7858901f93db61ec8f6c9f3f14241ec84ba9f3b3e7466f846919a53e767c78ce108da3342000c007000209647cdc2fd1f331eec7cbc8af0fad3e561c9838c9f27143c0f3858f0bcd3e4645788049f1f11fc2338cd49f1b019c06a816301013e2e4478798844b1c747bb42238446089437f4f8980da14242294f878a1612ea7c2c1651f070cd40934f81939e0e4c5254f7f81aa07640ae82069efb144c0654f7b8b9613aa7bcc5051eef07742f342118b9613ba105c2110172082a7bac9b3072629027b9c5f10a0a15127b8c0db060d3dbe457883c9edb142425945f38be61cea7b5c5ed0e753d8e1e98f629ed3140c036848907a211527afc5031ebd3d9e0338503091a11527b2c06701b2123c0404f63899e14042594f618a0612342294f5f891a15127aec5d307361cea7adc5d30e753d6617682a69eaf089c151468389461a0a7aac8a710df22cc4374f538dde1a9c7a8c5cb0e753d3e25185b69e9b193c7a04f4b8a6a14f40654f4981f6063a7a3cf4715c2165c57e4f478b36168456c4f458ab2156c0174f4386220e841b94f41844e0ba41374f3f8a9e16c215ac2f90569) (ReplayFast.packedGroup 6 0x41ec14750419efe10ae043842a80ef01dc8208eaf1dca1e5e7668e031ca203a40e8808521b61e5a858d0b11e11436e15690da8f2f08640318067051a410c3e587c90c6a228c45887970f021f6409e80b505fa160421d84f11dfe11642468f090db63c1286dc2811d3142c631e8efea10b011c06a821900ce0a040b48e9901023c2415690430c7a0a3477f87c9091a22c478287d90db60bf2820d0411c923ab476390691bf141063cc885d208238fc6f78d3b010a074c074833f0a3314643c3c2811d1d14660318067042a0acc01e82570f861eec43488af0f0e1d743bd879b0fae02d400c809302860bf41e284350a3216047698f611db1410604382192082372c686836f05221f2c3e488a311621ee43df87d9055e086403182811bb600f481682fd047a197c7095041867e0864043806320d2346c1579040a0d30cfc75bc219010e018c1b7906890bb3aac7188de31a5e021c0e9836f01d20abc14787cf10d21e9c0bd81950332066c7398d9701aa058c42e47a59d7a123475b479985fe1e9471f87991bdd41ae35384e48f330cfc3c98799111e1f04824c063050243a474747a58f4a372c19f8219010e018c7f187bf11461f2c1468f85855a3de61408e248f4b0864043836f05221f2c3e487cf114622c443487bf0fb21e9c1b781d300c63f8c19f87a50502374c6ed87a9877642c23d2d06b019a405c02380a70556019c0b480811c260bf410586db0a6e383a3c9c1d300c60cfc84242ff85fe38c23c1c5f11ef110ae0ca842a85ff074c755836f019a1e0c0ca9017208a0aac3e488b10f621f643c98e7307760bfc3a581f68f2705a442e47839bc603a40e9836f010e10ae0bd87a5111e1f34148821707cf0a04746407787ce10ac7578ee51ca23b346608e030f5203a40e88219010a018c3c98da700ee1e0a42ec1dd040d01de3c98da7009e074410c808500c606540d88e79206201dc7c280d310b940c60e8876d11461ecc1e081f09f0b01dc22e8efb051a1f2445887810f6202d40f984f10bd2146c2a28f049df701c401c8efb00ee0aac05484db10bb3c142408f068f2703a40e88219010a018c01a904b0ed222bc3a887930f76412400c813d04b213c41e284370b023bfc036845a8f5303a40e88219010a018c3d48e7910ba06540cb8da70f071e0c821828d0c6a1f2c3e488a311621db43c087d900e201dc05a82fd007210c488d47838432018c15582ad1d32014405280ad016e02f406983351e0a3e144518783016a13d477f90d908b6160409e8f070f26120486d445b80c642ac22d87690c6a22bc81850d9805a00ac1298faf025d42ae0388077007211748558efa9f0b018c3b687970f7e01dc85c825908ba11ac2c0863508b23bfa42ec0e903a20214031817d0f461e8445188b10eda1e5c3df87810f6201c403b90b904b202d40f98039085e18d428d91188f5303a40e88219010a018c3d49043051a18d43e587c90f9e228c45888690eda1e5c3c087a7209642940388077027a02d40be8da71d3200c422e842f09e206547c28eff004600ac22a47a9819e021415582ad202a3a646d38051209602943b48195115e1e7c0be442b87ce10ac7568eab194638c46f1808706de074c07490d9030605ec0ca87a91ce60eec42e91298f9222c47bbc8070755217602f80870522411400380d31d7a01c4760876d0db6228c3ed909e8f5306542d6805f010e022c0f580cf208a1f2c3e488a311621db43cb8781016a13c409e85810a9e3ddc2d885f110ba3afc75e88b509021ea40398035034541160438291051e085c15590451d19436602f836f010e1e8c3d288a3111e1db43e690d8a24f017c038512583a6017c1b790850f2622bc3b4805f010e40ac43487cf21b3436414851138f3620341d7442b87ce10ac19f8dcb1bf231a46f7808503a60dbc10c82910f961f243e788a3116221a43b688070f4e444c6e9912387760eaa889c1d3019e0774835820702ca412c6b8506b810a06540d8817b01ce35c2215c42b1902372c0ea8ff287cf0f9c83591131d5a3aac6518e311a5e021c1b7805f00660abc14787cb0f9e228c434876d0ef6023c0ca8199033639cc6cb8165041617c475f8ebd090201ca889c33f2226372a835d06b07ce02140e9842b1d5a3aac6518de31a5e0dbc02f82af051e1f2c4518797210944861e284370b0218d4278911f9dd64476036845a8857018c042842b06de0864834c29120d21f2a215c1d3222a37ba1f3ceaf1dca39447668cc11c06353c0318085043207440748033055e0a3482187cb0f921f3c31a88a3116221a43ab876d0f021f643bd801900ea02d417e809307ce10ac88dc51d22333bec77f8f691e0941ae7188e491a3638fc0318083055e41aa88bd07f052144567f98ca8a0ff41fc3d25113810a018c19f8c691bde34341b7821900660a443e5911191461db4038510fa0562036434880ca127424c3e1510d83a60dbc7f183af0f7e228c404510b8eea4426457879e9f333f8c1448f98a20f020c159803d011d441645188b10f721efc3ec823d04b243de32f82fc9ff7022487b85eb1ff61dfa881c0e5027544060158424a1ff01ac0ec8353029d43f60ec80caa1f700b4212505ba0b60a427b2c04d1ec943e603182588f0b1e1405a50f789e602d287ac19502f5426e031909aa1e7037c878c503019543be06f90ed8a0a)) (q (ReplayFast.packedGroup 6 0x8642168f7722860a443e587c9114622c43b687d9205a41ec85d9117000a01c285dc19500c6429403880310066049c19a8d28a0f7364467d82af226940b6647914518751efe0428eab194639cc697836f033200cc157907a80eb01d43d08d991d5632a4825876d11461f6c85d86d91db901d63d0808700ea361c7188c811a360864157828d0f031f2c451876d209501d63d081d900d2074c1b78ff700ea02d60af814e80eb021c1b7821905221f2445887810f96228c3df876d0eae018c0e9802b01c6445c89d80b5205a13c431a914f033600d400c8075086e117422a8d56a29f18d42788cfb0066006403a843708ba11546d6513b989e066c61d4ff7810e34bc6cb82af01ce066c147907f02f51e860ec806902ae3fda12cc07704b239247568ec7010a074c1b7821905221f3c43487a70f4239dc86e8d9f02b643744918d9ea1bb0214073819702f51e8603481d902be053c07190dc84b306fc03b87a11c7e3aac65481d304b239d41dd87bb22533664891c15b1245434e2f5848121a543d630a802e924703ac402c06922711f5626d85408f77065c845904a84b3057c12c479f8ed222bc40283ac8eff1a7c39d425983b2033c7558069029e038c07591491b32065412c806303a602148258769115e1dfc3cf80b502f613c41d080cb12461b1417a425983b201a40a780eb1b320654071802b02a6022c01a806303a6021482587690ed61db43b788af1162228c447877f0ea21e7c3dd878b0fb6216c05a817b02120bec1808259042a419c15c87c38fd216a644a87d484b313c42c0806300d2006412c84370c6a3b4c22a874b0e8a3b6c22e85a88f4306fc03b87c30f4243d47bb8c811c3e411c0ad8d869eef0864043806906de10b414887c91162201c0ad836f1eed43d66518e311ce6074c1b783bb00be021c87a8291000e01c43b488af100a0eaa87ac3bb22511e8603487a121ea320470f90472276361a823c3bb039e0864031808720961da43b688af11461dfc3e387b30fb602d414681f703e2427c15582ad0a3e065471290471cbd43d6034842d227643d2216c08704320dbc14887c911621e043e588a30f7e1db43ab81d300c6039c88b8197191e00d405a902d003201d42788635078a10b422e84551cf943d6043821906de0a443e488b1100e3dde0e991231b211e8604380691c6239cc0e9836f0776452c6cb80eb029e02e47bb88b10f421f241489045002643d28a5c197222343240f847c3837e01dc888815f04320764034814f02a6007401580e301d643746408d87006a452c3e1514d8c121a628a5c21900c6021c2c78e5b1cc211bc03a8769115e1eec3e38fe3074e0a423e1c1d9173e45240da8c81006a086403180cf010e01a48a58291051a0aac054820f22a245341d08fe30f8621a42c787711cb639842378074a29b32048a6914ea2a3137c2f9514f9cc6397c24186db14a9453629b858f0931452e10c8063010e1f2c3e488a311621d5c3b687bf0f02006403a902d016a10b422e863509e2115472d5149819e081a86ec0cf21ba445a888c0cf010e06fc03b8ca31c62017c0e9836f2222055c6cb803501ce01c43b488af0f3e1f1c0bd8195208944461b781d303b2033c034814f01c603ac6cb803500be07640439111040d44de351873aa22306540bd91110f45082606780a7014a0824396c6a705a23d420dfc077037e39243968eaca2330a0474a5041810a038c075817b0336367a396cec7010a08641b782910f96228c3df806300d205848168ef30c7a3bac0f3858f02a506fe03b9041223244dc73a83bb0e5a45220dec1bf0e7206f28a4c16100d244ec69d8d99007639d471f8199010a40a415987868e5b39d41dd8e3f03a601a40b0872d227703ac89c5017808e033480b80a7024e0e5c35382d68e5b011c034816105023a3c10a8edd019a020471f808517ca3664073804122760aac80b80a90ba607041cc836b0e5a079c0a9513780d207640ae8153029e03d407580d517ca0a04103913707320cda89dc06305f63f843ed88a30eae1ee43df8019047a096421b86211da6122c767513786d61cb638c872ca20b018c3e591050f9144660438219223244dc89d8d1b1c3e0abc8a3c28d0f9222c43ec9134a28b0abc0cc913ca287038c0759117228345040cc819719f54506692819b1b2144ee10c913b055e0ab489fc2811a5144ee0b0808706de0a443e488b10fb21f2c45187b9226a349489e819b227601246c8513d810e0dbc14887cf10d21dec88b8005011d44ee0ca8d25033636440758127064a0cd4738803d047544de89b91338432021c1408e25055a44cc14651378432021c1b78291226e445c071806902c244e60f3814ea26f033410c8195202e0aac899513587760bea899c7c911621f643e588a30f7e011c066806300d20584040825905f60bf41dd8e870c7a1b6c73e848d1d0544c614687cf10d21dec86e808ea25f06547bf512d855e0ab4694511980d205740ec814f01c6054c10c8f7f032a445c88c512b8502389473182ad0c7a410a88dc7bf114620241d651198502389473182ad208618f42c78e5aa22f021c0e9836f222e05ea820ceab1c62074c1b790411ce643a61dd836f21d1432604387b50f62223c45887cd0f424322874c08705023a3410b82ad1f2e0a42812d0250f91410603481d902ba053c0719040a0f7) (ReplayFast.packedGroup 6 0x3b341dd879904ae001c10a876700e11e6619c88951bde3b341dd87c11fd21ed43b881f1214a1d9e0ca87bb1d1d08263cc815f0f3207645f28339100e366477d82151d1e01441048195006a039c76681d320961da43b591091fda05ec0be810b0212152c3b387e320cd3dfe2a291510a813bee0ec82571fd21dc48258d99100f06c48a447999d9a074c19c8ff31bdd146e17f879700c601d419c808704321e644038cc11ca239e444a81cb085a3dcc7018da70f7a1f047f48069207e1ed43b89071051a13c41568e990a36053485490ab1e0e11bc77f451b809e1eec0ca8efb215207cc069851b1e09201e10c83391ee61ef43e0903f0f6a0a44146836f055a320470f8e25208e0eec44a81cf1b0e372c0ad87bb032a07c23ddc0eb00a23e0a3ccc21906721e646608f730f7a3fa481f8771051a0aac80a904b1b4d1e6619c82191ee61ef47f4903f0ee20a44146836f0556320480a904b1b0d1e5e17f807506723adc3dd82ff00ea0ce43cb87991cea3b3471f81cb0776201a3ccc79922663942772c0e7222d1e6610c8f730f7a40fc148828d06de436a3cbc2ff0f321e5a3ddc2ff00ea0ce43dd8eb79dca392475b8ec69ef31f2c82b82568f77011c06682ff00ea0ce43dd8ecd0f3207640ae808108ba083c82485e90f8a401476e88450fae17c476c86db05fa14bc15584bd01512176817843e900f446c82447bb85fe01d419c82191ee61ef481f8291051a0ab43dd836f1ef11eee043908485ff01d419c8e311d5e3aac756836f03a60bfc6978ff7055e0a3c3e587cd207e425c829901f10161f643bd8f89077639cc0b287bb194600cc449808f032a3d846f181d9040e037475e82fd0a4201ca3ddcd2f1d560abc718885d05023dfc7468195042e44f217fce311d5e074c755836f1d5a01d419c82ff194644946f180690f7639cc1dd83a91fc6201c6cb903f009e03ac148828f0426004c10b82ab005e42547468195208a02b406983351f1d1eee71891251bc6057c71891251bc607648a487bb0362365a3ddce31224a378c0ec9149006a38c407381d306de06540bd87a30857414c89342ff9c623abc0e98eab06de3ab417f90e91ce607647bf87bb1b2e039c2154efb80be3bea7f1c1cb22953e660318f989f2f017c8694f8f8042436245ac083205122ce04190ea9163018c7f348af80c6406a454c08921851d4e03287529147073480848a180c6443244fc083211122760e69102913701b48794897839a42e244ac1cd1fe5224e04190c6912312047c7407380be01ca0bdc08502f5095e03182568127020c049409581060252146c087051905f6042817c830702140c1444180ca110221fc065087d023e041808e894f0224253443d80ca10f2222c0650889110e032844282ff02140bf425d80c6097212dc06304b5050e0308142827b018409e413f80c204fa0a0c061028104ee030813a89530224254409181060242148c087052112ae04484aa851f021c1474181810a0602447c15f21fd2226454889a8ebb22a43ae47f391521fca438c8a910e120ce45988328eaf228c3ab487d914621f23dcc8a30f711e36451878c90d722bc8574751915e1d42416c8af1111204e457882c9007204c40147ed90261fb2432c86b10c921664358858909f21ac427483790d620da3d6c86b0f5913fe44a84fe879f22541e74887912a221a41ac895106921ce44a8872902f22d440b4883916a220a43cc8b510f1203e40788929103203c4404845901e211240ec80f103921a6434889090ff21a443f485b911e216a3dac88f0f691d564588754903322c440c47b791621eda374c8a10dd120ee44f86e8907322743744817912e1ba227fc83b09fd205641c84fe879f205c1e7475d902a0f3a00cc75d00311d6e3ad80188eaf1d5c00c47558eaa00623a8c751003101c602f80709f130dbc0e983a89eef017c0e58035032e01c27b9c0631fc53d860748061200d3d7e0e590dc9e9b076c82e4f4180da3d825ffc0d91ebd248e06e8f728c5b1c0c31643378e0e0cda3e7c06b1e9909be035826e8af31c142bc445580da11520a7c069029d054e034815282ab01a40aa408180ce02020a8c06902a118ae381862a8c671c0c319462f8e0618ba318c7030c6115fe382857e8af71c142bd45778e0a15da2bec7050af9115e036845688b301b422c445380da114a3e4c15b20bd1f1e1ec8f888f7f01ac7a047bb8362058c8a447a789be1cea3d2c2591d811e2e168873a84b31b4436d8ec31d7a06fe179906280ef019c27880cb05e63b0c27b84fd0f4901d603b80751d5e3b940df8e791ca20964660842d2246369a3b6cf97051910b60e583c10f7509660b081e7124601a40a7815301ea3b3477290db20863e8485841bf9d9a086472880851dca1e846d381bf1a9e0abc01d819b20f906fe0af87a11b4e39440df8cc11dca033c0ec8ecd00d2053c014801d229206540db81b5006a039c10c808517fe412c3b4876b115e22c43e3878b051a042415582ad064a02a474c913704a506fe0428ecd210a3b9203ac07700d206fc12c80751c923ab47638d45010a074c1b7821905221f3c43487a7208202d473b90dd1b3e056c89c40b580d2076405a407580ea10b47188d1b1c7e387c04182af0432451a216c1d30f7e018c2168ca91a7639d401983bb033201c68458070885b018c042806906de))) (q (q (ReplayFast.packedGroup 6 0x33c7c48207036a06c410785cd20962dd439d51038432018c0438781055a364c073904b006a1da43b5900520b21d447f68257207a0a44301810902161c4c1b890ffa0ce43ce2a690eb902e1f8a3c0c21920f60a343c08d92a1d336cc75080e707d943768538080a1b7357482e8ea0a1b317c410750c386a23ada805c0a722a20832692c5032239258e1b680c907710b6603b8219010e258c16c876d9a4a0abc80542d98432018c043876d18760abc821828d0c6a1f2c84b901f20ae1dec12b833905b21e8463481d101d204f48388581087613c4667911d078a0f4400c803f198d0b6661d913b05b2313a853c219225a0bfc1469043214e41746b091050db601146ae8f651aa51db6140876ca02f0bcc7c7c51101951db610c912d05fe08643a680870f4a1db41578d2885b300ec04742d585b21cdc16a496380ee01d47c7804f218e2ebc64780cd02ce258c83080a9037206ec8618e87855a1dfc488496384320aac82182ff05020e5c0dc82d70d421a944b1865f1d0d0e5e066804f014e1a9c16b8397019a013c0538081202e04c4869c0f10ff1431e0ed88b4a15705941034f8f80ee08647c78c8f21560bfc15690c2a15742ac861c2811ce142ae3a687a487db0864156904307da0a327c7c07700ea42ac7c750af80a2033c16881b501493e3e62780e71676033c0318087215e0aac1568c9700a2029405481b5036e12f47c7815f18d233640e890c3218e14ac85dc4f7217514ae4358785107a3e2c29585290b3204f2861cb3b2186431e3d38cd6a1871b6c66d4f8f9676033c7c750af81ce0864031808720860a3481f90970fb20bf4857815f18d2074483886b18d6242ee3a08cdca15f086414690431676033c0ed8207032a06d40db83ed1f1e325a1f6c2190f96415c12b87130f721e3484b8063010e010488283eca15701d403b90af21552e3e5c787a71c1d42e67b98ff51ec142c617980caa15f011c06782ab015212f483081b5055a076c10c828102d22f04752820f010245442f4845d1d421b6c2978841107e415c81f8257207a0a4419c863b06da3a9c17983b8a15701dc10c808720150fb60208019047608f40858603064e0fb4311854d1fd5429e75286db0c7a3a842468e9ca0fb36dc36d863d1b6612346d65079837206ec39d4259811e001c146421d86da0ee203bc2591ce601d403b8ca3043a34bc1578199205300cc8144f83a0a642a210ec39f20f2365c02787c91bc63afc10e907d0556072c3b99031108a065405280ad01a612f475e84810bd63e5c17c852e843b072c7c1821d0ed241f683e90a8843b03a48099059112e0a3c14687150b060dc410e9095868a1d94374508981a6136c054508587a2108a7d7c04f0262049c05280ad0052034c7d78252a0fb1214760507b842e00dc3c350798396065c01a83e7878201c203bc2591ce601d403b8d2f055e066482e83e6a0bf1a8416d505d807a085c824c08f041341e414640779ce601dc0e5816102ce378c6cb8ebf01d2065c1f382ad042e010414687cb0f9a1e3480f87b50216429c09e4077808e03340e58081041201dc6cb47a5810e0ab410b876c80ef033404382810f923a346f182ad042e0184146903f211e07a403b420985023a3476082ad042e010414687cb207e1ee43ec823d05fa1884104425980ea09643d250478216165409e501186720d447b08de28f4b34bc15790111b2e066c01d808f0ef21dec82987df05fa1e948938ca28f4b035403381db0f4940be17e902b8e9a0bea104c6db0411404669790111d1a0abc0ed87c902ca0a046f18ca3006640ac05d80dd1d7a40bc19c8ee4a0833fc4893502f9d820ee41b68483051e40b68628072a05700cc1578207032a40a6047901b88561de2808c2af010e085c805c28d0eda40fc3ec874d05f9146e0da81b70e75096628d825900e9401e2e5820c9fef3f8c39d4fe787ae0f5437f4fe380a20b4c27180a88f170b4c3c54f8f8e763e2602882d31f1202a434f891105f224ba7c4c05105a602a434f896c9f0740ac7b090971f160a343b78007224d096619c81db06a222d46f18d9704b2328c01a8ee5a24e3fc47b0472d8daa13dc294451b8a36328c03a81db0f3e1cb46cb88b582ca201a396ce8d00a2033c0ed8bd5073e3b940af8de3116a065405280a70e5a0832772c0cf03b60e7c103820f032a22d46f18eb78bba054a45ac03501ce074489387690ed6404c7f6813b027a0424185871506520d143f787e28f3f00dc15682170f0f0a3421587ca8a3701d412cc067019e076c1408e8d1d820ab410b825905ff413414642099d623d9475e407580ea0ce417f82091d6d14660cd8ee48413082428c851b1d9a34ec73a83bb1c7e06640e98787195200cc03847879a7639d41dd8e3f03321e1c3cbc03d056622d228cc07505fe146c71f82091a76146476683390f2e1e7c6544f79a016412a3cfc3bd0f3d3bee2a583ef0ad51e7e19c879e8f77182c017479f8066074c3cf91268f2f1e1c01e82150566095c3de8777225e023a28ccecd1bde0ce404281d301d2146488a47678b02116228dc2ff0432082403a83390a36346c157828d0f96415c7b9451b84323de4148828d06de0abc6a7420985fe01d419c8eb70f2e0bfc03a83390a3638fc7668ca903a6082473a83bb112a3ddc6f78d9902b61d9a3ccc19501491d9e19c88951bde) (ReplayFast.packedGroup 6 0x24be0378396922300a412947a78ad2042a3ccc1eb0bd617d458882f91501147e28f81f2872f0b6403b8075072e02ec05c80cd01a61ac666b81cb0432018c04390bb07db41c47f490971d090e5e03a807705b20fb402781cb0432018c0438397167633643cc8cd70f4e2cec027878f04321ac23ccc0870f0217ac838886b212e1ebc14681f305561e623d3d071212e0a343c7c2ab014a02a40dc81bb0f4d1ac682186b105fd1e0627884f509ee333c66e81e900da42c21cbc7c9009e059c1408397037206ec0ca82810102072c10c8063010e1e04246878f20e222c484b828d055a43a23c7c219039613c43c7828d05560ab40548bc10f4d1e3e0ca87cb0f9a415c3da903d03e617a487482ad0a86028c26f89111d0e1bb434c4781925e11740e5821900c61e043c7492f843200140748ddb1c260ab4882828c8f1f021c838886b212e1ebc41e828d03e20aac15682f901523a8425e85288f03019c10c84f10f020a341568ea109ee24bc753478180ce072c3e587cd203e40243da8f388a570ab417f4397872e41821f6c1cb04321e3c3c081cb03d6086403180870a56313c0cb80e707da325c0288dad19ae385414682ab014a02a42e984db09be07041cc91470432313c0738197010e018c70a828d198e313c66c857f0ad229a417c8af09c2b072c3e587cd207e407c80487b5211e05f40f984f10b5a17a40f487410bce33742c084fd027a333c2c78c689b5b021c3a08cdd09ee1b5483888690d6d14ae0e5821900c6021c02381611b5a0a3415582ad014a02a40ca82811b26376c75180e70a563a8426d8e9b008615a40858789202640144358751027a40f427883c5086e448a295c2ad0a563a0a6d6c0670396018c04387cb0f9a40fc80f905720121ed4847903d09e218d483e8dad032e039c0f9817d0bd216b40f4806701960bcc8a78e150c76384a6d6cdb51ae203a409e85810b0a36b42468458a0fb072c83e819701ce3ce60f9817d0b5a07a42f484f101960bcc8a984f70bd63ce28a9ce0f229f04f42c085e6a0fb13c46d984f71b7224be0f490b08f03072c10c87810f1f0334627819701ce41fc1b680b901760ee419c8351217231a23c0c1eb0432018c0438781051a0aac156907d0f1e325c02880a50152174c26f81c10732451c1e0892e8f1f011c0408f6520c20a042468e9b032a364c7518e9d008615a407383c70eb7042c3c7875aa0fb0aac0f5907d192e014405280a90ba6452e0e087370732451c8a4c92f05f225b28a3c6990c12185c129507d83d6011c83080a90502174c7528ea10db63a8c2fa85eb12b91e063e59057207a1e0483e874119ba18ec66d507d8f96415c81e804701020a04246907d21d33a9431e8e9ca0fb0f043d2478180c6021c0e5903f211e1e0485d8cd68f0308643e59057207a011c04082810f020bfc1568ea50c763a0e3a08ea68f031f2c82b903d00c6021c0e5903f211e1f343da907d032e07cc28f90e88edb0f4488e452b8432018c04384f70daa41c42959097097a0a3415580a885b301dc10c80870f021db43c082d900ee01d474180bb01ba076c8988769224e42a40198d5d0902357a898c219200a4164742c25705220ce410e4e838f020b6403b80751d0605947424787855e00cc3c34e858432076c7428d61226242a43b49005207a18ec3a08d62a26312146af51258432410c14682ff0f96199c7c14e838f020b6403b8e830432018c043815f1d120abc67d8d0d1abe039c01a904b03a21da44359013200a1d44278813d207a0f142c085850c6a44746ab4e898432410c14686350f96414c8924e8380ea076c3c082d900ee08647428cfb1d060ce47b98fe90ee2412a741c7811d053a1604382af006644c2741c07503b6083c10385cd038a0e641b58e7d8e2e22aa6c8c5ad032a05f23c0c78105b201dc03a8d910f3e39c40288063010e1f246e981d101d23a1473e82ab228e034c7448e82a28f1f246e980a5015206e40dd8baf00c6021c74487a71d0545162c0913d8c6a4472744c1d1090242a43b48e8910d539f610c8063010e410c14686350f9640fc829901f211e42a409e84f108ba11bc2c084591cf941fe0bd907f05213ebe1b6817a85a70cd40288faf014e04c416982d12273173c39d4d918f020b643cf8e7100a201dc10c8063010e01d46c880e7209600d43b4876b200a41643a88fed04ae40f414682910c061c4c155837121e606540b780a510d6034c7418e8989ee1d04744478185b201dc3c08074a267414c039512f8a2244361e884548f031e0488650ff89021cb2879c10921fe042a3c0c78100a2033c10c816502be43cc3de8fe9207e1dc4146904b2152446c1558db5090202a426d8db2a1e71e7c06781db0432018c0438257207a0ce43898635224a1da43b590591fda0a3414882ab06da0dc405283b9032a0bcc89780e7006a04243a8810b20ce180c879512fa212404c6b88db903a203a4435813d02fa13dc2c085ad0f0636ca892d04b2152446c6da848108de36cc7b48dac8f031e7c067821900c6021c0b2815f22061e046c98ddb032a0aac073904b006a074405287690ea221ac0108053202640142788e9b027a40f41e391238b0218d488e8e9ca237412c6d5d127007236aa886c0cf03b6086410782070b9a06540d881b522063e248868769200a095c19c873b222b1c1c380836aa21b)) (q (ReplayFast.packedGroup 6 0x44747b483c51d9e00e43a8452ba152121476d452580c60854852803711461da43b5875509e2404c80283c5027a43e42c084390c6a4474769451d8f9237bc71f81d1010a13fc43587692152120476d43979c7e0e7c0738035072e39d40e5819720961da43b591091fda3d7c0be810902160c341b9854b100221942d84397872e3b640698e3f01ce076c1fe8def03a2412c3b49013221204f42c085f10f06364410643979c7e021403183971cea072c825876910d613fe27b87411dbd0e5e71f808500c6033c1cb83fd1bde07447bc43fd819e076c0af90c3041d0e5e74184f500da3b4a0ddc0d30376137405342d385a6034c295801900ea0e7c1fe8397173e32043f98d87009e1f246e581cd0f1e14921cbc2d301a60ff42958075072e13fc3e4804f0396034c28a8525055602940548195037206ec26d84df171e205428e452581a608640318087051a410c3e5903f0c6a414c80f908f224e42a4278800500721174218854109b638147868767112d1476603873a89ff22d402881cb01a6145410c8063010e0e7c40e912505560294054819509b6446c3b490132212401482c886b04ae40f414887130c7a18ec1b8851d068e13fc3fa451d839603a444b817d09fe218c79f43fd87fa1492169c2d30a56006403a851d1902397c5788e628a3b0b4c067851d0a5601d41cb87910f9236dc05c80bb1dea1e626dbc1cb1c1e3ccc074889506860cf42c18f34902b00e481891268b07018c043848521521da4809900510d6225c81e85850b0618ec31b888910291e463c8881d15e302e405d84830f3342a489887688a3b0b6470f42d385a614ac10c8063003201d41cf83fd0f32320472f87f31b0e013c3e48dcb1cc2073424085eb0a3a42a4155876f014a1ed484e479985a60ff42958075072e3a843cc87c915e20aac05280a9032a12f46db8e0f1c26384477a86db0bd642a485a852e9b6f3a246db8ef58906120479b4e899e6a3ccc8188db5890a42a2578c1cb0432018c043828d208614743e5903f0c6a383c829901f211e03a4854889709e210c422e858108b23c923ccc1cb03d6086403188b50f22147415580a50152174c0e087370732451c031821903961e4428e8799085a36d23c8c42d1b650ff62958219003201d41cf82d91902387c3cf816502be38946c38dcb1d12014401a904b01ca0aac3b4876b014a41647f6819507f90b4e295801900ea0e7c3c88b9f19021fcc6c3879f1c4a0b4c0dc81bb15e2398a3f9c219006a412c3cf87690ed6389480290591fda014412b903d051a0a4438982ab209e0c440528375032a1ffc08487f301ca0d1a3c8c5250a5601d41cb87911d43013c02888b48a3b021c14682ff0f9640fc829908f0a3a42a245ac79f2206065c6c947918f223a8460f879f1d4a0cd416981b9037622d489380390e763f8c78c4ea18f921e7c89282ab014a02a40ca85d303722bc47508ddb090636de81890a895e30cd445a90a92142120c60d8ff71e2922d610c8769200a095c19c836b1f1220fe380873a8f231e4440ec42d1b6d1e460f591250556029405481950ba6452c88145258a56086400c8075073e0b646408e1f03b6083c10388b5032a361c86180351b9603943cf904b0ed21dac82c8fed07fb0a448278108803301d429280191d5a3b1c7798e49107e059c6cf80e707fa39dc0cb8ef1008e03340338ef5055602a425e84db1dce11e402185690502042c74a87910c4220741ff483f808e03340408f65050211742468ee71de63a547758621008a18f41e39043207a0aac3de80a9103212f41fd43fd97e2011c066806703b63d340b4820f036a3bcc8a8883f01520aac82140198a4a011c066806700ea00647558e3f15e239d41fe81671b323b6c0cb80e705023a3c10a80411dba07a428280cb05e63b7c31d8f3921f20aac3de80a91fda136c08585691d9d3ce631d86d11f3643e2753c13d20261e221fec0811eca0a0422e848d1d9e3b747478edb1da6011431082150c7a0f1c87c87bd0f8a2064414888107fa11042cb867495e303340ed892f82d2436200cc525008e0334043852b00c608644978ea71c3e2bc40b381611b0e3e147308dcb01ca0a340e687cb212e407c09e85810b0a396c7a08281078a389402080189d4f011c066816915e30204895848d1cb514ae03b8e308a4b033403380750a563ab47248eef00c60214742852502d2059c73b8d9f15e23bc2292c067019a3a1472480851d8e086477985251cee072c75388b09d0b07a47424ef5a0863a9e0f4883e8a4b03340238ef301021174763806703b6083c2f4883f208640f415587c50152211425e8e850a4a1b3c77a8e8785e63df2742c4f109ee032c1798ef4907f18ec31e8ef5202e3baa295c0cd00ce01d42958eab1c7e3b6403180851d0620fc0b481671cea366476d8af18396065c2f5886b1ff120fe71f808500c6011c066806701020a0422e8edd1d1e1b6c57882ab014a02a425e883f1cea072c7428e8383d23a0a742c86b21793a0e27884f701960bcc76f483f832a085436d8e3f010a018c0ed820f202a17a48618d990a5e37bc0738041108220fc42181d10eae415c80187df02f6095c87c817d06020c4438986370aa63d0c6d6c8030dd12bc610a82fd0fb61ee482b90f90c7a3b4c2458ecf008a188411e452b925e38c472f82190502398c71286db0a55) (q (ReplayFast.packedGroup 6 0x21c6a78d6319470dbc0e984f720b522d625e8090844b00647188799194622d469782251b2e367c73981cb09fe0e5a6cfc0190f3222d469782251c62328c06d8d9705ca00cc893876b0eee1fcc0474d978066017c04281950332066c7398d9701b6076c106820702ae378c0e8912720a61d042f88ec31d7a364e27b9034844b1e646518eab1c623abc5f28e311d561e6465188b51a5e00cc00c8225224d35162d68182844b066473980db1d5e074c1b7805f010a1da4884905910d60a4414780130556060c2d68225060d258e2f8820c844b13c41738ec309ee3af42f882250e8522d600c80d10f32328c7188eab17aa22d4739896317ca3abc1728d45006e00e401a8e8d1d62365c83b8fe320f135160e5805f010a449c3b49053202644246a28de301d23d840bd83391b230db46b0c1e90771351603481e5019613c481a4be5971e1da48938005000e445a5c7c36f2212416457880130521258e0688195032e41dc6cb8e8d009e0294155907a916b258c3cc8ca3003222d40d88d97006a2e3c5cfc769224d2e3e71880e71d56404c8848af11d5e0b940ed83fd2022378c1dc81d11f5d2bc61b781d302f5258e0ca88b5803238c47558799116a3abc0ed82e5194641dc7468037042e0ff46f191271dca1da419c905907720db414848b5994641dc746803701a20dbc82287cb20a601cc76084851d7d207617281e921dd20560f48e868feb072c88847f385560c1a3ccc28300311e3e01a9126837f079403481be8ecf0ce47b94719a1f2005c21f45838c761b4435a452b879e20e228ec78d0ef110ee7fa825a87cf1b5435b42d9890217ac8548077a0aa07ca03ac50f08a5006603a801900ee3ab47248ec71a8a021416c8e77039610ec65a803307ce367c3e4851d1bf113fe27f876e887735147248e7703320b4c88c42d99d8e39246a282d9196a00cc1f38d9f0f9237e40e887668873414c3c6901f208e01ca1f3c19b01ce00cc10c808500c6449c3b4876b200a41643a88fed1ee640f414682910e26180c158837121e50b667638d4505023d3474a819505a70ac482e4077803201d403b82d305b238fc68d8219055e0a343e59053087238fc10c8d1b055e0a341408e25007a441473142d988760b6469d80330332072c1f3442d861a0dca16cc219085a00cc16c442d885a33ec3e48d5f039634340748895067a0d0c6b0858307823e5a21dc43b1a7632a40cc82810a5600f4747452b85023b7474782150566023c3bc877b0f72415c3ef823d21ee43e228fc339077113fe3da878e887708640f580630a5610ec01887190a3e036427f87c902ce343404081990502429a38ccc3b18d200ec3e48c4e8a3f147c3e48d0d055e066482e82811bb5147e0f5851e8a5708640f58063087600c438c852b01b213fc0b38281010244b486e848d208606646ab863d1ac113fe8a084ff227e00ec1408d928e3303a40428c3b055e066470a828c8a570864140912d05fe14ac0cc905d21b61b6c752452b9aba34a415682ff0db6358228fd14109fe147c01d913e8a3f07ac8a081cb010a33ec6d982af051a0bfc3e6903f0f6a147c84744ff855a41740208cfa8877086416c8c3b227e0864156828d220a358216cc199055e4122169c077003201d41698e3f1a36387c10c82af051a1f2c82982d9087332041cbc033224d0b661408f4d1c4a065482e42d380ee006403a82d91a7639d41698ca90066076c5f291270ed61ddc7f683971bde0d440af87c9016a054c6cc8029003a038c07b80f503360424047832505560acc1b58e8f0e32094c37f860922910e5e01991270ed63fb43b4901303b6021403181d101d23b9409e886b06860cf427f8ed901ba10ec10d8215072e36640b290d8872f066c084810b0652152487542d385023d347478195042a0acc01e808f0ef21dec3dc90570fbe08f487c82fd0cbe3b7203bce3100ee3aaa00cc07500320b4c7568e491d8e32d421c8e77072e14ac77747918a06114a3c7d0a303e114ae0e580850432018c1cf852b224e1da43b59109200a41647f68f73207a0a4418887130ece37e41a387c90fe2367c42f80e7032e042c3a8817d0a9a16c23b3c0850a3b03a428e452b81a60864031803100723b9c26d80a905560a3482187cb207e18d4829908f1ed242a42188eea8a3b086403191270ed2404c802886b0ea204f4890903c872f072c28e8df903ca1f241cb8d9e8a4b17ac0f94397806a072c04291270ed20e5c05d91308a3b03a4042851d00723b9c29287692152120c779452580c6404c802886b027a40f427884f50b0218d43b68eea8a3b086403191270ed2404c802886b0ea204f481e84f109ea0f142c0852a8873392476383fd218e37e46cf8035010a074428e80e903b6086403190b9067214940398769202640148988751027a40f406483c50b0210e4295c635223d14960ed8bf108ba14ac0ca81b520fe258c292452b8ece014c2954767819e029c26d852b9de211ec7734525819e3dfa28ec0cf03b63bbc1cbc063224e1da4898886b01823a12169c01900ea0b4c7558e3f1952018c04283971b321f246f781d101d2431c73a851d1db214947478edd066a013c0dd87c91bde018c5f2852b0ed21dac809886b103204f421d8213002e001c3c580d30152094c25e84db0c363b3c23e83fa88771604278900500c643e431a843b1da6) (ReplayFast.packedGroup 6 0xff43cc8e7506da3d7a21ac035224e1da4884901301ce0e7c0e8813d02f605f41b9880110ca3cfa1f4c0d1006a449c3b4901301ce0b940ca83e9032e37bc73a81d1027a076c1068edb0b0a3b4c2f0806d019508fe0ab822502de006471f8ecd047e34ec01991270ed63fb43bb81d300c602143b4886b200a43346f7827d1d1e08541ff90f906720cec1a08435225108fe766823f1c7d0ffe10a90a51fde095a1f4c0d1032a41dc0dd8e8f1cea085401b90a5032e1dac6cc87b7009e056c07580a5024e0aac192823a847f03440e990cd1bde01a4042806304fa3a3c76e8215214a1da4802886b21f213c431d8edf05ce367a0b7c15700320a0c6544157844a00640ab823f02dd0e9e287911c847f08fc172827d074e1da40f49130874f429489380331a5108fe11f87690432416414682ab01a20b3e1728306847f4294854827d1d4a1214751416f82ae089400c816f1ca208fc1d383e9059e1da21f4c3971a350e9e0ab816f0032089411f8d1b0432116c14682b107d108fe728823f039e387c1678769214a449c712803520ee06c46c342cf8432401482c8f73074e0a4211fce51059e387c10c823f07fe1da43b7900520b21ed47b990b705210ffe85283e984fa389211fc0d10432065483b8e2520f64294155876b015602943db8819097a013c0298d871caa398c01b862108fa08fc08383fe859f034472890cd1b9607640af81bb041e06c46c38035224e1da48028f7306723ada0b7c157044a00640b780d101b6037c6db82cf1a9e39e4782819905b23c1a1e7c03308ee13141b8c073210e0242167cdb704320dbc22d8290840f211429641bb83b205de0af820682df055c1128219010e018c00c82cf026610dc0e98db70376353c01991270ed21dac80290590eee3fb47b9903d05220ce4389837102de05dc3d080910ea2369c301810b0a9a0fa441c83cf0c7a3c220ddc1d31b6e08640438063037640546d380e7006a449c3b4876b200a41643a88fed1ee640f414886030e260dc40b7810b0a9a1ba43b28346886f00641128157059e08640438063086e116c148836f06e2353c01991270ed21dac3b7900510d61ddc7f687b51ee640f427883390e2610d46d387a11cf2066404881f3097a17a428b85431e0910d6884843488b7021c03187cb207e414c82b908f224e42a481e84f1007200cc22e84310c6a354c8868d56886f00641128157059e154c0dd84371cf21ac46d3804f014a06543b3845b0a311e0634f869888b7116c852476780e209f401b8e988d633ddc01a8197224e116e3b787b5214510de0348219010e018c80a8da701ce00d48938769200a21ac3a8903d09e20f1421b8eff0b1e116a2a9c219010e018c1b78be5052206543e5903f20ee414c82b908f214a449c854903d09e200e422e84310c6a3a6c8868e9c886b039c0cd875102fa02440858603086e154c1f4852a859f086421a8e0306de2f9414881950f96414c85291271bb600cc16744359a5e3fcc19f80e9086a146613e8e98886b3fcc19f8219010e018c01b90a50ed2404c802886b0ea204f481e84f1078a160421a8635223a3bfa167d0771a1906ee15582cb20f63a620abc2250032055c28c82e5037602e406b80db01be1ac464741bb850606ec634806903ca0b940658e870a1e337466786410fe6410a0ddc1bb18760b3c647819905a609f464b42cf83b61d9c0ca90ab227506ee07482e50432021c03187f5191e06ec70a87f3051906ee3fa8c8f03a22cec10c808700c6365c0cb82ab059e0b34627828d009e40fc847878119ae06ec39d47f583a20b940ed8767032a0fb40ed8b3b05ca13c43c080cb19ae006c80582cd01491ee6304862a8f330794172879386a20ee21f6c219010e018c1f6476783b60b9410c81d101d241fc1b683b9067242e20abc2250432021c031801902ae035c06880db01be32046608c8f187636dc66b836f0332432483f8291171e07cc002903f0eea423c28b809082af00640ab8519850632020bfc0e502761e6c7f48f7282af089400c817f02ae14641418cc1191e0dbc1df87f48a33022c10c8195033245046478e7900920dbc14887cb203e1ee43c98dd32286056413f81271ce20c9401e82b10475055e10c8157050633041b7851921360a446278c690f961d9c3d04157811608640ca8283198244ec1b782910f96407c3c98c6903b2055c103417f844a086404380630032328c6b18db70f323304647836f213643241488c6903e61f3481f80690bd24024847817f09e216b40f38f930196333c17384fd19b938162f485e69ac7328c11282190f32330461d91172136039c6348c4f03b2055c0d882068ecf415c3b34ca38032089410c808700c6328c6b18db7050633041b782910f9640fc80f908f0f2613c463480691b3f079c0654d639946089410c808700c61e64660836f03a60a443e5903f203e423c3c984f118d2357603490fc9a5f074c0e88e02994706541128019194634bc61d83031b2d34be6db82e70432021c0318d2f1b3e353c6b1914106de012414887cb207e407c847879309fa34346ab8159091a0202697c2e70432018c6cf8d2f1ab9367e0ca8d9e9b6f074c0e58e789b2f065483080a5191e013c0cb8c4e994708640318ca3018a258a651c0c5040e006417380871b2e34bc6cf8cc1194633726cfc30320c1365e0b48cd69a5f))))) (q (q (q (ReplayFast.packedGroup 6 0xa3433c867d1f3e31a2146c6f70de21bf435b888b207e0a3476182ab18ba088c028833101521a8c1294aeb98e2137c7b6853f0d3631a422784890cfa31bc632863b0ad22baa686c6f70dfa057c2c88c3780da143c1d9877a8f1f412c0398de50902379a3bdc1db019510e637e86f702be16440b281690b02076c19c80bb01ba033c06d83b90bca1d041b6838107060c8418f8c3708721dec6738d071862343c688878f0daa13dc3b4882d0d6e19e433e8f9f1a191dee0368d1b00761dec6f88c6b1c2e3734157819b113e023c23d87751c0e41641e88da3005e01646ee477b807601b41478df318c2370c240819b079e227c6f682b307a23b3c6eb428f80760abc69e828f0f96425c829877b224e023c0cd8c589a7b0abc33c8f9f1a7a31c433e8c689a7b00ec893876b0eee224c04784c10336372a68dcd751ad635cc6228481055e00cc039876920b2368c1458d67043209cc6b444398b0210e468e80831a36366c6c48dbb055e0744074813d1a921e5427d903f1a7a36ca68dc0831a8235fc68d8d9c9a83020c1578d411b16311c240803300e61da43b8877320b21f7c4228da31a8e35ec1398d7c9a830744074813d1a921e5427b84f3207e36e469ec28f0cf23e7a68eccf11a0633a467e80871a3707440748c7589ee352221cc58101ca10e463a8d411a7a345427b808503a2352263ac0e5010e31d40e8813d1a923e2c3b7878f187a13dc6214c75986634746908035224e1b5427b8769105a1adc4dbc6790cfa3e7c68d44398b020ce421c89b7195631e464482af0daa41346d1828b18ea08641398c769a93018480e4cab81ca066c0bdc1d102f6426409e49b78076039465589b7190510e601d80e50b0232dc21c8e671dc226de0cd81d1055e05ec885808e887310e472089b7055e086482590c5051510e601d8438936f38cc7358e4104de09cc1578e69089e0b543688485136d32de01d80e5224e1da43b8877320b2404c3ef8845027a07446248d47196e09cc69a8e271b4639126a3cd351c8a0abc10c828a9a6b1b5487f82fd097a13041578f6d1c7d32de71b90ff097a13047b68e30989339bc72186d5055e0bf261bcc49186e017c69a8ef91bfa3b246a48ef71c9a13dc0728087033607447ff4c3798f630dc65b8c63197a02140cd80e703a2018427b8ffe9a6b00d46a3848100e61da48848dd91a6a38e46f5819b01ce07440bd4d47806a351c6fd8e4b087303940cd81d108721e8c0bd4dd980da41646d28d091b4637ec6fb8dd907a23b3e02c802e9b4b20b4809905901ca04f405981d11c9e369414886bb043218d41378e2a9b4b19e433e8f9f1c91368e10b82b1051531266248da31ada36846798da51b02017c2408083006613dc0e88fdc9d9b17741074df79a1235b46fb8dc503360f3a763c2fb204a0a2a761c217055a0a32760c4fd0c7210fa75ec6d506013ade0ef80f302a93ac628784589d1f14247474eaf839a40840a04ead83c20e1417583b89d570e147d94ea58ba6028c0e34ea38bf21892750c5c90e753a762e48576826303b40c6412b826200740954e9b8aae1fe274cc5570aed3a5606985429d1f0f6422a44278c4621c4442441d883a00842134e8d81a602a2744c05309aa3a161e9841e9d071fb41944e798b8a155c2bc46e3909221bc31186e30ad539de2ab857c9ceb15542bd4e73882215fa738c5550af1398e20a86309cab3f348374e5185323e5270ac6090d25384e03f849a9c1f18340174e03824215f23ddc60d0f75376e1c9873a9ba7080c0fe80ca9b6f048c19b48ff823615e246dc8ff0e9a236a6d3c2990d29367e14c83869b3320d44314d97861a0dda6c8c2210549358e2fd86849aaf048c2bc4d538a9616da69dc063104e40cc7f49035001e43e2697c08909f621aa694c0cf0195337639b873909c9335e02980a699830dbc1d74ca3896e12ec1e9821092c703744b14c97879611c4647c7a1087d2f9628781d70b121d9c2de82030bcd2e3e0ee80dd21d90ea61dd83a89003183c34947ff877641c440683a88feb130c01f80928fe717340e347a1a1be01ca3ccc46508de3ba23c3c6a709d91d9e2de8f4880e30eec0e780708c0705442a6c36102a90cf60ea833f027504363cf821900be021c01a904b01ca1da43b58751200a41647f68f73207a0a44389833d067e180c8278375021a1ffc2a688888d6308643c3407587a2163c03a45fd843241222a9c69d229909663bb903f04b11546156821705fd14660ec820e8a2f00dc03944ff8c2e43d222dc6450c961bfa21bc27d1bb510d62e8873a87b70f741ed86fe87fb021c8464327810e0dbc82d423f9fde43e20bfc33f02fd0896281845482df222443085b082af41cc1484019844a00640ab816f064e08fa1f4c54b0b610c9e1728e3f064e36643e48def03a203a41f48d3b0066449c7728769067244241fe817b06da13fc1dc81db1ce90ff60ca81991cea036c0ed90aa87d336643e48def01d20744172808500c6034413e804f1d1e085401b90a51dca1da43b5833906860cf480991090ea21edc09e855107d236440bd43e9832a0294155823b047a0cac2fe90ea864f38fc01a91270ed244241938d3b03360fa46f78ee5067a10d21f4c1e506a21e641b68f5f1cea036c0af8eb7041d0c9e01a91270ed63fb43b491091c7e039c13e8e8f07d2042419384351bde) (ReplayFast.packedGroup 6 0x6de37d86f70dfa057c2c881db0e82143c0368751111617944db8dcb1b9e370c33e8c3707720bbc1728dc10d623712086c1350066076c37b86fd02be1644287806d08721d4419c888b0e8205940db810d04b21304279828d05ca449c3b587710ee61ddc3ef88450122065410685e90a4e12046248e4c851b1bf437b815f03b61644036850f019509660db80330df6076c3a0850f00da1d4444585e5136e16046c38e3f1cca398424080730ed21dc43b990590fbe211412c83b906da0c7c1bc8cb704fa369212cc2e51a6a3922086c33902ca1bf437b815f0b2210e409a81b70df6076c3a0850f00da1d4444585e5136e10a41848581051a02cc26b8195040230dc1dc82ef05ca043412c8d871cca14ac00c410d8852143c71c8d7f1c523904086904b09120cc63b5877702f5096601984e304b236347278e37055e412c169d087011d096601986fb0dee1bc418486fd067219f416982591c5638842fe822306620aac191801d0caa094c7b4862b0d46150a12cc429021a0abc7b482590c6a41d2271ce6b1c66392c33e86b086f338fc6d18e24851b017c041828d06f21de43ba901f027a03946c68d2f1b0d0de64b181950066143c0bd845d091202440398769202604f40728d830986361a146cd891cbe39ac07281b4836f160401980e903a206da0bdc03312c617c429f8195116904d60ed86f70dfa057c2c8850f00da10e43a8833911161d040b281690df616041468135010a0744074813d0f2a40fc801837902fa1ff40bd860509c61d746a484fb094a36746dd8ec315d636523aec06d03b6143c69482e518623682302c4f31a91138e01a81b7a08204f20dac4fb1a9105ee3fe86fb0dee1bf40af85910672076c3a0850f00da10e43a88135051a07440748581027a1e54801817d0b5a26dc0b2816911160de40db85791a520bbc7c5876f1fda021403084290de20c241cf80190bba08340ca81b502f61cec2718dab006a042c084854b0b62218443387e710060ca41b982170eaa1814444875d068615a475f47fd8672076c37e86f702be1d042c8850f00da10e43a886fb026a0a340e880e90b0204f43ca900302fa16b44db816502d2222c1bc81b70af23fb481f901f187a313c66c81db036e1bc42ee820d032a06d439d84e30f4e331a0bec1db02fa06543fe4c3d80da076c2878d2905ca074404280610e8205a46218c3d1979310e0b4903503b6143c03687510e8213ec25284f319c632bc7618aeb19391e9e02187a6987719f435b475185d6032a1bcc58101d2074409e87952006407c042806103b61d0426b819502f605f41b685ad07720bbc1bc8751188626dc61d8c3d89f640d24dbcf9f1eda1d6e34f86948ea303a40e8813d0f2a400c0be85ad1f161dbc0428d49224e00e401a8d0319ee13ec7b18cfa89af076c3fe4379827a3e2c3b78379188631d461e43799a3a00d482580731a6612046984135851a1bf437b815f08721644036850f02ca05a409a82ef0ef504d609a83790702076c445874100da143c26b8751136e0b943bd47518baa08342e381c489af076c036850f076634a209ac0610672076c445874108521bc418483b90bba0bbc17282eb0bca08340ca8fcf136e06dc0da873b09c604d43a8810d1c7238ac6c08e4d1c8e3924043821901ca00d426b475180c2311c6408c79190a31dc63e80e50112086402184d78ad20f243ad413589ae3db2086c061021a360c6c58d8d1afe361c6be803908f60f24043821900e61da469781350ea10436072803518ba412c3b58fed021a38ec08585691c8504360728c5d20961da401a8061010e0864086852b0ea239941e48e5898bb00d471a8e2d0cf711ec2b48c5d00e514ae043803501ca018433d867d1c623984825834304321da43b587511fda042c2b485670a5526de68a8d1719d230cc6908d13136e0432445c0f9070617940c9479f81ca03a4674428d83b61bf437b815f08721644036850f02ca0a343cf888b1a120b940654c5da0ca042a618c1db12c606d42f881b70de21cec26f854295d7076c0db86f100a242bc3c5873b09be3a32445c15f0dee1bf42c8806d03b6143c69482e505de377c0b48c63006a1d0470082eb0bdf222c6f541b78bde06dc106488ba24e1da4802903d0c7637fa3cfc1db1ada339c1728d28851b076c37e86f702be10e42c8806d0a1e05940b4877b05de0bac1468d6919ce35ac622879f0ffb1774106479f8e8235e437881b5036e1d9439d80370072359c7f18d6e8ecb449c3b49005207a18ec6bb428d82be1bf437b85910a1e01b421c877b05d60bbc0ed874102d20e7c68685dd0bca08347e7828d01f2064a146c1950dee1bf42c883090eca06d414647659862341c1e68d04851b065437b86fd0b22143c37881b70e760a346f98c611b8600d43cf80e70ed63fb408585691bda138e1e8805309c602a43528424851b1bdc37e85910a1e0c241468035079a37046f48de701ce1e7c3b587650cf219f47cf8de28f3f00d43c7807309be117429f4765a07e3fb4761810b1baa15a47f18de0879b00d402f904b04321da43b59059200a3fb481e8713068e1fc43b28fd50ffa0f343cf829120ce04240738374879b021c33c86011f3e222c33e8dcf0dd2039c1e687509117372c70886e901ce159c085428d8dee1bf42c8850f0df631b46388c5f04322bac63586d509ee)) (q (ReplayFast.packedGroup 6 0x314e0cc88b6986b019c61a846d18a930d60338c528cb717a432d48938736224a32dc65b08ba030c05b854518693736303862c90b300f481d41298046006c09681290e0e216261ac5231cfa019c61a8cde9b2b1c846ca465b8a461174036865b1b9a12146be8f289b9b39f461a806d1e59196e23784710a4611746be8f3a8caf196c37986569a47173c7384c358b4a167c2cc88f1186a23da28ec19d0a39346668c8e1d0336348a68cc19d032e34626e5c4d50379371619f8eae9b731a9c05184ee8a47148c73e8db89b8708544584dc183a21ac2639c0bf0046063c6a18192986b1c746ca4c33986630d40cd8c72986706740cb8c329b7708e43144db98e8e240a28ec0910a3a042a647c017000e323a6d5c3fb10321daa6d2c5f90c45368e2a48fd29b431a9439d4d9da1d60ca263ccc791d45366e85682fc9b2b01b403485550b21363612e8ff50285362e1cd8ea49b1308cc6c3c2f7050921661cc8f5a8fef21643fb4d83956a41ba6c0c06b00d20ec418c835e9aff181c32c4d7d818602dc2a24d7b8ede20942358d79a1a210f26bbc68f0d22194a1d4c1cf07511d4e3a990f89aeb0e4c1c44d73878e118421e4d71842a43e26b7c5271adb44cc4204d6b808e0334040457b8042009c0168f450af535a628884549acf13546abc3d30965351e38f87428b7b16f40c94d43872a3d6a6a0c1d101d2050a69ec3e10dfd34d62df8f6c8843015c24c84209a670b8c16082270549162e07b858b02a934c60ea81429a531904692c0891a4308644584d1d835a04c268dc39b03861fcc07681929a2f2a3435e8a909a2b143434583e109691a0e3418d13910e218a688c70d115b1d1c3a2874915061774539461d8fc61fb440b88ad0c3a1caa45cc8b71182041c45c4d0f80d2032a0d0c5b31f920682686c5551a131c9437f4d07892e349424d4d058ab21082671c3f30dc317ec31146df8dbe1b845754cc787e219bc3114cbd83b61d4265bc7370e6a070c0e0804f015132be303862a995318b431580591d09109e2fd84270cfd327618b8115066d325e35686010cfd32261cd86a701460b6a641c01d2201320602980ac98fb17ec3128c799d0621da11fc23f00e531de30786bd0d3531d61cf874298e30f2c7fe4c6b8a6e17d2634c83b18cb213c2b54c61909e20ea62fc5d309d531763128c5990e61fa262bc30b065531462e48e70989f13ec625c6b910d241c2624c49f09423ff2623c2b1055a350a622cd27055e3a4a621c4a30cfd30f62fd82890d0130de25185b0986317ec14484a30d092bae2b68abb86562ad63f68850916b13e464b442b88561eca449c41504a5222e0198073105f421c449422f9fe204ea116c22d045e1bfa3fec08720e11e3e746839b014d12ae27c83cb088a20bc255476589f60f2c32084448ebb190422146b181d23522302c1e1070a06322fec0db0ef517be06d852b83ba032a271c51108b1135e11082a28953012c04044398cde19ac55d44378cca19a43308ab4879b076c76643798b9a15546ab42d38bf6189a147c74d16410a363a68b0c84b3212c442420d8f4210f2104c69b0d3e12ca0dbc0dd019e33f20dac4f508d61e84221417d855a0a2a0bdc6d50cfa15420bcc0330982024209ac6f71155043602a812c8033193c137400b8bba0ce400586f703b6083c05d83b906260ce4455836a80171bec37b86fd03b605a40b2815f0b22143c03684390e82222c3a881350bca26dc086800b1902311c63c8c89007619f400c828d05de0b9463b8c7b04320abc10480928033143c25e84c10986320c0bd8c7c801705a40b2815f0dfa1bdc2c8843903b61d0444581350bca1bec287806d0ea226dc086800b0b020744074813d0f2a400c0be8019007606d4627401983a203a409e87950eee022c0ed850f00da1d4419c874102f206dc6278ca9227632ac04a836d05120ee41778018836f0744074813d0f2a1ddc0da819b012106d60e880e9010606d462b417983b6143c0368751097a05e462784c109863144625817b8be2122429f417981d207440418cab03360db41dc82e502f232a424f8d4882f304f43ca87770106023c6a482af093e32d2005c1db0a1e01b43a88c6918da31146388c6118b200ec073819b0cfa13ec0058c6b0be205e404884bd098614fc2448c6482f31de43ba878d105a042c35d85690c6a3da4632400b89f619f426080910eea416440984a70952002c00b8d2f02f20a42086c6fb0dee1bf40af85910672076c3a0850f00da10e43a88165026a17944db8169006604340db817b04b20a3c16984c1041a449a169c0331bf235c4708819b0902227c1588436841b1dcc422876b0eee00cc0488195033608346ba8d790bd2120427b8526851f00cc6f98d6b1bde12040cd84c106e1096601986fb0dee1bf42c88741136e09646f98df51bde120427b86d5098201cc85a852884b3145419c8741051e0bbc12c428f855e00cc1478d790eca35a2147c03303360b4c3c742598a2a1bf437b888b0e8216441dc836d051e346a0bdc339087204d408681b703b61bf437b815f0b22143c036888b0bca032c01986fb03b61d04287806d0ea226dc0af816506120e7c17782e502f638042f78dde82f709644b1819502f635c46f783cd1bc509666b98df11bca066c1e6417b8066065480d80330a1e024404784c3055e37b46f8848902f5) (q (ReplayFast.packedGroup 6 0x69c0b588c11ce2230a020c06700da03fc475878918722ce405b801b0082029c05286a70f1a137427088f302ea376c46b44e18d4e348c47681751bb6235226ec06d00ce13742708cd108e633123c6c8cf1a46233228dc06700da01a407f8c8d02d6065c45b404180ce01b40348c6701ca074409e87951fda1e2461c80ff032a042c0218041198a325428d816b1182230c2e88e708a3702dc7f1806700da2ce428d478980ce01b40348c6701ca1e2463f81d11d4e336a3c4c03b00ce01b40348c6701ca01ac65080bf0046063c0c9819502161e243c690130ef20cf465f8385011e32cc65348eb9cf223ac2ea8e7d11df23bc2d288f08a3b019c036851d19a222446694cdb8076066c0854c41817e008c6204c6380ce01b40348c67017e008c0ea81d1197e31fc620c1a906fa063244ec0270036172463147b180ce01b40348c67039a03940358ca1018202fc02e8c4103e61ecc3d8901f2006227419e8339197e0ee41b6837d1ebe31fa620c06d00ce067461c80bf016e01b40338023003606540cb8c4101491476094806700da01a46338cdb0be2323407280ff08ba030c05b8541097a172c669816b0b2a23042bf84db187200ec28e4cdb80ce01b466985990b3a39f447d4cd5999a1cea659c2af056232cc13e8c94999b030c05b84df0a8132ee036806b0e42196265cc19500ed32d619f889480ef01dc8934cb18566024a656c339115d327e10a8256990f0a247a14c85817e008c0c987d5872a063a3ccc8510fda0cba3b1c7630ad5196e4358d490ed20014893457588da11e466243ed80da019c47e8c8486670ccc78884851e250cce23d847d1e590b36232847108de3c7a15fc06d00ce0afc44882cd190e3342166c46d08de338215fc2bf07da321a15fc06d00ce3e74672412988ba196c3ea88f902520afc235846508e211bc2ba87991e761174235846508de15d462984711e3e326439d8333018202fc05b806904fa3aa47458e19006e0734893876f0f6a07cc1838393059a34746b281991cd915d62ba85ed1e351e6609482bf0faa23e43cc8c9f066617d264fc7d511f204a415f879908de119406080bf00d601a41998c9f1cf6382475981cd112a433419c8efd07721d041be837b1e42395c76884fd0c8202146904c9f8faa23e409482bf08de1e641998471018202fc03580691d163b1470c81cd112a433419c8f0b0772175c3a0837b1ec63cf47718f3709fa34a264dc239065e322e62c86288f331174232846f18a61e6447e4c539b1e302a3ccc46f08ca117406180c1016e01a402e80250e76326470487990be2314c73d85411e2e073425e86a70d3e137c27c82a51aaa322c76848fd88de0fb6238846b1e750afe094806d186a23e4094845d00da01ac03485ed0be20fb47058eb91cfe30540e68f2d08fa3c4464c873b057e3bb48668f010e82195c797863b0da223f215fc06d04fa3a7c01b806d00d63ae406080b7224e1da43b590050f6e0afc1834c938c7635c215fc21505560afc11e8ed50cc640f21f6c129090a11ec47c85f10bda117403680691d0238347898c17039a324c64c873b19363c0c1f685d71ec63c9a64dc06900da38340e6806b219a3aea1f6c06b00da3aec06080bf07721d041bd8f311dae13ec33e83ec9933030c05b8d84992701a40368e0d00d63aec19c8894991700cc6c048018d7a2002643c06d186904a6036806702523e7466a806d00ce32167ce8ce500da019c7ce846719c10cce0b2802300360ccc0d981268aeb009c00d857518c7172c20f412988ba030c05b81290a81310663f83930319224e3db87d8835b33542308ccc825301b40338129035a21666698ccb08c633920d6c12900da019c0d68cc508f233520d6c06703590b0e59f846d167106b6230846d199904a647c87d50be2117405f80230036009426784db09b2363c7b5833310b204a40d6812f082a094c16183931a3a31020d6c0c1004a0e6c0d6839505463102094c023003600940948893024d310603380c1017e01ac03483610772324c64f8c6d194a324461f8c85195a321c66148598faa23e425e84cf09b6136422e8d8f1ed60ccc2f880c1017e02dc011801b1962318c68e8c8b060e0afc1cd8127018202fc033805d06c20ee46498c411922336461f8c9910b23212649c06d00d601a40338c671942323461c8c7f194e32fc643c19921353106033805d08da324c66d8c41193621646434c8b80da019c6454c63818202dc1c9830718c532c603580671b0d216604484f910b1327e034806708da31bc6498cdb190e16140e6808909f21ac2645ccbb196611b465c4c7b839a07da631c06d00d601a4033805d1966327c65c8c8b18c632d40e68585011213e46e28cb106fa1ac463d4da98d7a1d0a6c7c02700361c1438184229b0b13642a04d81855e22ca62ac71f1b01314e06180b709a21502626c0270036108c351841e91f3196c73e88f911f530d661a848109063cb261acf29090a3caa47cc74511f11f5661a806d00ce31343ea8daf090236c23eac06700da30d4626806908ba030c05b8d7d0be236c40b5847b1b5236f44618595118239e462a87d500da36146298d8e9b7b019c03680690be205ac6c78027003631442ea841f18aa136c6c28c53837a314c67c4d7d88ba35f261acc3508e211bc6de4c55818602fc05b80230326063c1ca87d50fe5) (ReplayFast.packedGroup 6 0xaa401684ba98a710346574c4d83be03cc0c74c47914e3f54424832b0dce15b212cc2590ad931161258632957b1c4c55e4c418b36169454d4c3f805e0c84358c55f0dfd17b62f686b09873152c6a98fbf0ad530d63f3886098671bac39d4b11911222143424a8195021d3c3a68b1095032a043a58a90971b10343184b179346041c57a4abd91122212558c59f0b422ada4b1c7990ae1250611382e9055123f605d80b9055200a40c648fb81da04ba47cc59f0b42164c55548f58b362502479c59f0b4227aa478c65f18f123be2e68d1a87fb074c1fe432783a60c9a476cc47188905fe0ea817e91d713dc873489d8df622721bfc6a106fd146606d8518866700f4658409580c60252166c2cd0665227e3828d0c8ebb13f43ae44398cc210e22fec2e50bf906a6019889e8253078c094403b807606a246bc5d31b71235632f8ea280330bc400c478f81a61e3a467c1dd12c506ee06d81ba919b1a7470a452383c6148a061c2eb0185232e0f1876691931a347da48c785d23d5a462c05104a5230e32087529183144c45fc2ed019522f611c82b891771b9419448b9873e351a45bc82300060044106489d87120e3c1c98fb49123182434e862c8413082434a47b1878e1102055c0d301551e4e28682ed0d1e1b2a3a9cc8f0ea51e3610c825c8f13015409747638b9215e23aac66d0cce19c458b45ed8bda3e72358c5ed19c2224467245ed91fa30d22dec65f0cda19ac55e4437956e10dc558452381f616f228ec067019a3a1a28dc4810bd614b2270cff5028113761e887908863089c7d8442f83c20e1417587928857011423a862107f50fb634f8615095e1a4a1c8c21f04dd0dfe14c82d686c71b6c7b740418c8243e200dc069003601041b1846f08e238621b1c06900ce31b42368c6e8663174c0e342d18a9615aa0d7c7bd21f104a62df818e81870dec7d140bf839a3522041c3391d5901762c088968087152c3b1401b80820fb400d804108e211942378f1f008223e4094801b09c21174237846518a611c40d78c991ed63a2c03380ff00d205ac2f480350086321473c805d117a0e541c888b880bb073405f802306da32e40c6404380ce03fc034816b037a22dc0ce81971a3d006e02083ed0252010c020858501fe006c02e85f108ba030c05b853f010623d42d2836911ed020e6918e7d11de167c2d188fa80bb17c4168401b8b0a03fc22e806900ce05ac46182d118a2175402e80270036363c0d78c99010631cc20f42d1918a39f42d288ca810703fc0338c33037a22da02ec8c301fe39d4460859f0bba2312021c12901ca010407f845d00d2019c1988c9102d6073402e84f5086210bc27c8cdf118e230c09e8cd91b2a1e5428e88c10eee332c1f78043117e06a42698c3e80bb019c09480ff00d20cc40b58c91167e01ac652804108ba030c05b805d06c60ce419f8cc306fe33942318ccb035e30fc041819d097a22dc29f87f305a206f21bfc067025203fc034816b0082117466f845f0a46332c462889d0be90d8e45d806719ca23241b1867111950cc602084e107d9020e01d8083039a40e40d441af9932030c05b801b09b614fc3c7889d0e75010622e842b1b1e06bc0948041066201b422e80c3016e006c1bf8c3509ba14fc3c785f28663117406180bf016e01b40358c350a3617b424283311d7517b606180bf016e01b40358eb906630cc4825451d804e006c2678f631cf2107a28dcd5b090a3562215c1af008201b421584e18be235f226ec45d00da30d464c8332885710ac240847b1e1d10ae78884771e510dfe61a84db06650df623e8c04835f010403681af1d0201b42428e7e857f075486641af835e0afa168c0c1017e0df41dc4077839a01da0d7c45d018602dc0368069035e07340e58dc905a232142eb854485a306bc0e6806900da2e34094806701fe11746be8f6b0bda0b440b58ccd038e22da0d7c45d018602dc2a28041025200d421585e9008204a405f806d00d601a401181f3032a06740d78d2d1a32342c0c682d106fa0dfc6a6817f1a710b4605f8195004601b40948041035e34640c785c3033a11741688c991aa211ec6ac42d180da2d5c39d41af832a01b422e80b70036029c2e584db09a606bc1688c0519a90b46036847b182a02dc00d80a70b96117466a41af816e065400d80a5032e00d405f806d00d601a402e8023058e0b441c9818d1cb6388c71e8e531c5e37241e490a501ca02543b5404180da019c094851d0082334a0d4c19d0121025604382190ea90106033806d08ba02fc05b8027003601042b1859f0ad2331420f81a9035e401c04a41af80ce01b403480ff017e008c0b5851b1186231463f85d5031d0256626806700da2ce439d806700da01a463380e500d6328405f802318c604f43cd880d012a31fc0c68c4106da32fc19f83ae812b019c036806918ce039409e87951fda1ddc013801b083e12f4042809518723a2426d8ccf19a213cc358409581ca00ec655819b012a04241b682ab064a0e720d4c45d0082158c013801b00da019c2b48cc5083e12f4626859f00d2319c07281950ba606bc61c803b09ba06a463f81d1027a1e543bb809089bb019c03680ff191a1ec40e341a980ce01b459c81a90e7506be22e80270036107c036806709b62244668404180ce01b403480ff017e008c47587891872010463f818f035e)))) (q (q (ReplayFast.packedGroup 6 0x391a12cc5fb1bbe0e542e689e3152a2a3c32f86ad1aaa09641f283f302da295c7108537093a139c0d385f4804f377c2e68395004e20fc7378e6b141639d44dd8de71b0e2afc1d88de51a8e0bb4152801f02b617d474687f2937726ec4e68ad114760fd46428d18937717ec55d89bb1592390450f4a0b804e20fc7378ddf072a173473a8a0b0e0e38da637c3f31531282e4f68abb141520fe6ef83950b9a1aa441f4c558bc239b2013ce7d1cde39ac0138707066238543a68c6f030a38d462a8e2c9c8b17ec7204e359642273c5838e4b147a17ec71a4e418e2a390270ace6f1cd6009c383833111c62a4c53a85fb18de05b40c28e2d1c2a286a716cddf072a17346f38abf076237946a382ed1cbe17d270ace2f10c216ca198c9e30e9a2832013ce6f1cd6396c6ef8de9072a38540138e690dfe0ec41d985f71c5a0c94198874d139e28f45838e351c950cc62fb81851cb6377c4d98a951436238c53a82390e2a0c2c7228839066221cc46a8a8e9c5b39d41ca8ddf1bd2396c70a80271cd20ecc37f81851cde39ac716874d12062834722811f1bd6088c19b811912dd38b637f85f7072a377c73483b3030a05b472d85cd152a238c54989e31c8a397c08f83311bd62a3c111865f0d5a0cdc6aa8e21035638b273aca6d0e9a2bd2737ce5b051b0a3453f4d8f945638d46c74e6d9ba617d2732c9b9040231aa637cddf072a0e246c0838d1f6e0ed401285e10ea10cc66ef8185072a184c6f580a10bc2374c637833100ae3992735c54b0a9e2b6a722cfe707c2399208fc11f1c8939a66eb87429ccf06942fa4027830a0e5437a8561004e3f9c1ef8e651bbb0ecc6ee83869ccb173472f84e7013617840654e5f8a7614cc0654e5b8bae377a712c6fd1c49344e6898f4e9cb3166c56b42d385a60ca272bc67f1a2616d2634c70f18d1394e7a284050af9393e07f83e50afd0936121824d005d393603f84969c97283468c8a3c9c93215c56a425986263e9c1c68337050e03fc12c4e4786ca25ba722c24d066d390e36a8fde98d30c2c40b8c690c3a229419486210e55390611c8d9d861636724a6c597129938fe55a856e90771c54185883a9c7b0fd41f98a969c77213c16842d398b20b4a71ccd99098d38de354873a9bd30e540148de89c6b1c5418590ea9c6702841984e318a9e38be18587151111244602a89109c5b0f9424e84e684b309647144e2b87ca189a714c5fb0d01389e11c82b90f860cba712cca5080a378a63ec30b047231f2711c15b02be070229cc5310a7138866a98e1d9a2619fa70cc06d1f1d30e601685609577128c1fa82d1187221340b6888715760e3270acd81071a00a470a4e1787b6447270ac02d0ac208b2575c30b0a962baa708c04f0259383e388854918d138362198f2c9c171c6c3a14e0990ae16ca552caa51c0f014c0e24e0384e61962700c431069e0e1a6fbc3e51bed37fe28584b49bfb0fbc7d64dfb8cd22a3257fc72115fd37e622784989bef08cc3174df58c0e18ba6f9c44f196131063918aff889e1962418c81711121f8c41888850652132c158868495c7131c41a884c95ab152c2d94aa58382071406780a893ff152c7a749ef803e00b420f49e98c1a091431849e586161c3c1a248f9872a0e241c5831f018123ce47989eb13fe167c4f948f391f223cc2d289e491f327a42d189ee8b332a9447c8c410b312a9656a8aa515fd03060608dea95ab2b54571859d15392a962cb85a3154937c6229865695ff2abc2ca8afe8b332b6c2cc8aa29bdf1804356868081830304152420f872a083c1c48ded83b607026f5c3951bc600bc6f4c1871b01379e1ca8db9030e0e546dc8d87030a05426f2c15f1b0d378e18f8321005d3786306823094271c3c3868a12841f07040e280cf041d377e73e8a829bbb0bb43a14d8786320ec438f8d8706bd376628987429baf0e1c46486fe9bab0f4c25a4dcf8e060c7c30686fe9b6317446d84dc98e4609a430386549b8b196432a851108a5314e3518c529b7b1c0c3518d429b730c641d88388957f0c641d8838695672afc335867115652afe58c866f157d36c608d857e9b5f171474c4d95882a15da6c7c9c51a3228aa6c3c431070d36162e780a1082e13ba6c0c38d1f4a0e226bec47f08f211b47874d639eaa1caa6adc60d048a18b26acc319071d35563708c6510e935462a48af89a7b016421146e387ea1b8a69cc07f093134b637586ed0ca52aee1438d628ae32aec2b84d2990fe209a691c30b21d6315a68fc30b0e26205a20cc6330c5a10647074d1d81ca02fa68dc66f19c5346618582390651343602880ac9a170c2c1944ce187be34f257dc5970b422bea66dc239011a0ae266cc7ed06593356185832c999f14340654ccd80a2029a661cc5906591b9e43a88770fda213c19686e70add32fe119832899732c3c2c98b0299670fd47d54cb18e42194a655c3d90a1212d24c9c5971325329e38e86fe98c702ec05e8c62958319ac3368ac0994b173c20b8e029943006c47443779f820dda64ccc990e961d145714c9995c21d1c57a4a8395061d343a48c958e9e2c4a541cc950e8e1d145414c95952a1d2c5424c918c022c42505ca0b0e92277a646c02b004204b2642cab50ad50cae07f832a98ff1d2454845398a72032a639c1fb019531be1f084ba98db15bc633c84f10e922e635588b898c7) (ReplayFast.packedGroup 6 0x1c6c36487429bcb041c8374d8780ae107a6a8c0dd20c534263a182ed1bba0e2c07c818e99430b9c2f74c9d8d2a231c32e4859859a2162639c27306bd317e37a86f701f930d606680a895f3182c204862a938b2714536464d8c9a1bfa56ec54b0add2aee2ab855b0325091e30682470c5929ee02b812c94d3046c10081bd0a4615e24e2ca570b2a29d208fc11f0b2e168c52849bb872a13424dcc1e90711256e18d855d1a11254e6ce8df086e70a241b941df83be054249cc1df01e6053a499c3d3005d12e625c860b07a618c2494c13d001a21aa492c0e5027924861ef84b2923f143c22a49198abe03f248bce6b1aa22b72485c72306361bfa392c0f70dfd1ac639286b0862b0c5418b802e86370c6c485490f80a64222486c9b9138e167c4df490b863a00ba32dc0630cb523be64e8337062a00ba013c02712652366392855f063a1bfa468c5d11e8a00bc0898578916f028c62f478780ca22da077c0ef01e21bfa3c1c6a10e7507fe0ff8c728c3b174c3c3432784320c9a299cdd30196026447744df8736182435082990d2a137c0c487410715137e6de86090d420a6434a86990a1a12cc1e9824b0c611366350839b09a3173439d43798e4e2a0a013c9290b2e24aa012c027004903062878498804f0e5418c8ddf157e0ec46a389bb05da1872012c027004a0302189c07f02d500966ef85cd072a009418987050bba0a6c39d84d106f2243c2ce890a86f30de44a984d90cde246463e892089b31d2452843798b3a0de2268c5cd0236080455d857e86f324ec49c891f06f2245a189c0251bbe17742e68313040231ac121431386260f8e4868597121d0c4e1f1831288031d2453043e38b2e254c4aa891912420de63358c7c86271d144a44025862600941bc88d914d10de66ef85dd004a090e3a281a58e922954539859514d5047e527859d14c1009618989bb072a377c08f85cd0a6e17d42f08203004a069419b82810486126c24c840100da37aa14dce9b1b0d03060138ddf0b9a030473e88d114f617744df85cd138224542ca8e6481830de40138e7d051e377c2ee8ddf0182256c29b8e750b9a0e5414d83090de2175c198873b138a08e426f8e6b1bca08040e181c702da03fc2d98c3506590a6e6ef80c112b614dc65085330a7639d42e683951cb626ec0128e5f138a05b41d98e6b070e1e0c176829b0b661d0c49286f50dd61bcc38d873b1d62136426884df07c6071c08b8dea92b7377c2e685dd0bea175c100895b1cd62be4198492590c21f9c48e8d19124900961c48d81004a0e32060cddf0b9a030437e87f90aee32847124a7b81821bf47128576818329ec0604d9d8e4219521bccddf0bba377c2e68707072a1cec6ce8379004e379c2fa84df038e046473e8de49bcf0d9c6ef82011b3a0de40138de59cea24f42ca89569b3b377c2e685371cfa17d41008d8f92661d344b74c8b960e17b63a68a74826b322c1944027804e04d46c78ddf0b9a1bf42bc811b0e4e17b418c836a900b20142c84cc78bf6331a6c7c135004e1c146ef85cd072a396c39d86a914d2361c46c4a078cc219ac5034a699bbe26ec06083b314d1361e2e6840b0a6e1fe42bf85590b9a17d40d88f8709cd31fe3a28c7e994b1bd42bb4025804a1d4255dc4d90be923e610085f4826b377c2e680270e0a0e5439d86a9026a030437e85790aee329420284d91cce23e2060cddf0b9a0e544dd83870c3a0a6c17687430dea15dc65284050181187630e8a68826b377c2e680270e0a0e5439d86a90bda0ec453d86fd0af2046c09a836a94f70ed41d98ddf0b9a0e5453480251b022aec0d287630afe1bd42058a7a957717d439f853714f722ac6504a698b9a397c62a4a1787a2115a474c663163d17b601385ed06260e5409183371bd2377c38285cd0e761aa408f8281142e01b446c840b0a6e124a46cc01b0e9223622f6c02706f30e541898123066e37a46ef83790e0a173439d86a90ec615fc2ac840b09b21784229828106ce09342f688e8942f090c729824c93bf229c39549af8a96152457b461d804a0a92013c0271bbe2aec1898319135e1d2453485d70c3926be55d83190626009c6ef89af0e921d1450c89e10bae361c2a58a7c935f2bcc013461d93be29ec4d78a1704720c2c2a5870f06521fac30e8e3a9b0f17ec6344abb9cb6361c0138d8f0e92377c68889bb072a27845358a7d152226c446e82390a962aec2fd8d9d14ba28642ee8e2c9b1f1d140134d87990a009a6aac7490e8a26c2642c74518df1d241b2893094df152c2a48a6e95e71d14556c74914d509661fa8c6e804f009c09a86f11bbe17341ca8e371bbe177418c83131bbe175c12c828e94171d34549425986622ab42e685fb15e639ac57c820118d6282c12c4af9941624ca579caf90a92363a556cadb137e2bcc5108add0a9e391251dca5f0e9a2b4a013c9cd004d28ae4e782391419096653f8a9514ae152c12c49fb84020f32147c28f152527164e289fb14562ab411c830b07e60b4a4e6c5dd1bbd240e471874d120509661f9866d1aa9009e6ef85cd072a009c375873b0d521c6c38f87170e12396c1468e6b04b2282c54985fb1399282e192874d1c6927364d98a1b152a2a3c11c830b107f3fac46a42598e2e396c1468e6b1cea1c6c41f874d04b22a4a41fc717107e28324ddc395076a06141c4483f8e2e)) (q (ReplayFast.packedGroup 6 0x134c26d861d04ce218c5e88c05166e273c6ce85a90b1e147445e8b8b02fe2fea49ac7030e021c1449e41038e06040c54785a3127619ac49a4a8f8e061c14547866f12892a3e3818705153e19ac550493d95d22bd43368aa282071c0c380896712de19b449e409783f6025c08182d990220b624aec7030e021c141a448118e0620444b088f78cca2592408c66b0b4f19844b443c38b4225721a4cae915ea197c57742d98e061c047aa896f0cbe259a081cf770e061bb437587050dde113c32986590b2209a417881e70a26053c00e802b019601f424c84970a72109204bc1fb0dda1bac04b8103089e099c32c41038e02040c3948133951e1d3458f410386c21c0439488f70cbe3d7c51e88f70cbe1c043838a0d00fe1c4c04b836111ee17e437887330e021c1418582d902062cbc31d8b4305da0bcc1e18387166a1f8c40b856714da0e84522410388ba00d4039876f10b6169c2b3810302650b6637582f105de1d0a099c07f01fe23dc32f85f902660c2c389845d00fe025c1b088f70cbe17e439987010e5e205c44c87e30fe20b641a48f8b0ede01cc59782e305d209cc5998b3105ae2cb415689ce85b301fc12a863d0c760cfc408815f15da073c1e18b4318320b64613867b0912303a1e1c7010e0e0f0a576c7010e0e0f0c5da48118e021c1c5ca83c385ce3c841198d0a82670c2c389909511321fc41a3813302d607ac18587130e02095440b8a950fc620446858d89078523de381870111ee2b963a68a8a91ef1c0c3808b1c812f07ec03f809b0e52025a0a5c7030e0a052c225c6650cd62b920a5c7030e0a051e573866115d9026e22585050931025e03f81fb1eee03fc39887030e661c043828707028e2ba45028107133e07fc0e3816b029623dc065844701a6026c04b84250935051e03f81fb1eee03fc0a38cb11976113c0b587011edd32ee2c78cb180fe3ddc07f86ed0dd61c0437785910932052c28288f719623daa0a3c1fb1eee32ec0a34f778dd61bbc034806d0b21051e0a3851100fe03fc380858f02d63dbe0ff8f6b93423d7e38087050e0e3d7c32f8af5020e28327afc7010e0a1c1c57781071411051e03f80ff0dd61bbc2c88499028e052c28288f71aa21c040658f4f0bca063c0cd89a19342197c4d14cbb80fe07ec37686eb0e021bbc65d844f1bf216440a58f4b150527d64c0810713c523de0ff87310e66071c7a780ca83f703fc38186ed0dd61c0438287070e5227dc56d8b0311ee041c4ab899713ea01fc7ab81fb160e197c5828f5b03fe113424c8d510ca53d6e37686eb04ce2aae364865493eb1c043818b03155619b4583499595fa27d4100810713293d5e77e816b06c23ada7aac70112d53d3e06980cd09313d363988f438a7a3cf610285f492f71c143838a6113b2041c4bd4e578946395a79bc6a10c1e1a5279ac60f1e671af434a44358e0a0e6c21a4f3187be16ec25d4c758d5631d2797c6bd0ca524b64ae874d12593c9e3a2895c9e4b092c352862c9b2b173c6ca4ca18a263282790c28500fe0daa4dcc1e313713c6638d86bd0ca93c5e2ae892098b707440e58c5a9e2b1b6c180479787761e5a61acee92149011e0238c349e1b31442e48f0b80ae15da61bc54f186d3c26350829907160e1c37d80f902521a62783c74f0a593c1615990570fb640ba781c6a30c653c061768d509dff14dc5414efd8e661cc40e04ef98c7a3b32461c4fd118536ae01c83c9098636ac0394ef78a261b2a5cbc2ed05512d262818458968f173c2bf419b83362e5c0ce8b468337066c0cb8b489deb086427e885c83eb07d43da87dc811f00cc0474ef181d204f2777c0ef024d3bb617390ee9c6b073471a4eeb8b5a063a116c22d1f653ba685682fa9b8f073c6e34ee789121372772c3cb09f210fa771c0b9018e1502770c5011ba93b7e18883749dbb079c0a94edb8fbe427a763c217055a3b1a3d2ccf319da1e946784ed999ea339c6748cef20d233c276bc1cd210204ea0efc0f303bd3b56024812c9da714241ec911c9da318ec6b887c5110219ca766cd3b087e3b260088e63802e22c20d7c69d1cc5025604a81ae9d7f07940a94ebb820e315a6cdcd9b00e53ae602c90fb04a53ace27985289d5f01641294ea784ce032a752c07f1bf10f8637c85c107c237fa1a4c3450692075409e4e9f8bca3a6628584b287c70f8c48a4e958c9e125a749c05912653a2e2698e949d0f075c06e90229d0b017c7ee4e8385fa14a442287e09ae713d42c28d729d03036403381e921d939fe1ec8f9f136e183c88e4e7b85d2032a737c4f9079610f2736c48900e939a623d84c306e1399e07981288cf700d433d4e658d421824125862c9cc7182434a482b909220aa72dc76f00e5394e3078da69c973e2c09e4e478d1e12d2722c23911a938ee33c86ca9c6f15242c34e3583e241540394e2d861a205a714c0a705bd38961438e289b3f0e4c6cf4da78d42369a660c1d319811876051861c98d7172c63548ff8ba223fa622c6a5188938863518e628a3b07a428e437f87260dfa123c6a5048d3856031900e989302246244c4f8112313a6bdc06120311ffe0e787fe89d30b9c18344e789d21cd4273485d8c8221740204925839a2492106c7c10ede449c00390f8802b35ec2358f8b112e0054002820c9b8302146e04df180963f426f5c5c90be937a602480809bcf) (q (ReplayFast.packedGroup 6 0x119c68183b9185e1b542ee85e506da082c0ca820f0ba612cc67d8e6f1042209c819900310d221040c086b7094623aa28cc1c90396073c6748cf512723adc0b085810b1e30bc67f8cf908de10bc81990531af110be2178cf10f96146467782ef04e609dc6768cf313f70ee410b82ad06da0a2a28cceb70b1e10bc6788cf9127205846178cff08de160428c875d8e82340a28ccef50eba00243d041bb927233a40e481cb03a6054c6758cf501b606ec4fd85189bd3010467c4db38b1e114a6cec5e90a89362636786d119fa33cc172889a9adf19041e384fd088935b610b82ad04760a2c68ece5520d907d689a83bb039e07d266fc37b07363eca66bc39b0132071a098c57911fe04c2665ccd7199611ac78d4cd788be119466f4cbb8b1216347ec4ad987262b62536cb3307762cd24fac9f514d932c62a78a0698e3174c2724bff97fe36cc2618cfc97ff131425f8cfa963f35b458f4b81978a2e045df8bff16cd310e27a85eb08ce14b25dac1b1176930666168c170c822f6a5ffc58500352f4e02c8424976b013c09744d580a61c0c38284d4972b015c09744d587a6135258fc4bf1d652bbe3818705003e43ea576caed0c7618f460c4aed97ba18e45e9477d8efa14a256dc4d3195505fe029817e95b33e540f08386956303646f44aaf88ea3ca254ec601188515362a6816a953715242cb856c951f17247394a07894638742d84a038d4e3d72500c6f70df6194a266c08d099927ae27c8c7093cf33b43108cf6933b170c2e049878e36183c79744198d461062112ce8f044a13aa4c2c02d00560c8a4c1c6a30c550dfe2a784a31c5e221433f40d185320e4c1bf82dd01a2029a4bdc3f50dc11ece5a087b3184924f63a689e2924b1c044b7403b88d611dc01d490d8e8a27823f8c4ad0d251f967f8813e807700ec60b47b388d6305a3d3ca071402199450147958e8a29ca2efc21504b910063a48a7083f301cc82a81f881371f943f8401b8036026c20085a10bbe1d144aa45df8bba3c9a200c70108021d2c4b744018e02255c2ee895e8137026c38287011931026e38087050bba100456d409785e607746a8407b8bf201e67f586228077303402c817e8037025c38187050136006c03c803b02fe108c1e9816902c2305c60f8bb31726022427c8d1c8077006c03c807b0136025c01d828302d209ec1408161181a2fdc5d98bdb178e2e4c2308473042a03944928c17184a1e543cd901f17fe140c2a087771fda3fa43d985e9097a0ccc3d390f918f62d7c0ca8635014a177c75848f394da21d63a28a6a8077025c606809b0e021c1401d45df80f6019c37587330e5e1bbc141816902c22fdc16b8bb30b220eec2878c0303d21d42084c47b0902302200dc09b127a006c04b81090acf11ec6064109813624f400d80970e021c14606803b8ad225ea00dc1090036248c3828703083a136c25e856708de177c8938bad16ae1dac3bb803a8bbf03fc4f545678e0a1c0c20e84db01fe05ac26784bd00e61da43b5881f0eee01d42b3803b10e9159e5ab8e6f16b1006e3828703083a12f400d899d090223cc2b38e89121a177a2b3c7310e5e159c27548f38dd61c0438287070dde057c2c885991536279c10081071309159e07f87310e661c04382870702d617d40e388f30ace261c2d08e670336260a4cec0971849006e3828703083a12f400d810901fe1cc4397817f003e014c02c84eb1d1e26744f5c07502d5261e54e8107130d26761b08097184a1204039876b0ee61ddc4228bc713d609dc00c899d17ed27ae37686eb050a328432a499d866643fc5b049958b1e3ada4bdcaa10e8a2a8a49ec0971681167e26d841c8213025c01a8b408137167c04d8108921b00d40398769103e24347378c130bd613cc6b7490d9822306c2f584f51add177e02987030e0a2eb4595803500e61da440f8e6f0bbe13545d748e78e021cc445ec5f51505026e03f80ff06c205ac04b8bb3013606540cb8ba31d6e163c0fd44d589aa10920fdc49709323d3c26d8cd68137117404b807f168200d4039876f0f6a1da440f80ff02d607ec04d858f182e125c24c8f4f1cde136c60f85db19ad07ee04b8bb301fe0d840b587051eae3adc0fd898d174616840e581f2821301fc2cf845d012e2d0401a807302121da43b5881f0eee2ecc5af8c1f007606747378e690982305c2638c2490eb2eb47378bae906f163c76944c789123032084c49d0e66167c07f8731038e01fc0b58e6708ba00d4039876b1fda1ddc399859f01fe1cc40e380970e06066c5d180e7021216cc3d385f50a2a2d7c8148091098e20dc43a8dbb133a1d344be46638e061c043838a05020e267a2efce6f078a0f4c21e84f51835176e39887030e661c141e98d57084a16fc70345b38e022a0a2cfc7010b3e2a0a0fdc7010e0e07ea2cfc2010bd217744bd874d0e0a1c1c4ca8ad88acf1c043828707154627ac08389888037006c7bb88e683f727dc380870515b6041c4cb41038e0e1c0438288f30e06243411c8ae915622c3a04bc1fb012e040a28ec04d210905fe38187052109040e380872902062b0c2ee874b155d040e39489350ace15a408187030e0211b42cf848502fe1774587417f926a3ddc07f87310dda1ccc38087070cc619b45068b1f1626041c4d182010bea1fcc77e85db0bbe175404580d302da2c342a080cb0b66) (ReplayFast.packedGroup 6 0x13ec67e8cf919f6114422788a30c1e08242ea8544914717947cf451b89f634921adc1cd039e339c1ad8cf4836b193c67c8d01017a02e405d81b5185e036406a80d719fa33ac67986db055a0bf43f088451ef106d610b82330c9e33e46808635017a00dc2388073116a1da43b5877119f641640da87b70fbe33cc1568ec3047a0bf433c89e70db60f4c67e84cf096906d606f8cfd036a13d427b8cf90c9e340a0dac0db19d6037c67e80370c6a021c28d8cf9036a1604451472581ea1c92451c05f114621ac67381cb039e33a467a835b1d6d146e06d8ceb01be33f401b8d01090601cc31a87690ee640144228e4b19de193c6818d010d9e146c67f4e4b842e43e26b6cfef00e532ee5a284f309ea33ec67c8cbb1da5318e2c7816a843b0ab410e828a9217117467e80d9081d23f627b8cfc904b01b4412485d84e633b2412c3850a46143c0f48751168a209467d87c70b7e318c2c681930d223f12412c825070a148c28781e90ea22d1467f8061070a3fec0ca860511fa3ab400e802b0c1e242a412c0611d1e247c67d802b19fe18140ca8ffa883f160406c841f19f2140c0748825104f18ec68040e980ce1ef43e0903f0f6e3e2c0a0813d067e0014074879f19ea0a040f0875119da032c67882e51ada33ca412cd710a7f0a04676441f8b02217406c864109fa20943b28d6f088a33ec67b83c50a02133c026841f18a214fa412c825104e3e2c7f4813d1253004c87c485d88ba12342478cf919ee0f1c27e8d6f10ba20940098e4a907b210441e901f1251035e03380d701953e161b68195031932860e7886a829305840af8353029233ba0a6c0b3036e13d427984f719f233ec681800b1da50526617814d067213c467f8b4506ae0d340a48cfd09ea120467c90a91c2e1da431a8f88829305340a28149194203642a64ca1829a0524034833909e233fc5a28161185e0d4c1ab834d19de3e1467c8e1707b618d43c8848919ee32846804f8f8ed23e26802825a9f0b13c423784fd1a06032c1768cf104323dfe52182569efb0f647a04ecf9fce3b3a7bccc4319fd3dde36a875c9edf1d0467a4f6b8a26340a7abc0371169343e27b8d02887b004c12b415d8b0a33fa008c0d500ce10f40088017079633ec7b58f570a1a057431e8cef05e214aa0aec0d50a32019c27a84430b02161467381d902ba077c687881519d20bc467a81d3116233ba21ec43d1ed7340c4108f5f850633ca21ec0d50a3213d47ab843f087a18f42c28cef19ce0bc40ec85131a1d3d5e06a8067104e3fa42898f569ebb1b6c2964f5783ba032c17682f119e233bc10c863d21f13d5615682fc9a5318e467b89e708c63b0469486729e9f385c67c43078a163cc215ec0bd05d60af41834d21810e3482797ccf11d5a33a25cfc25b115e40140018b9e9e4f190427e903320ae10fc790c01700813bd64108d009dc311ac4614eb3899e3b82744c4f51d0233f2733c5bf1f3d35e631d903d0f8a203c6c086790cfa33ec6bc8f9e9cab1b440318213001e005c003821919e20bac15282a905560e1417e8ce90fb640cc8298ec100e633e4617806d05d6143c0f48e810ea233f406a84f71c86072c6754d818da218ec35943818da218ec0618087010a003c6788ce91e7243e41c282eb05561f14153880f0cf21ad2061c063116241c46e18fdf042608644348ced055633c435a80c31d563ecc33c83811b0138be31d8075219d35e60e480b307c214542dc81b719d6072c6bc45b98a1201b4368863b0ea233c410c903d1e721f1480282ad101e1da467686b50cf232ac2678cf721420a0461743e1816633f44108cf907c216e270ec1d31af316fc67445b987b214243688f6d097612f433c85290b0621a442143e199fa208467c83d900da18ec05981c9168a16fc67481cb03a233ac673858f0b7616e4769815f02a2054c00e83391216096c30787c507c2211425e90e48b17203c35c423f99d603840e7881519e901d6001800f047d002e31a81dd0a1e01b43278cef1a021b245c780cb19fa035461784830b1633ec03a800a8b17022427990ce80eb340467e80d5185e120c3278cef0c6a07745a2874119ea162c6738075067e33dc650c25b1fde42822c5c44f0c6a162c19c825b148740142c4c7692151002e28781dd00da1b2406580d5185e193c6778b450f8e163c2c48ce711d6116c7f9800b19e915860ea8ce70b1e077c0ae840fa15230ba03ac3d10c9e339c03a8dff1a6a19e434787411db101d60368d01194233cc31a84bd099e33f436d874119ea0754036864f19de0f4c0ee850b168a33d42078ce90b7e34d425d80750d8223ac06580d5185d103e67a864f19de0f4c0ee850b168a05b4207858f00ea162c6ff868f19e235641b78a42881f339c47580e9067e30bc12d848b0f82114c7c58581027901d603a864500da0f4c207840b089e162c48580f70b7615822c5c1550b1603d422d48eba19a339a410c82111d63af249cc3bb19e923ae36a863909ea23ac44686b891d71b5431c846910fa1d2433b48218c721b5427a87d7105a1ae23e5ccf30daa13d42358d010f96209c3b890d11d811f2e31c86b790d21ae228cc46719fd083e67f846d1a01082e0b08c2f037711bc67f41818392146467580b502be00ac07180f501e606ec0a98ce919e616040e98cf51f420f3467c8cff0e8202ec05e80d5036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3481f9009211e060c27e84fb0b5a33e47cf8cfa8fbb0aa46ba82a486d30d4c1b4475989fa076c617846b0eb218e4680436981ee03d40148b4504de0da467c86518c92194437f4369968a03dc07a802904de0f1c68184290fba09ec617850b0a0a33ec67e83690f951f765a280f701ea00a413783c71a06008c25480cb0fba30bc0ed80d919f91f765a280f701ea00a413783c71a0613f431a80f319d202143ee81bb0eb11f7601184a90196072c67581b70bde1f2a367c15d02791ac667e80d9185e11c48544687837642a21b4ccf904de09c431a836919da30bc7ab8d008c8f00ac01480190c9e1a2c18e86468c9b00dc820813a8c8f1ac46d9457b80460364878442b8a1e33e21e3c6470c990eb627b84fd19fa226c67c431799d6073417fc33919e60d3c67a83bb075a312c404423f905233dc22e85eb009633e403284f518860f1c36a843f1a0618d43c9874119e233d404381cf077632843d781f680970f64284806d08ba17ac28a84a91a02126c36d8f5d0a5e13dc25e8d03195634547b6823f0cf21a3c34387b90b7633b4678804b1b661b04215404b80961b6c0368b450b1a256c6f882230dfe006418b825319de0aac10c82fe8a4f145467d8bff09e6149a11fc1eb0a2a01b417b86cf047e15ea367cd0104661174036848b19ee279c3678cf500fa2052367c6db0bd614541dd909f0fb61f743f0887d0f6a21143398c7b0a5e18d4673883717fd15ee0f5851505ee30bc070881512723e5a215c07d0195107e28884a905ce035a1eec63d1a0109fe13f8cfd19fe33bc67c821500821f14422801119d6310c3678d0086d309e432b42d59a0224bc676427f99fe036428280e919f2004467580670952340423680cb050633cc13f874105e20bb467a8cef19e2073c1dd863d207a1f043da8d9d03ed09fe6808cf91a0618e4679806701b212a4065827f1cf609d41338cf105aa33b415689b484ff340467c8d030c7213f40088ceb19de195c7668937039a0da2074cd01083e0f6467d83d119ee0f140748cfd09ce2ffc2798cfd08ea00446758cff0bd6149c420881b085633b413f8cf30db62a5a074c41f0042036404080e906d3058467340e9883e0f4467b8cff08f215ec28780d9004202041ee801119d60a04141836913ce18bc6798a53156e2a7c1dd8cf50b2e1d04681801119d6073413d828119de33b40748c92883f143c0088ceb00ce12a448f84530b02163c67f8ce7083e33bc3278d031a02203c67e80d91d4d203e27b81cd00c217ac367847f107a14b220fc80f083e33f40088ceb123e18d428784530b02163c67381cd0f3e33d46908dc119e22094674480f883e33f40088ceb0a1e114c2c78ce7039a160448f863509ee340c7b7879f867e10ea20fc01119d6143c229858f19ce07342c0891f0c6a019c25480d9083e340c3a08cf5067e032c0a082ed0f3633c47f4878c883f00446758ce7039a107a348c48119fd12a62548f93185d12a667f880f19de12a467e81e919ea079c673833f03ba33ac0f1879f0bd63b5c1dd8f5e801301cc004843e895312a46798f93050630ba254cd011f2630bc4078cef09521174246848f19fe33e467b863d078e3de43e2882903ce11042c28ce689533e4c617880f19de031c05c85450bd212a434881e919ea0a040b08ced19ce0cfc64f4691802233ac0e487c10f6a07dc1dd8fa28953031c05c85451dc6172c4078cef1a023e4c61780c51eca020425489e71e06007c010803119da08547d290f90f7a1edc11e82ab055a33c4152869f09da1a3c3488d0312a61b4458a4fa58c6a18f47b38cf89f4707a467a4f9d9fe242a27cdc60f0d1e19527c9c80f19de07240f381e919ce3e268668cf49ef3203c677863d04b6079c0f48ce7067e33d26a2c2a909760db46a2480f84f634040f381e903ba339c4078cea9c9709dc6794d79890a33fa407c2771af2340c6178cf5039203146798c350672203a61acc2f19ea0eec1398ced006e30d415582ad19e2089c3e787bf054a33e431a868f116a33ea6bccc2f19ea09dc67986d1213e1f6c625c27320a64294676480f8776443c1d645b98da20c022c1c06d01961d4417782e519e233bc67980870432312c87c88b10f8a35e440784830b0633f433e85b919f508262dd82091e6136ce288911c9abb07940aa4d2984e233b2692c0db1ab924be27a8037090601cc3b4882d0a26340c36786390d71228617885110d95224e67b83c71a51076e13c8ef519e5004613d8cff1b66019c0088cfd03b633c41768b8e83b736cc0088cfd01aa019c0ed80c5125d076e677850703b63542008ce4b1b6633bc68080d500ce004467c85111a4a33c444980cb03b735740ed81d719ce33d4674833f1141224e6d98cef1a020b9c67986db0502086467b8ced13ce01141568f55112608f26d9cdb31c9705a467f804d1a0203540408f65091633f40088cf89b6734046778d0319ee36cc67f8479050236326d9cd010da23d7a6c6cced13ce3b4221dc43b0281349628880d500ce0bb42954c4b8c7a18ec67c90171a05228e1748cf1010e0b8c67982f11a06018427b86d518951ade1b7818288a3340c36a84f70c6a03242c0844f08a2339c03081d504ba33bc1748cf10d6e1ff212ec1d500c20cfc451903520a2415c009825c914700340078d8c88a311446d945d59a06032405d84f709fa) (ReplayFast.packedGroup 6 0x864015800b223a16048288d41094a055a005c6350a361e3468187c10016202c1d48cea82a7021c0048ce703aa0184143816d02ee1e147c587fd10d200ac01481531a060d0431a8649136e340467d86d10cfa1ad21a0c00919ce0754030903520a600ac22a845d04f609cc617851719d9054e178864f02a505de004802b005213c40bb80190c9e0c7448c911c82ef13c468184fb19f639fc4db86fb1f4101760048ce703aa0a1c043806100561e8c8049053203e1e1407b8cef00ba0bc468184f719fa05dc7b48f6719ee09d661790a11a0105de1788d0309ee33f4278802b0baa3d042298c2f08ba42a202ec4f10012339c071802b004600a425480cb02a6193c68184f719fa06dc485857b19d6114c02e8c2e82a709bc88e83390b02350207bc7a320ae086407ac33f04ad002601581531a0603d4004887d19f1002600481531a060bc467782ed19e2086407b83dd21f103de00481531a060bc4677806301e633a41798cf505da33c41b7821907c2032404280e300561ef482b903f200640d4148818309f219e40bb40f58012054c68182f119de0bb4678821905e633d406480f319d203dc07a8b450c6a116c67c8341212643e20a9c00902a633cc17082e319e233bc13a87bd0d7618d481e46bb84ea1ef4004815319e60b8c67782e119e208646f4800901e603d4064802b1f42447213ac0f319d200240a98cf305ca33d41708cf106de0b8c677821907c20324071802b207e400c14881830cf219f40bbc5ad097633ea0a9c17719f2054c6778275185e017c0798ce900120f8406480850056099c4128455206a0ff622e8f8282ef054c6778275185e017c0798ce900120bbc67a82e919e20f8405d808501c612a427e907107fa1f7c0ca86bb077605dc67546bb8b72340213ac0f319d200240a98cef05de33d41748cf106de33d40088ceb07763b1c13a8cec8d6f19046e1853e8d1b35e468045af9c5e34020a9c02b003a00a425485af09ee13f427d882519fa33e467d86350b1e1e447368f7d08ba33dc6178d010da242846c687690ee240143ef887f04b60bf433983390556186c0a9836504a516be03183e101e633a404290710fbe10fc67a85af185e0044675909f0da234022d7c3e100c603cc6748085206a0024064802b0b5e33e40dd8f268b5f163c88e84530c6a12d622e90ce887f0e0468043e18012032405d80f319d2008c05981cb03a633ac67a881500220bbc6818c2f19de0c9c67c83698376230a193c4a90187160c68040098056008c254836919de0c9c065843f1a061a3467d85af19f212d467580dd1a4a33cc004858f08a611741f08d008013008c2548327019612d467581b7087e340c6928cf30daa13dc0048cf506d233bc0798ce9010a1adc06144b58d1a33ec21f8d0306d21aec41284b50f9b183c78c46bb81e633a40e586b70d1a33ec21f8d03064e0da46778063010a038c01580290f0a41c480488691a421aec67886791a891ade2d78cf90d1a33ec07980f50c6a206a2d7c43f1a06008c254832701960da467780f319d2190427e85ae8d1b10fc681802309520c9c065836919de03cc67484fb0d1a33e432085af8d6e33ac0e585ae8d6f00440db8519118630ba346c43f1a0613ec2548327001233d41b48cef00c603cc67480f701ea00ac5a2868d223a114c31a871b08ba1bfc3078d011b12313c35c81cb111a33ac82b8d2521f23954679468d81e603d47d045af841e3b3221fc0091edd0c9e278836919de03cc6748327039633ac289850f0a0a00446818cf919fa30bc32085190ea50c9e278836919de018c0798ce9010a41c481a8fe92066144c68183270a12140467c8cfd0c823c842788519087d0c9e0798ce9010a13c41b48cef00c6144c6819035206633ec2878cf90c820f2c107843e8013002428987cd201200240798ce9073e0da467780f701ea00a45a283270c6a116c67c8341067633c21a0c1d301c600ac10c836f1a4240f40c184f90f7a16b467d903f097619e4148433b8d7a1f72193c7cd201200240798ce903a60e7c1b48cef01ee03d4071802b005220dc1938cfb123e1f747c38cf10b5a1ada193c02b001203cc67481d306d233bc03180f501ee20dc3e6880b20120e7c0718029168a0c9c3ee8cf10e7a0dbc1fe8cc10dfe060c1d58341067617dc2d788890f560efc0d1432780c62d1433c873d0dfe1a34193491f80c619e43478327864e33c241bcb4510fa33e441b84f919f521f62c78db28f9b00240798ce903a60da46778063010a03dc07a8b450f0a1f3427a84f319f233ec2c7845b1da51f3601580f501ee00243b780f319d2074c042836919de018c3c28023095213c406587c1073e00a45a287cd19f213e467d88370c6a40f4678868f0fb920de365868b8d161cf437f47cd968a116c4858d688013340c0798ce903a60da46778063010a1f344129035206600242c0858f19f2190473184448013209401583a719f20da4677864100c603cc674808503a640d48299033106e3b740b0820b001230ba41bc36919de19040798ce9010a074c656482581ea03cc27e84fb19f233ec40dcfa11da51f3638d86351a0603cc67481d3073e0da4677806301ee03d40148b450dfe183c3ee8cf104320dbc3e682910cfa33ec69084b581ea03cc0158023095213c427b84fd096a33f467c85391f421e423e6c08501c6)) (q (ReplayFast.packedGroup 6 0x2242328cfb19ee16fc7b1413f803233a40158029010e02246788cfb0a1a1a3c154818b097503f60718d4881ef34ec764844480330024673801919de03dc19f8cf501fa1d7207bc0f7003233bc0058cf90012339c01184a9028633d409f84f109ea3a2406581b7185e2254675414381ee0064677813f001633e40048ce7004612a427884f5019633f406c81b7185e32d467540f781fa340c00c8cef0012339c0e8800b19f2038c01580c905e60bb467a8cf1067e0dbc07b813f030613e42d68cfb0d8a12ea07ec00b19f213f400c8cef0012339c0e8808500c241c47f486b7008230bc02ec0072019006600c805d0012339c0e88085001633e407e8d0304f634046178639216503f6042800919ce074400c805d001633e4071802905e209bc19c80fc80bb002c67c800919ce008c01484a909e213f427a8d0319fa0bc46a890ef04de032c06c8317185d00660b68009001600640a18cfd00ba0bbc0048ce703a2002c67c80e3004612a42838d0101961ac43b490130d9d050e02e800919ce0744042800b19f21d643ae405d80ba340209fc00b19f20024673808503a2038c07ec15d20a101760b6800b19f20024673802309520064178805d09e213d40658cfd036e1ac406f80d919d61da467990131ec20ce461a405d8c6a002467381d1010a002c67c827b216630ba00ccc5f1402194c37c80fc801700246738061168a04fc31a800b003233bc3278d031a020174674808503a241c4434827719e61b4435c405d81f203ec3284019828630bc09f863500ba0ce40048ce7067e0af467a81d119d23ab4678903d200a1da400c42bd8056008c00e800919ce017419f8cf5027e18d40058143185e0b8c19c84a9063a33cc1dc8de31a4233c47568ce901fa02142af88b1219e085422e8ced057a114a18ec13f063a19143258511001618d40a18c2f1a4233c40048ce700ba0cfc67a82e3067200ac00e8023005212a45a283b91d5a30fc6748453010a12d218ec00b0012339c02e833f19ea10fc68142e385d63484678414380ba002467382e3029a04fc005800919ce004467581cd0c6a2d14141828119e633b46808dc3070202146818ce90c9619147e3400b801630bc02e800919ce050c171ccf5067e053613d8cee8287002c61784f1027e00ac01184a90286032c3a882f30baa340c7a088fc828701f4074400b8016006634690a8801713c402e800919ce002c67e84f309ee33ec681801919de0cfc7b7400b805613c407180b30012339c3b49013027a1604229806f00ba12a467f8d01028633cc005853d029a179c0b58e791cfa24b42c9859b1295002e3b887df0ed24014278813f00ba008c25480cb05c633bc32782ef1cf6340c67a8cf10b720e8400542e3827e18d402e800919ce008c254833f207a33d43a88cf082870024673802309520b8a09fc00919ce038c015850f223a11542c0814319fa1234617813f016604f47f8817685c7207406f8cf521aa0cfc677413f8056143c22a814319fa12346178d010012339c01184a9027e07340ea8ceb19ea06dc40a85831a05050e015850f08aa0024673802302860b8c05981cd03aa33ac67a85fd063a33ca1a0c039163e14a467d84bd1a690c76617845d1a0242a436d87710ee61f7c4228f071e290b8e015850f223a00240a18c2f08aa11742c08ce701c608fe7ce813c828700ac287911d19fe115422e85810012339c0718011091633ac6808cf7039a17ac407813d1a061e7420f884519e6012c293413f8056143c22a845d223a16040048ce701c604f46a48f8b0006396a02ec50f0012339c01584a900ba114c22a85810c6a050c67e813f185e00442bd8ceb039a099c21d8cee827f00ac02e845319fe04fc7c5876f1b6a34020a1c05d01d230bc015805d08a633fc09f8f8b09021dbc854405d88ba050c7c5876f00ba103a0bbc4891a02055e8508cf6803300240148b4509ee340c00c8647063a399c79880fc80bb050c3ce884508ba0044246848b19d633f467b8cff0bd6149c11f8cf300ba107c68741438012339c01584a9168a055c67a8177016607340e88ceb19d2004407c80fb185e050c677813f223a0b8c22d81b70187030c681413f8012339c0718581027d0b8e02e8cf300562d1488e863508b6096c68187c50daa162a0a1c2ef028505de0048ce701c604ea0abc00919ce038c0ea813a81af01d4457405d8012339c03080e30056035c17182e505c233bc67a8cf103aa021c02e903481af002467380e3004612a4065889b01ae036c67e8c2f19d6073409d8d7b1f16000c3b7869100e5050e01184a90196002467380e300562d140e681d119d633a40088be501f230bc328911d08aa160422e87e52151002e0058cf30286054e13b8cee8287143c0a9400b8012339c0ea80e30056002c677833f0a1e050a005c50f168a002c67480f901f619440ab8cfb010e00ac014911d0682160427d81771a060ce400c4157801633a407d80f9005600a45a2850902ae33bc328911d0b0205dc19c80191a0609cc6808ced0da2399c33c855082ef002467381d501c6444c69841578a12054e0048ce703aa038c015833f0287017440483ae80bb407c82b8143228a1e32005c00919ce07541cf828701c605b402e81830b5a143c0a9800b19f63e7c33c8ed88017038c0048ce703aa01740c180870b5a143c0a98cef067e) (q (ReplayFast.packedGroup 6 0x428467b8059005e0f441eb8cf90d3611c431c82671571054e0a98cfd00d612a4876415380d601042548d010196143c67c88211ed501060208cf2816306ec3a9404180823402033c51508ee2ffc58f83c900e61ab43b48813094d01060a98041095218ec31e8d0319f20b9c70c4041802230bc033806900d601b46738cef19f211c4058822b11a60cfc67a827d19da00dc039876900821d72115c067002230bc0368cf908e201ac1158cee84ff09f4676422b867209f4676814d8bbe00dc6b640b180ce02c4036806b0e82195a058c011185e01ac677806903b633d2033c011185e12a40588cef00ce435c678903d200a1da485480111af230ba058c4a921aa143c67c8d29002230bc01b88b519f614044978cfc80cf004461784f1085611c43a9404b8b1e339a008cf5f050208ac6818067009633f406c84a90162140c0658ced029a3404368801119d618ec10a90f91e72415c15687db19e2427c1758cf48457019c0258cfd01b212a4058850301960bdc0088ceb00120bc417682f319de33c467a83bb050233b43d28ec71f320ce419f8ce702c2053a074c22b031902c60258cfd01b200446758067095233e405880e91a06141c06582f105da0bcc6778cf119ea40f482b87db0f5214fa074ccf9009633f468086d1050233b4449848f04f609fa058c0d91a02019c254863d0c7233bc68182f120c5012e0a68d01001212a40258ce7055202c467c858f057902c627a84690c7a3d74420903320ae1c62025cd01002233ac0e6804b19f213d42348ef880970aa467f80b1002233ac0e68d010db6019c23f80e900fa122c16a84f709e6340c67d8815009633d476d884285ab018c1b140b1802233ac0e680631a020224058800f19f60f642848cff08fe3d74420883d20ae160489e90f8857b05840a842a9802233ac2f58cfe852333e42898ef51a05086e13b8cff0902143c035805f095233cc148911d0b1e339c85490530552086c06542a985de0ba41788cf519e2340c0ea80871b250a461e88cf700720f6467d8cff09022c7c36d8d0084570db41d4422986b60bfa10dc21b01fa33ca0a0c353029d03f61398ced0ee21f7c3b49059001208a467a814119ce0d4c44780fd039e33aa0a0c76920b208a467a827319da1dc43ef9013017a2d140ea80fd06720d541a581410b0216147a740fd817603f413787bf197633c40db87a919d508a605d827319da12a41a7826f0f7e084c10e8cf08437145c42e4041a00a207c02080171d81076e67381d511d5062e304863083071e4c67d413f8b1e054207ec05f0f7e0e446788ced010e403a05fc6a105bd01862388ec080b712a40358e7b19e21da441680cb21aa0bc46798d030da213ec61d40199a02122467b8c2f00da00242548cef0032340c8508769200a1d0467a805b19d63c046788f7306720cfc05a8ce680b7002425481cf11d6163c3014019803233ec0368cef185e122467b803908ba140c28a84a909f6016c06581b700e616bc6759053039e07340e58cf519ce33a41a8842e80b73404677863b09f630bc25480bb0b0633d485085af0ed207548028ce704b6008e19c8180803333bc617848919ee00e4680845d093a0064681863b0046016c67982e119e235b481e405b9a0233bc31d8c2f05ee428436882850ed21dc41199005105a1f7c81e90f905fa086c15c87d111061a143594023891233dc01c8d0108ba01b4254889b0a7233cc65580730cf21da44168d8080330f640368d01091233dc6178503001212a45a28019049a42843b49059200a008c29c84b31956345433c868f19e2086481e8f73052218d419c836d1b66157438e8ca704460c8a011cc2f1a02122467b90a10ed2401417982ed19ea33c481e8f730c6a0cfc43e8ce680330f640368eed0912140c142805b05e2193c01785391b6608ac1148f17194d002e617800b1ede02cc0358015a19a33ba005c4a91dda33ac6178cf3002a33bc3a08317185e002c61a8d00802b32d47b7400b85e20bcc6778cb519e900265a2802b001633e400c8ce901f203ec00484f109fa13e46818cfb0b7e1a2c25d40098012339c07180230952062c07e81831a0604fc28980cb002a06dc05f8cea802b062c00a8cef001633e40048ce700c233ac0e680f787ba03da030c00b19f214640c18d03002230bc0048ce700c2062c07e813f0286208a0c1c00b19f20054677864101fa062c0048ce7004603dc0e68ceb00222e3c6178ee119f903f60c5801519de002c67c800919ce03f40c18d030c82097467a82e505d633cc6788ef5207a33f43e288290eca35bc67d8f6319ed060e0c5801519de002467380e305e60bb467a8cf103aa0cfc87040fd83160054677801919d2002467380e30b7e33ec04480fd1a060bcc67a81d5219503f600c8ce90b7e33ec2d6818b002a33bc0058cf90012339c320825d095633d433e82eb19e100560048ce7001633e40ae80150012339c1778cf503aa0ba4678808701f9005600c8ce901f603e40048ce701c600a45a2818b002a340c1e3813f04de0ce4828814383aa3dba00ac18b0286002c67c800919ce060c617801519d6060c617800b19f2008c3e5827105aa17ba0c5c00b19f200240ae8ce68307002c0ed8cf88287002c67c800919ce008c2548cfd171e141467580cb039a0364617815d003233a40058cf90012339c0718d490f0e) (ReplayFast.packedGroup 6 0x33ac1dd813b21061e6c0ca880d01d1019e19c801719ce019c809813a80cf004461787690161017619c801719ce07540088c2f00be21ac81a87690f5e407c033805d016233da033c01719ce07540118011185e017c00484a919fa06dc06f8ceb19e63d841dd87ff19d23e140f8405d802e339c0ea8011185e008c05b8009168a0d2c1aa805b19da00dc3488e8480b7087c7674041802e339c67a81d500224334617401780b633bc0208339002e004461783ff04fd010602080750046005c06f8cfd008216040088c2f08d613d40c0878680b709dc00b404b99fe12048544017808201d40258cef0082160402d8769103e401410783dd21f2005c220405b80221a1c617404b801212a40a0804100ea0044617804b0ed21a1a025c04119e616040118011185e002440f888f041609cc0708e6f19fe33b467d90a501fa18d422187b109fa33dc6818eb3036a1a3c6784041801212a40aa804106a633ba020c04119f20f740088c2f008233e400484a902aa05440a4820b0ea5010600484a902aa05440a48339004602f40088c2f168a01040db8ceb06a60d441ab834d19de33d470b81cf0c6a2e7a020ccff001212a40aa815102920ce401180bd002230bc5a28481008233cc06d8ceb04ee0d441ab834d19de33d470b81cf0c6a035a020c0110a2a0024254815100460bdc0af80e08047017467c850f00ba33e40088c2f0082008c67381d519ea01a4254806d0169008e025802319fa01a402e8cf900da016c6778011185e00242548155067204fc3b490051ee6095c12d8cf1000e18d4769876d019633ec67b82ed00ce340a09fc04b004633f402e8cf9002230bc05890a919ee1174061c3d108a5012e0258cf500d2017467c806d002230bc25480b5902a030a03ac58f19f1012e020805d19f207540254041804633f4034805d19f201b402d8cef002230bc00484a902a633c40208cf7007211dc0588e8500ea1da4044800f0c6a401467d8ed304ae142419c875119ea0cfc673814f016a318a020c15319e2008c67e806900ba33e4036804100b633bc0088c2f00be12a41e8813f206a022467d85090ea2032c67a82ed1a06055c31a845100ea11743e3415780b633bc41388da827f054c678802319fa017467c806d008212a409f815708aa1d44065845319ea0bb4228415780ba10aa0a9c02319fa01a402e8cf90082016c6778011185e017c0438d210ffa40d431a886920a602c467b83d1027e3a3c6b48cfb1a0619f41f3413f80220ff461740b1807211dc039402380d2017467c806d00b633bc0088c2f00be12a428180b11a02032c1768cf1010e008c81a8d2120a618d48508f6919ed008e058805d19f201b428184a901960bcc67a82ed19e201a402d8cef027e074c0e7802308ba33a46758f731fde158207bc1cd19d502c668080f7016233ec681805d19f2140c034804100b633bc0088c2f00be12a4368863b0b06313c09fccf5039e248c67540f79a0601a4020805b19de0044617845d1f06340444686d10c761ae2058cd0300ba33e402d8cef002230bc0588cf501ee3b4c2c781da81ef016c254805d19f201b4811804105ee340c05882f519ea01a46778011185e002431a80f708ba113c0ed81550b5e1c8c70e8f9b1f3d03de02d805d19f2340c0588cf500d233bc3e3858104ba012a058c05d19f2140c0348011064e30ba034c05d19f201b402d8cef002230bc25484f100d2076c67a875119e204fc67e80b101ee340c7b48cf70072449c3b48d01200a050e31d903c827f016c6778011185e01a40ed8cf500ba33e403684f7102a340a07bc4a900ba33e403680b11a0613ec67d902309e2016c6778011185e01a40ed8cf50ea233c431a85d5207a1f1c802876902ed02c602d8cef002230bc03481db19ea017467c806d102901a602e8cf9001212a409f805d19f2002425481490b1e055202ec009095202c4059805d00d216040a8814902a902c602d8cef07ba00440588c2e80d3017403480f709f2050c67d40f780b603dc6774143828633f40088c2f0952408c0dd805b19de004461788c31a063404176863d19e240f43e2900510521da4868844080bb016c6778011185e339c02e863502a6340c680847102ba3dbc19f825b0f8240147c587691a6200140394153802230bc02d836919dd017602d8cef002230bc02f81531a06190427e88db00ba22c20a9c05b19de00446178d010c7a11c44548cfb0f2633c4521903c828710a4020805b19de004461784a91dc20a4423584f51a061d4c31a815319e20bb4065806919ce050c0ab80890305055e02f815682a7016c6778011185e3b846818f6f00b633bc10c808709ea0044617846b00be054c0abc86b0b11054e27a8011185e11ac02d8cef1efe008e0ea802319cd016e02082f7002230bc0a982f11a06055c67e805b0f9633e202dc26d02a60bc4681804102ae33f41778cf505d233c40088c2f1a02120c115826719da3a3c02d426d82a60bc4681804102ae33f41778cf5002230bc00484a91dea33e410d8635089e09b40aa8ce703aa228a115c08700be00dc156821700e61da43b890590fbe3b0c1458f5505f60e8c357886a82af054c1748cf105e2340c0208011185e3404368827319da15447aa86790cfa1f6c67d90531d66055a02dc21f002230bc0a982e919e20bc468180c900d6002467d867d00b6)))) (q (q (ReplayFast.packedGroup 6 0x3b7a17bc1d50f3d0bd655a832c85d71d1c3a28afc85cf153c3b042e58222047401742e387263c22012c61b00490b86241851685ab193c450414b8296257215ec03300e50aa62808e8a817f06c405f42918d3a1ee213fc5551e1909f62e4857e84eb0ecc684426d89ee390a12ec5cd14d1096e3e384dd09d5095e34986990a2222fa117c0551fa108a6093812b00ae36ba10ec1d11de1086e0b38ab08433172c2fa420fa03e415c21e833c811f0abc047420d85da1a3c6c8405b80b6332c237846708c2332202dc05b041a11ec2398cd0841b3c3c2408cc480b7016c788420b8b961a8c29b840d09c907c66338faa83b71a9c6a141bb89361db424c41b78b463bea0dac6a71bb506363828ea080b7016c794418b8b9e15da0c1c59101d620120c0c2ef04dd025610c809482ef128c689867e82bb1a7c6a141578d3a062a0a9c23910de3f5445d8624829f38f455083f1158905260e681f280eb01d430c8fb9003e049a0a0c5f90e221ba209ac30d026904fe3308c788277078c0c6410d87b6114a07ec2ef1ac103de014802d13de106421140e9866a0432070c10712c5037e073867a81b71e847374089811227aa06bc2891bdd02fe067804f014d02de34c82dd0a1a359a002c0050eaa02dc3378669162902de3aa8b1d0c361d5447440b58d420a641c982dc8167344439540b18c5e18cc37d8737066d02be1fa8622810f0e6c0e040838faa0e1a03ac02b0042049a035c06b05e2333a036c50b0a55001e0038d4b1a560ab469f40698a6e0842033c06712be252c2c9895680cf019c4a6894280cf168447a405d8e06368202dcccb08ee334a025c4a31c7230da020c7c3065100c62058b4680470e646db40198b2e32ca00bc6a105321a6200ac4b10f01004606980a4801f1a9c45b400d8d4a092c6e6400b85e61dea004c19d0f2d001e0038ecb05623a5a003c2b3055e3a42002c437087216f45614003802e008c0088c2f000600140db84f70016340c67781db1edd00160018011001e008c070800719f633ac0048cf9002e339c617800d19de00143b49013200a00643e38e8f0b0218d44948896800f005c673801109f6001a002cceb001a33bc00b8ce7002230bc007802301c2000c0048cf9224e01740bb800519ee3da426e86350b0208347c58896801b21740088c2f001e33cc0068023017612a485287690ee241643ef801519e21ea44fd8cf4802b1dc43ef8769105a003c679800d0006002467c87bf0f9e18d46818d010da20bf415584310cf21aca007c0030166005c67380230176004461784a901be0eb467e8d03001633bc3a08f88801b000c19c800d19de02cc00b8ce700223fcc617400d80460044617800b19fa06dc06f822919d5002e0048cf9002230bc27b8d030c9e086a004c01719ce008c00884f509fa33f40db80078016340a001c01719ce003407b800d00961dc43ef8769103e005c67381d119d2003c0038cef000600546798023001206dc018835906ba010467c805b19da019c6788227070a1814755894119be02fa033cf771ea9016e01181b7002e339c05b8009168a016c67b8d7319fd010601181b7002e339c0e88ce9002230bc5a2821b17ca1942018c023001a012c3b49059002e339c0e88ce9001e001c6778003002a33cc05d84a91d5a33c44fd885c801b003c0038cef0006005c6738011185e017c8068031000a00e401b8d7b19ee33b419c80688007005c67380230176004461784a9010e02140578003001a33c46749127070a1da4809851f0275001e0088c2f0952001c6768215004602ec007806d0ed2401412b833920b20104679821d19e2005c67380671d5a38540e88ce880db001c6768011214a30ba003c04119e6003c00b8ce7004600446178067000e073467581b700961da43b99005108a01b467c8ee10eb901b6011801719ce073467581b703a233a400780bd016e00446178009168a2f94036807519ee3ddc1a0407580b20f440178213044643e42c686350ed901b6011801719ce073467581b700221a44617404b8046005c67381cd19d606dc008804b185d001e00b8ce7004602f40088c2f00be21ac81a900d0cb61da482b80070b0242a487c845d086618d422c8cf880cf005c6738011185e021c04280af19e233a40418ff28083003c00b8ce70046004461780db19d607347f98339002a021c0428f2e802b005c673802301b633ac0e680df19fa0044617805f10d61da4025400f802e339c0088c2f19ea075400a8e4b002230bc00b8ce719ea075400a8041002e339c67a81d5002230bc02f800f10d61da402e8cf700ce00c401b8ced00d3087c01180bb016e0044617800904de18d4017893307a233ec67c88a91a01019e00b8ce719ea07540088c2f00be003c806405d802209d2007ccf5002e339c001800f00ba33b40338769200a03d41398cee80cf00448938c2e80bb008c67a805d19d606dc0088c2f0006340436d8483217e01ca02ec011185e02146748003002e339c0ea800909520eec03890a5032a1da40c68f9106da0eaa020ccf5008233bc02e806719ee00240438cf1044e022467d8023016e3a4c676800d0672005c67381d500221934617406780ba00340018339002e339c0ea8023002230bc0338cf301be33f423b822f00e5019e02e808519d2003419c801719ce07540118011185e00242548067036e) (ReplayFast.packedGroup 6 0x45413182311eb21f7415342e585ca14943de866f0ce21aec3ce83790e920ddc4f042e58a4a19bc33886bb0c0e0de42e487970836102419182e504c61c6c2ee8dc486471d8c62886f50b1a098c6e2427f8c0e1c842aa827f0646102422d424d8236093423543778f72241c489893f061625b449382890bba25541bb85d712b11ee651c89a713a228745078975061a0a242ee8a2506ee175c514479d8c0e1e72292c7d5001a1ee429287b90ce22ab23dcc7fd0f7219c4637464b8bae192a126c7370402093448787f28f731ee43fec72708811ee63ea87bd0ce21ffc3dc86710dc51ee62d186710faa181c3de87270e922a0c50c830b100a08cc68587eb109e1ff47d585dd0f7120162e68df51b9a0f9439b86a30ae203fc552816d0bba29cc2a48fab0bae211c7048a7c8fff1b8c2d186070e9228644bf830b020e15c43fec3e507de260c52e47e58256000a3eec0c912a51f5629687d18cde19c435d47cf8b3a168c56b47cb87de2b323e2c79b06f101761cd805c8f871c9c3a487451bf611023e0c749147d101e20389828f7b0d843d747bb8e8a1b3a3dcca510ce229ca3d8c1af0aa61b0c25947af8e8a1c922b6c3ab135e15b23d2c1ff038d1e8e2f086848f43181c6bf83d11b890d3e1a782848f3f1c7c1af82650d0d1e7620a89828f3710443cd40b1849e02c23cbc62f0f2e15da3cdce9d0c5e1e5e2ac878d8ab61db21e1c3c312911db61288245005d1abe6e68d5b04a200ba319c58d0ed918be31786330df21aba058c62f0162182c30681148f0f02ec06485428edb0b943b1422f803a106c3b68af90e0618ac37c86f3045d1e064c9898e8ef7333416d476d8c6618b420d8624812f025c0b546c18d82253a3b2c9470b2e254203ac0751ddd1d8638285570dfd104e209849b009215fa092ce5915bd04560928114880b173c30985790aee101417246138b9e15642c682e5082e15fa308c6130df2184417285788ebb2a9c2cb8a9e8afb3c2c2bc422f845e15f23acc1df11391d560f480ca8ea71d2454647518bc20da434247258e9224c238cc74914e51b8e3a489e08d9f1d244bf4115822a00ba342c5e30b5e1a12363c5c30bea17642d746c18b2e251235fc7450d771d2454446478c8e1ae62f185ae8d6f0c641ca8db907621ad60ef835e8d671b2436380ca8d6309a462042f58a92041c17a856c8d5f1cd42bb469b8fde2792348c54b1c7e41ba346c6bf0d82032a345cc4d06bd1746185813e86ef128c2a7817506ee16da091c3950ba1008e09180230ec51a1e77b8742875b1a7c1d646859e7a032a32dc303060a032a328c4b50e85192e2f181928ba3046c2e88201038e17d4487846a8a8b0e6c2a241e183c237b2324c0c70d9509762e8825d11fe046c100846b0bea014c26d852309c1191e2e68588896b12d4460445b896a116a117c4b5045d008e25a8022865b12d419642e5896a0b9212bc4b504ad025e25a809680db12d403640f7896a03da322c4b51d25002e25a800a8c4b12d43dd4623896a3c0230cc4b51aa1181625a8e8683ff12d40ff4603896a24ca2fec4b511a10c5625a83148bdf12d472f45e7896a23ba18dc4b5063514ce25a85328a7312d429c45df896a378a2eac4b51979171625a87508b7b12d46e945bb896a2e3a2dcc4b51029032e25a80ca8b5f12d47a5402f896a00ba2c6c4b51e89162e27f8da68b1312d462a4583949a0064528457b8bf21c4441f456186a23afa2afc6e313bd15763078c9c8aa31a7c79945458d4e028c16e453f84d21f32296ce7d088114ae0148c388a4f1c6c6d445258e8a2a82028c0ad190201440ab451f847223c212ccaa304b22ada27fc4b509fd146e35e8e528a330ecc284c6c50e85062e202818a817f02fc0d8812721a604aa0a8c72502a1140635086948577023415d44fb8b8a39da278c5ad096512d673e84b5120513860e0878f03790b4e18582d289bb0e6c05186a705bd12d63a488dd1cfa1d1447144ab81fe15fa254c5f90cbe188a252c2a10719123e02b8e06890f155c7a4447f881a260a235c5d10afd116e3818dcf187d11565598b1b15822c82228c08d000511162318aae88873c7c796845f1e7511062208a550e8a295a220c7490e9a2b0a21fc5bb0a16248221eca8b0e9a2c7221dcb1916022c2c61b8acc886f153c5314129805604a2043c2010b9a021a217ca3d152a0e84525442b8e921d1452e441f839a149220cc4f70daa14b2207c1dd0be90ffe3c48b950c610ff600b850d1b4d0f9e7a38b13160e164c57a420f867e44d410787da83a30f9c0e881cd03aa386a1f3c3e70396074c6e843e79b8e36fa1f0c3930532417a041c083071d0f762cb894887b7143472340f583aa0cfc27080f4810b021480043d78172031c2a243afa1221caa1d6c70522710eae483810712350ea64e589cf0cbe2722126c73511f1008e37e85590ab6093401143998a9e05d40bb43918b2a3eb44158486870314346ab436f873626043a689a286d30edc6f343639d3a15fc709835d8ab6049a1adcd950df238821acc2970c2e08c20cfc17520de1f8c3f587fb0f5a41b41df819e86af05d46f28e490fc50d562ee8a82869b1d34570434b8bba0de21a0c333204e40da19ec40d02ad0cde0158021025d0cb61208249005d0c9e7d48b948647155474e431d9b063f2a18bc94b1212041c48e42ff8742)) (q (ReplayFast.packedGroup 6 0xd40198002835b0b340d64215842a3c1487c461389462b8a1c8c6670a420fbc1c8457f8c4a0c6c44f450b8a6e384a0aac40b0a161fe438680311ea605522afc11b0ec9142e205850a816302c435744b984660ae2249d015014a14ec2fa441585e21d0a1eec6011c590e962cb855e816302c463f43118a9643aa0dbc70309a1058e5358a5514ba06dc53e40b186961d2405841558a6e31ac80a81630bae055427342e581ce0252123c6a318a61034105853700d23b4c830849282731f3c3ae4119874a04e41a340b1990a0464387804b01621d144f08a6b12fe1c847eb8eba81630de42e487af01620464387804b0e4e091c17283110e8a1b3c6aa84410bae27844bf8a5d14fa167404684a30e56229c7ea883318ae393c26543118d4610546ca89e90c250b963d7811906f202c412385c90e061c9c352824b06b61d1436784411bb6175c4bf8a5d14fa178c2ce8a3f097205d425181311cc1091e2e484111ce63a74088862f0ab21db20aacf9f0925047e53782e48163321408f8119048e27744be8a6702aa041c3f5884f0161091e08f874513c217ec53583dd14e505564ee897d1d76299a08fc3790e8a1724387804b023e1d8c2bf854707ca055454485fb00f1055618589e0823f03fc0aa8a890bf61b841f2811e82ab21dc3f68c5713c1047e07f85c90aee151c69189e082331ebc1b2804b0f5e0de408c8669048e1c3c0aa811f0e56229c37186a31b7a0c442eb88491faa1c3c53788990bee18043a982d107ca1d143188cbf13c11d4e4ed8a7906521c961198dcc8dc70de43d78119048e012c33481550e1e047c39588a71092175c08f872714de1d142b5844107de29720aac6690e1e055439080ff114e3f544248c5715362762334c875048f091c2c1c39504b904663d783650f5e0de433481190ac60804387804b02aa047c39588a710de21242c18d8b0a5a346c3bd45838ac61c946718582823303fc08c870f00961c8437188a68e431cac2cb87948dc73f5462b890c8cd31ebc1b2804b0f5e0de43a9870f02aa1c8437186690b3a14b2334c70f0ea60554390872b114e21bc7ea866908d60f94370877b8b4e2772390c2011b161d9408f8d630e411d9610085cd0736071c04f8d8b11fe341423547218e42299a0aac5cd04020c4c75b81c1037a31ac2fa81e70f1e00740aa4753823621d2123c5cd040223fc08d81c7038211ac75b841b082a05ac2c68247008d1c965338a7114a637f452d472194b2331c527470d8b9200c474d87f9081614dc2ac840f0bea201c7c384e68dc727644d68c7d14e1100e201893a86230c2c18846cf8e4e1d141aa8a728d77235c301800e8d5f1d243a28a1887570eac4a4467189a22a0a188c31113a919a653389ab1a32275a285c5371d3a0c1c66e42098a16082201dc45d0075101e2e688f884eb182c20340b7816e1a52044c0650111031606282748caf00fc73443df806e01c207bc01f01ed08261ef820882632aec098403b890600ea068c6a101a1179e3b2896a8bb7142c2ed45a78e921d1454481531aa9166e3a286e28ae31e042d0859b131915b67f3852580ae109221dc5bd038110de37f8fe70ae6361a209c59d1255100e2d1894886c717d403342e78766032a172c43714c102c65388a9b14cd012e3a2804a80eb1c6c555404b86f2177439487491a2202c43928c6f00ea08042e68c6b0bea145452e8a9114e6175c53e804b05ce0f942148e4c84532a243308a8c8307169c4b241158f7a1c9c1b540758e8a1b8c3a2818306f2344408a80b105ca1724209879b06c615542058403061614946ff82290ae2315c3f1885700ea169c21d4525816234e42ee83a683070de405881150f7a0b942e484130f360d8c20584030ada060c6ff82291a2214922b8c0ff0ec625944b6893f12b2151c2fd845a8adb045405883790f360b942e4841306c6102c6888ea50bae149208ac7450ada0454483456d955a04541bc85710e52177475d87eb109e175c2b6411581620b947098571155a1b3c18583e5022915c63de874914310f762cb854918d10bae1ee895485cb02c417583790f360bac172837885d71d143a48a6b13c20bac2ee87290e9215c44bf8ebb020e1fac4278a9b1f96175c57b45718f7a2862175c7bd0e4e1d1c3948c99145a27f44cc8ebb020e1fac4278fcb15362c242f282ea8aab1ef45188661146908a62ab899d1cf203b411442e581620b942eb85370e8a1ef42ee822f0a490b962e485dd0bc616bc3648de705de0b9432b86f91dce3a72292c7bd0e92297454489e11522286453e8a730bf60c2c2a7845b894605ba1bbcae70b2e2c02191c4871f29009e3938749004d0c5620584ee85cb195c32a8ee719490a9e3108ed084ff007c1208e2880eb1c1438e85551ce215f403a412595f60492117c70b045d093e6558eb3092d060e390844f0aaa060c738422f8e1a1c3c51141158e52045210fc77b05ad0456083857081631ff433486710ea61ff4058800d0fa102c639480b106f214943de87270fa209fc08a821f00460daa10fc6070b92093447f8af91b9a08bc37a85fd043e371208ac5250fa21e741bc85c90ce21d246aa8a9114ba25fc2f085d70f2e023425b8a7d1902128c6af40b18a4a0de4338866f0f7a1c9c35d80b105ca0dac12688ff15f2156c35740b18c0e093c0588dcd0836102439b85e7062a) (q (ReplayFast.packedGroup 6 0x38ca1d2c3e504f90dee1b2859a86371a7c41e87f084530904307409b86ca02c4393861b013619ac33087490b362a0c54680af045208e46aa409b8d5e166c185809b01621a7c33c8727074a1eec3a287491506172c18d8705075a376c6aa8239027e2a3468b8f3506f6382a1d2c6af0b360c2c38780b101361c9c3dd87450e922a0c2eb8a7d063622b41d6854f073a20b454685f9028201e43f683e518ae03fc5a3431b8e4e2a0c3a4874514d60c6c36f43478a6e172c2058e9d04fa17d4183901509cd09564fc813713e1026e30d8365013504de1f98868813710ac3a4809b0cd6005c11981370453012c50c82291a161f3429387e304aa0e7c34d4137813619ac4f0409b8f7624343938a83002e08cc3a280b10d5e34441858d0b027e026c3f48a8d10e616a405785270bba18a44d8839f14e60fdc1f58cdb068a0d1c09b8094802f01d400b86be86970fd42b740178f7a005a18dc5dd0f9d09ae2d68f6c815f146c405401786f210ac057836501621d24357874513c21c3c29385dd0bae0e7c5398a7d0a9e005c39487cd130e095421489e50fee161a00bc7450e9202c42ee8a730e360d944f086af0e1e0e9457985c9002e35543e581530a32229c39587af0f46053200bc0b1002e20b2057c42b00ea1ff4057874910b102be1b2870b0bf21d2435787bb0e8a278418580af15e622b42eb8a7d0a9e1ba403c87ed07ca12aa057cebb18b202ba130c7bd0cc9090e03f80d981b21502118c71b0aa1082637c8208831715640c542038b9a10ea0dbc71f0d6d02fe02780be831f09dc1af40d18472174200bc29901a202d43ff801d004213ec00b86fb031e394200bc01707fa12ca0c9cc591b75058e4c28ce081671d141d54075816600343ee80b300ea104439186070e0609a46fa87a111b20ffa0a6c7270e921b3c2ce844080eb0d2c3ee80b30e46181c31a833910ba1c9c0b1845d1bea373439a82690d6201d432c8ee709160a147b883631d523b140a68ce482c70d2c3ee80b30e46217420182691bea1e842f2816282a30e5455f414587361a940db411f8e061a744dd40b386f2054431785dd0f9e22442ee87dd0bc60d9442e8703016622940c981450bae047a0c9c0b3114a17742f185d70106047e3a28c7f0e9234443e0811f13c20f74546415182a21f74448824304c2173438f85e10bae017438185e30bba048c0a28809083610242fe831b005218341188437076e064c135820309c21622130c5cd00ba1c7c38185e30bba048c0a2880908d615dc09086fd04c21632091c12304b9090e42e85dd0bae090a35ac3190d6a0e222bfc5050be90d2e1b087dc82a30de43d787dd0696175c2f1836501061d1463f87491a221f043678a5d13c22a3453e830d0a9e180422d41458e3e0c641d88d470f3e1d640a840838e3e0c641d88d470f3e1a1c0a282ed01050d2e3ee871f06960d94381872702ae182420d840906361bfc3b0858d102a0a5c3d8434b86960d9442e87cf0e8a1eec3a48a6b0dbe2782121c24302c50ffe20d84090afd03be07783fe84c309846f04411882237d236fc1070dbe311c395404380861caa43ac1071c7e3aea417c3e50a2a1332255c5c90956315a05bc393053202da1cbc82f072d02d60688053016921be2eb837890d7078c06547d58e4e1d243a284410b4629aa3d8ca830d3a18243818ea10bae0e743d882a10b1a1f5437f468b8d1635d2201c745080521a62d182d090bb22440254843958e02344df42a3835e233415180c91aad183e14b80b68aa3183c2a8884282c702cc45388490e921d140b145398a721262421c60f10861bfa1dbc71f02a2032c1db879e90b31d145464843887e31da402cd551009063e56c818e907f297c54984a314fd20f636286c3019520de67290291ac920ce143849d0aa520b640580b09057209451e48298b5e17d2413ccb915d120963a68a1a9047208c5138711146d208e389871516092086587899f03de2a2a40ec99b1322164c4cb481b8522012a405c6bd1e6e382c14a880a81fb03f432a44e98bde3dea167ca410e9a292a0ddc4e9059e1d0a060c0c1037518be208862e84b30fc412c47658eca2b4a26bc6990d261b1426b48158f620f4c2a9480f8ec62a0a406c9bf158e02344c8441584de060420a43679b5a321a1b2cc8506ce0d946c7480b8bc60ee2404cf591fca1d0a403c3b90d0d14261518fb30a111a5e2e68a828c2b1a5434b8615096520164e7874d13651ffe068804f01691ff63a482288fbb224405847d58e7a3a6434947d1892e06b42964011802213923e7c7450e9229ac2cb8a7280f70fd403d47c18e8a1f023e5c71b0d7a183c32a86bd0e3603f43a14665946219945174229845219ac3328a86804f177401347b98d3e3d423cec2730f991e6e1fa8c6d015d1e5e02b804f04210bae175896e8f2b0324137478f921e17cc3f945758b2a2642222c7391e85053e0a785748887110c6be878f1e3a119c78944438886111478d84691e211e3e23984611e550fc61f8878f15d1051e0a38af48f1f0fbc1f98ace87e30fc41f98ac6842314dc34f82108f03197c4b744558cfa11523bdc44914011db606585af089a12623b2c3f515e915d63e58ae6859b272433689ce835b2164166857503591d7601584228ea7173c276472189fe1a52386c05708451b8e32784e28cd3273c3a589c68c4b) (ReplayFast.packedGroup 6 0x260a333c6010616199a2f6c71706ca24f438b871f104a1a0c2eb87170e3a245c38d81330e120c2c2f68a0b0c02199e41c874d110e20fc64b45ed8e2e1c742f687170e3604cc33386ad1415199e341871b0e3a09d418585d70e2e245c09987090882199c219874d10f6180454946b18e2e1a6e5798e74853f20f4065875b052a0a7a2a4c549160d1a2e2fc860116351a0e38b8a82853b0a74390427f818e0c6a10fc21f04fe2e5a335c10715d5182e73e88f28b4f073c32687b50c15169645385a70b3514ae70086b4869b16941a640ef8e0603ba1dbc3b70a5519961db8d928cc30edc742426d876e09b2317c3b71161182e1db87848ba70edc81a45b5876e1d5a299c3b71fbd14061db8fe0856b0e6c35085cd0bae134461982b50dda1404257c5e1095d08c679a872f04610eb611c8c5d1a150a8e151833d1cfa2c3219ec74914f9082e19e85b500ea182c7c3820a856b02ec05e85328083010415a42a39cfa1d143a68a7e848b091434e86090522135c23f82a2866b09141d642b1866a0ac41598bde866b2edc1578bb881d303a419a89108b6b102403a45558a0a21aa29dc85707d111664f68973011a26921dbc3b70e921162277c365092511661db874511bd0ede73e88e50e9a2412190ce5105320c841c583b5070102862e9869f18e213bc05083b688af2ddc5b686d516f907be4c58a5f03de2b2a21ac6a1086907763178742825b0774096444b8f8e1e44273419383263462016c45708b200b43ca414d8e8a124a09ac2050a7637aa041c3650f9e0de43d7814d0b36055439380b101060db412e85d7026a03fc3a2874918fe297453e85b50f7504d613e83e50162012c3938155151e020c1b6825d002e08cc09a86be810717243a88083059d09862aa866b04c10d264d0899e828f051c22583488cbb14244b489610cd604ca2b0cead038505f610b817c879b0f342b046518616147a1b8c03306e119360e790e2859f1f04167415988f60562117c22f1045124e2cd8a0c8233013c24940918e2a046201fc03f012118ce2a58c6115b918be1d883191bae1d9c6dc45b5894605d483787e310ae16d230dc683186d183e61e8c7506e518361d787c08c0726a44d289bf10ea25c22fecb41182e119460645f381361afa1b5c36506d5174619a87888b7f0c2c090459d86321a2a2c5c43913a50a7e14f839c88a705d422945898e761bc41c3438d8e661bc41c64587862e1f92214cd6b085104a60948358802b092c00a433d867a01d22bdc3e51035049e02780ed0356049a2b8c997086626222aec02d0042094a09bc7a7026d1546761803720591516186851e869b0d34532452ba13e32843eb44bb8b5a12ea289c39b0f050e0641e858a812313d4262845f01210a8e1c082a282b300e4039412d8a26032a024c0eb00920564096451b89ce41ac83045098a1223dc4b345098cc21e021e1c3c312dd02463be8090825b0d9409644ff8b5a355a27dcb7b0e7513ae7518c5920cd137e12f84148413165c2d1820889bb16546d144b38e9a2c1a258c5470b82245a257c5c50ca112b64fa874d09572c5c506446b8e9a27d21aec39b06b9114e6f287e310ae1fec6a988331b2d10ee2a581071a4510e64bb810714410d662df8e98858f14143aa4137826e281210cd08b215102de12d89a4816b039432640158d4a182426f829902ae02dc00a80b4841329443a68aa880d30bbc03441b38bc2178c1b480ca80d71724382840b0ff214dc10c815500621dfc10886fd081e1e5c66e81b3073a033c3c582c70b1a08240358358831f1bcc37d818e886f15c440e442b8bbe0e3a10ac635042910a60e381c301da3b5220dc5091e691046110836504a510263518b8c88071f1c5a48a1709c90ffe08d858304021fca18ac53706290ee605d80b90771088e2958222821b143c08643fd803a1d721fbc029003a094a1f5cac90b2a2a621aec70306b9020e2f185d701050f7635f8ae4875b1724319858d081215da1d5c5c9105109d6105840d04ea0a442eb8f8681af221c06b435b83160d6c3c68d9486bb174c89b42978c0613aa12dc9bf020e25c212ac6bd0ab908a666188d4837308e42bd4137941a197c50441218b2a383a08bc7c704b613b2051c3190762367a008c5cf00221d4a034c0c905e6114c32e40278ff20d74018400f86f202c434f809b004e0e6c090809b004e045c1bc80b10452003c29b8402801f0d9446b800f095a01a40fe83ac80d3028c1cd85d31b160eac0e14027804e053408b4027813602c434f802706f2102c018806903720632013c13706f2009c08b413786f202c434f809b026e08a4382811b168e160c3c74229822e0de409b85370fa904de1bc809b04020862090c705031604842f988d7001e361425885fd0482185c307412183160e6c6c58121022617f419682970a89045e1b2872706d6026c09b80a307360de405885d30402045c6c581c301da13fc1148537015e0952114c39b0d3e235c00786bb096208a21d6c5bd0cb60a54644425588720eb209bc72706ca04dc1b5415384a608848a3413790de0de404d812307ba14b433783650e8a344439588a7109209540a9813687bb0de404d820118d50ede257802e857b421c15e43ad875a0a0414184dc875b028c1558195106d04de4e18137137904860908e32875703b453d41a9967e06a45ae4117822e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c59d87030e0205fc6998b371662188433e8b1a812b030408f87310dda1bac39782b5052e100c04a82770ca90256060852d012a11f415a811f0e5e1f1c3988297022e05fc27287910056092430e85030cb61bc41608ad902760b2c125870500421c1c09783c5080618d4399864f17b613ec5d182e517d1025615a80c1023e1cbc3e38731052e045c0bf84e50f2200ac124861d0a06196c37882c115b204ec165824b0e0a0084383812f078a100c31a830317c62dc45ce864f01ce02545e84249856a030408f872f0f8e1cc414b811702fe1394045824886070ad40608731023e1cbc14b811702fe1f1c60387030dda1c043498c0f060634cc606845517c50c0e15a80c10e62047c397829708061bb43758654852f1c0c38280c1083a0a5a15ac0c10a5a0ad460b82dd88de30a215ac0c10a5a12142388c14853f11e459f42498182047c1248ee7052f14b4146c25b04ff12142b3425b981611f4614424b807200dc5de4249850603042968245121e17f4124837d167109262318471166d09165af8b5708e22c8a104c0c10e061bb437587010411090e609846f1845088e23e84751679082e2398b3e81ef14b439887030e0a1cbc6128b4108be303420e83fd01ee013414b42098cb20012092c125104d077617581bb8e8a363a060c0c103671c1438081a58032363a0c3c197174505765a0888b16bd030608f807f02ba03042d940c98106012c61440c1818e02f406485350eda03020aec5b31e9a1cc40ae83030d09057637581ba829b08e433141398e061c0452483a1151504861418b40823f17742d940e18e0a0062068cc25168214b43d9912f08ee303204fcb2f167219045a1409d8762178c38f81dc80f70acc17d4075863e129202ec299072a1a8403a82dd07c20c14124805c80eb0e5404c809f00bb0c840c381850701006639380191505010e2d1834c80331ef403d80190162177403a86c300f6006402185cd0162144c057805d0e4e02742968eb1182e0dac068841d181a110c23282431681034600781391851027605880750d8a191a03ac5cd0a261bb46d385e30569010e2e680b1015e0174393800506d61a842e685d704021e8c63580c90d8a0a5430a40198e8a00642eb833c803317743de80b10bae00b41b2809d0e8a34442cd8af300ea0064381869d008608cc1118245034a106c12d40439a22175c1058157034a0f94021401995e61ef400c86be80eb0d942cd87bd01621f2c03a87bd01621f2c1b2859b1a22175c42e8233048a069412d409d8f7a2bcc04e874500330d942cd8719001e1d246aa86af14ba346455a8018813b01ec3de80b1023e1afa03dc37b0f7a177457985d700f501062f083690d4e178c2eb81b30bde027465184e8805b00b4020871706ca0cc2020c3650e2e0534016c1210d621a0c2eb871b0e3a1c2437986eb005a01043dc80d101c20574104824b04b608cc42e815707ca1cac453884905a21d1419e425b8f861832125c6f308fd08261048c6b081a1024857821081a31bac3418041005a1ac42eb871f0e3a0344501809b0496165c3a48a77142a19ac4be424b81361002020c041005a0484341871f0dd6092c26c85f284970104068c02d0e3e1c6c03ac6bf0e8a1d246aa86af01a22a32020c02d02421ac434185d70e3e1c7438486eb0d3a01d411980e11376092c3a287c1008226bc2b5857b075d092e016871d0f9d038601686830d62175c38f871d00f71eec3a287490f9e1abc0838aeb14f9010642887ed1a161aba016c121005a224438b86830bae01ec090802d0d3a1c7448b86b106ca1c7c375823304960384148824507ca20544dd828704fe12ac21c825b13ea0c2c020427f8f3215ba070c683005a01ec38b824b0466175c090869d0e3a245c38d81330d620d9438f86f30dd60a4465483e509ae26ec193805104fe041c001860301c202341f5427f932e268c4c585710722262203dc02d0de611fc03d427587ca0a4203dc73d0e3a1c5c645802d0242233424e86830e2e1c6c09986b10bae01ec26e844080f7215442f83e9051900b62df87170e3604cc358871f0e3a01ec2968005086609d412c841d1f5a3c4c42684e3005a21cc7918eb51b4a18fc1ee42758b7e1c5c38d813300f614b400281210d621a0c38e85cb0d3e100c22d407b8e2e1c7c41586b10d06175c15187170e3a245c38d813302421c7c38486f30dd60d9403d87b90a6e363c2f18445080e09fc14f407b861628ec21e85f900f60fd432f863304ea136425545bf8e2e1c74645445b8b2a38321eeca330b7e2c0a090c71f0162048434185d70e2e1c7448b871b0d620d94384845b127a0f7405881330d16175c32f85ed061601e41f283f507e614b435a866715a11ad6058850b1b1d17b6058882488b71c5c38f80b10e3604cc090868b0d06175c38e89170d621c24375845b09de17b43538f5106de041c6918a3c8bdb1c5c38e871b0e3e1a0c2eb80b1122e048427781330d1609d222dc71706ca124c341871f01621c5c2eb871b02660484345871d122e1c245908a3d161a2b4c185845a84eb2c7451e8b071c82273a090c6830bae0d9438b871f0e361c7438486f30266245c2f68b21092628f458686010616347c3f1812115a6128c79289cf1a1637dc41841218e2e1a0c38e8b0706ca124c358871b02661c7c51e830b0de609d4296812107ca) (ReplayFast.packedGroup 6 0xb6c157866880ef02545fb8059022e305c0908c1f09f2019438187330e0a1cbc38385370be23ae410f8bb3032a169a02ac2dd0a59004e5768c1880171c1400c81b306c2002c1cf801301fe04bc39886f10e661c04382872f092e01543058a21074229144dc858901da0e2202ac12f011e125c28181b306c209cc005839f002603fc39886f10e661c04397805500ee04cc04b858907120614076c6eb0e86188c4ca816a81930c2c38987010bf2197c58683111a15025e3818701085e197c09c8a3280ef1bb437586550e621ccc36487a503fe034c2aa81c080ab01541b0839f04661cc438186ed0dd61ccc38087050e5e1c1c4fa83490b16198c4b983a10caa342c4bc86ab0fd21624443879d0d921a147128a8080ab1c043828707032a12b2005c273002606cc047812f0016125c02a807702960d8404b858f1a0e00ac6ae4097812e2fea03bc15f0e621bb4375873315fe19541b08eb71c4601dc5fd8c0117562e6c0cb80de80ef3adc22e87310e061c04382870703ca357417981bf07ee20a406982ab0352066c21b405582be1cc438186ed0dd61ccc3808705166e2cac59a8b3f06a207942b4801b028e160432a8eb705e6388c5948829032e10da005c0130366023c00580ff17a22f3c02a814b0ad22f6202ac6ed0dd60152005c0130366023c097845d00162cd45fd90a90ed2401403b814b012f15a4600407781fe1bb437586350caa40f45f0816b05da0374096400b802603fc0d986ed0dd6002c02ac0970ca9002e00981b3011e04bc0a580ff0dda1c04397849702d6140c06e800b0baa1a5402581330c7630ac2b48c0e802706cc047812f08ba09cc00980dd02ca057c24b8b2516d22d8c28190a9057e1da45b79005001617545be814316d5004e380808f0e0603b4139814b0e0e04dc0d9812f08ba08cc09e849700ee163c2c0844700aa2cd45d58bcf18022fec5c490a9112a15940e68343047e1da41858cd5002640143f190f90c6e205a02ac70304e605ac02a83610e0e025437887330e0a03d42e888fb01c60fdc1c481d10556043c0a48187170e2e2c5bf83bb0191061e3808703067e0bdc1308a330cbe10ba0a4c23f1705043e04a81dc81eb06540878187005e2cbc593821301e901de38182730e0e117404a87051a0e00ac2ae82ab0292056c19b819500ee061c0eecb33165e2cac1078b26830f02540c38b87057e2f320c3d0a90ede1ed43268b7f057e2e9a03bcb3517562fec5c480391c6a1d3c03b41498626079c2a6413d811e03b40d9812f0e8207a408f87010e060d841178707026e08cc39886ed0e661c1439784971a0e3b4c015855d0d2615342e8804b02661a2c09e82c50ac104f638080950e621ccc382872f05b606ac258838d065e1f8c71682ce81db06cc047812f012a1bb43758249089209cc32a813d02b603b45998b87179a0afc3a08bea81db06cc097808f04921124139813d02ca056c37686eb0caa18d40768b3f0e822cac5978b27012a1bac37887010e0a0d7c59a8a6d067e0bdc3058597143503b60d9812f08ba023c124844904e604f40b2815b00aa1bb437586550c6a1bc485487690ede1dc480287b50fbe05240c381dd04420bb401780ed0e820cea0d4cbb103522d740cc8ba083bb0254399872f05b62f2c5c280d3057e16e45f04187855640f417d83c1174d05260b2815b00aa117438187050e0e0fdc12985d10426065487c8b83174e07340a4874f043104f637686eb0caa18d43978b2516e22da485087690ed640143bb903d21f22dac10982ed027a083440082a4827b0aac1628003072e1fd425e83db16e9032677490a0811f04bc22e80950e621c0c39987050e5e09642638b4117ee00e406484fb00e61da43b587710eee1f7c04780e9055640ac6cd408fa026061c04a8bf702b62e4c1398bdb02ca2ecc44a8339057e300c0e6805f0e0a077409e821d01c62e8c2e881ab1d5a06545af808f17d107762c08ed3183e1d046978c2c830f056c5c9827317b60afc60186ed0dd61d0432a40c9825e09645a084c7007230a422e87310e061bb437587010e0a1cbc3838569003601cc2c08769200a03242ae82731a0e2f6c32a860b0c6a40f487c8be90426004c10688c50cf62d7c2768749108503260ee812f08ba09645a084c7007230a4039876f10b61dac40c8777003616042b485030dda1cbc15581871a0e3b4c1e28c1f07f21fd425e8b5f01a60b142a186990bd203242d541879852006c2c084c70ad203fc5a0803908ba18d422482710cf606540c388cf02d5061e04a8bf70412057c75b8187176509c6071832c83bb30a400d85810e021c140ee4259892e04ba124c6ed0dd6380a104c15f0e0a0ce41a983510182182c5e783bb174d04be296812f051a2d02097c12f0a5a04ee23e829e825f14b459b827f18150486381870507a6133c21241178e061c14244908481833e3c039409f8dd6105204ac0c1023e0254141852d022e048404f851101860a7c59b41218242082408b4121822e027c04a80c10a5a047c37182790585045e04a8120813f09dc14180e1022e0254060811f0e621c043978133025e100c04f41178dda1bac32a81171a5904be04a80c10e061c04382813a822f1cbc376811f01821f1c34980950e621c0c380870504f209c45a18b41165a012c09781170277107412c8b36825f012c04a811f0182)) (q (ReplayFast.packedGroup 6 0x5c01e807708ba1c043828707101a116406e8b8116ce223c00d80b70956041c5d2859305f207e206ec6790e061bac38087050e0e154415980b7075235dc5b540c38e5e025439982df0e021c143838bc117e22d645ba82b3016d029e04a8195013e2f045f88b590a2e421c883409f8e621c0c399870507a6048429280a6812f002c03b8489007a015c39887030e661c1404b8b3b07a6135426781210a4a027c053c48f0c0a071a02bc6ed0dd60bc43298056812f025c04a8b3300ee122428280a701a607ec48785430196065415585e90b7a2cac0fa81e91669029e04b8aef00ee122459c800b165a0254599803d08ba1ccc38087050e5e0b7c59182b3013e0654883877920663b9473786350b0209bc1b083e2813f2cb404a8b3316460acc397873305be1c0c3828c830e021c1c5ca8017016e2c9204bc07709122ce41e584f90a0a002c5968095166600f422e8009097a136c59183330ef21dd481988131d823b942538b430c6a19e417886ca80ef002400580950e061bb4380872f0a5a0014142809f097a04ec05384cf09b6025c349864f048a01dc16140a7966e1214605409f8012002c04a87010e060a14002852d0dda1c14397841d035a140c327854101a6025c34983d91d3e1f1a04bc72f012a1ccc16f87030e02012c218806d059901de04a8471072e2fbc1598bbe80e32cb43108b3680db02541588b5116960ab45a7405784be099404f405585e2002400580950e061bb437887330e021c1439786cb06c200643df813305ae0e1c34c83a900ee0aa41588b52807b002c015c095050900262828c29168200f4004800b0056015422e809517ee2f1c24b8c17006e01cc3b4876b103e40143bb8ee51ae2307c5ed8eb300ae03d202ac02b168200f422e8009001602542448bf7178e011403987690ed640143bb8d7117b6015c5f485510cf20b5402a8c2d0cfa307a02bc2ef178e02545fb87330e5e089c16380dd01a62ecc16f8b5f1d56441c0cc8ba280ab02545fb824f15b612f41998b5e80572d0401e845d0012002c04a87310e661cbc31a80550912131c02280730ed61dbc40c87b500ae3b4c88e8c1f00420f1401584fb0ad20fe425e84c316be034c0538e8d03c2171416b402b8056307c39887050e0e1bbc19b81950cae2d7c5da81ab17662e8c2e081cb03e607a47024057807a11740058055091201145a080730ed61edc3b4901320b218d400485810e621ccc397801b09f62f1c04a8bf7073e0d3c14287bf03021f245f4821317260ab4145821d1a3a08ea02ac03d001618d40048497178e02545fb845d0e661cbc1a782850f7e060416b8be915de243c15684bd02b900f60058b41178e30a402b80c28013002c5e38b4100e2305c01b805500e200f422e86350dda1bac04b8c030cb234b400482f100e603743b4881f00da3b9460f409780e2125c01e406588ba01ca01ec071001614b404b8c290a5a0254381870501862ccc59a8b3900ca118459b841d099e136c25e8b3b164613e401e82b31166073c4918b2a818714b404a87030e0a11ec2378c0517de107426d84bd16ae0acc1cb4097965a2efc2378bc480e301540058070808714b43828043020501c604a8b4117ee2f1c6018c29006e015c22e8489098e01cc3b787710f6a1f7c038828501da099c2dd8bb280e32f1c01b809517ee117403987710fbe1dbc42d87b50ed61ddc60187310e661cbc2f48537012e13ec2b485ab002e0654038910701be2ecc5af81a71745025e07f85f1006e02545fb8c03012e2eca02bc5030e621ccc397852d04fe030c08b858100ae006c27d40f597d219e42a840bf857a0cca03dcb230aa22d3a02ac5050016025402a8045181a2d045fb8bc700f6037449185f10a86117425e80730ed61ddc40c833316be0aa460f83c907f21cc4399872f0e0e30a42b484fb02ca02fa03dc0951682002c5e38055181a01145d980f50ee21f7c03d828481eb01cc0ac825a80f702545fb8c0307761bc439987a9226a01ec5f482ab16be0ba446380d30aaa0e22076c7030e021c1438381cf077644d403881f70c1606542d0808f1041025e38187010e0a073c1dd807103ee182c03d81950bd2168404b882103de159430f879a81572f1459f8c01182a2ec40e780730cc21dc427e84f90fbe30ac60e87a90f262f9a04bcbfb16aa01c489a8195055602aa022c24b166e0114596408f8472278a02acf69001602545a08bf7178e300c60b80370012248c2dd85f108ba1e1c03984bd09b61dac5af8777066500265a08037012a2fdc39887030e661c143978bb3039e015427c8c1f09aa0f4c2678b5f0a4a002427d4055812e2d02005c0950e061bb4375872f0e0e002c02c8117024209cc32c805502a61a641558295011e305c60f8bf700ca13e40768c030b762ecc0e783bb0a0103b600582730dd61bb402c81170cb2038438081330e82004a04bc2dd0cc1023e3818701000a1ae454140558016016408b82730e021bac376865901c204cc00985070e061bc439986cb05e6377402a80970c7a023c5fe4097801609cc37586ed00b2045c32c87030e020154070813300261bc439985070d9637741798bcf011f197403bc361012d015600582730dd61bb402c81170cb21c0407081330026141c36582f30de21ccc6ee82ed017602543978c1716822fdc6018be900aa01dc2a184db16be) (q (ReplayFast.packedGroup 6 0x1efc1a7836106a6197404a800900be2fdc5e38c03172600dc0ea826d185a1e4c0688c1f08ba13cc330400f84e6025400480070e661cbc16b804517ee2f1c5f4800f08ba1ecc0688e8f185a05ec60f400f812a001c399872f04e60b5c0228bf717d2002c5e380370a2e15443b486791b36416436a800f185a099477b40458e061c0407083a8801f02543758bf7178e2fa4761800f02fa19e4616836d05e21924403403d8e061c04383808f1515002e1398007168203843808703012a2ccc0048b3d0db62c744808707026e1ccc3978b2d00e228ac11c82df05ae13543df8b3b069e0d4c2798b35164e0754299400780162d0404a8009000e00f400586350e661cbc6128061185a193c60b87b300aa09cc02240618dda1bac35580650ca5001e01e800b00120184003864f184a30b4032c06504e62f1a032c6d50e061c14007845d08ee303420e817f097a0d045af400f806e1c0438386d509261c0c6cd807304721dcc58e88450e8e1062003c09500120184131803d001618d43818707184a305c69687b300aa13d435583e51d5e323c5e3803700e61da43b5881f0f6e3b9460f84d5001e2fa40038551084e08f2030c00b168101563d98053892a14b2022c2df178e135401b8073183e437c860403d801602545fb400b84e6011404a800b166600245f984830c6a2ee4170877104d221fc01e4045812a002c00486d717e5003e3478430801718d4004800b001e1b4436d8c270c9e002460984710a5a125404a87030e661cbc1398017006e145c45a876b18361ddc28683d309aa2d6c16f8333220e12f40ca842100f63752007c63500160024007826900431174010803d8cee19cc383809b06f2101c08a402191021dcc854401784e62f0a007c7030e0a14b411184710906304c6049085083a05fc02c84bd16b60d045e1400b80121c0c3828b3d0db6002c296822308d22cdc59c841d02fe421425e8b2300b20d04596400b80122cf436d8b3f00121cc43808705093237e422682eb07ce103c7a682670195002604a87030e021c14005800900ee014c24b800f16662cfc0388285002e3a542278b430da20ddc58e401780160254004807700a6125c0078b3300e20a1428187030e02038458e86d116860bc43a086b900aa1972007c00900ee014c24b800b008a02540078bf517722fb431080650ee221fc1428017023e02545dc86210a06117438187330e021c143978ed3223a04945f880210a6e14f46d58b5100c20b5c0544017892e117438186ed0e021c1439786351d2a112422782670cea04942d7804b0a6e1a4c2ec8e98801f002c04a8285007a01dc22e800b00a6011400480730ee221fc24b87030dda1c04382872f012e18d474a844f001e1b445e48c0f0c4219d4092804b0d8214dc34a8693002e3db417482010d8d003e227863508ba1bb4382872f0cee19cc7a3826704d2012c00785af0d2617647b6409780ee11740058053008a002438187010e0a1c1c09b80e1012e1b4458e8d9b04722ef477f8764812f002407087010e0601dc02984970016025c02b87010e062c7404a86ed0e661c14397870705ae273c515806d177a2f243b282d509a61a6204bc6d900110186380870300af1efc1b0865c807b01dc22e800b00a6011400480730ee221fc3ef8497178a302c3108057183a00f403080970da230ac16a87930cf215445f340978e061c0458e8f550f7a1efc5f3406188ba18d474a86730da230aa02bc00b178a00240298c0b0c4201dc22e804500e61dac40c84970a0602546d583c916ba0fec06984bd0a861ae414282e905e20bbc5f38c2b04563002029c07708ba00240058095091200f402b8053178a2cfc5fa8c15006e01cc3b4881f012e30741e588b500c218d42dd8c2b0e8202aa04bc09517ea2f1438187330e0a1cbc1e984d5099e3acc04f852505be2d7403dc01701b9014e03b8489012e014c03d8aef014e1ccc00580c3001201dc24481fb01a601ec5778053012e00f402b80db006e02fc06f85050aaa080c2a140df832a034c0d88bad07be0b1c5fe40db832a034c02f848900ae2efc27c80bf006a2d9c0d88ba50b4e0b1c5dd40c380f62bbc02980970016002403b8489007a015c05380c3177e2d2c01980be81871cbc04a873305be1c0c3828c8315de015c22e87010e0e00dc039876b0eee02fc5ab82b3220e06545ca8017016e2dca05fc7030e0222d431a826f06c21422053c00b001200f402b807708ba02545f78bb9006e036c45a85850c6a2e1c1a9826e80f7014c04b800b001201dc244803d00ae117404a87030e021c1425e85370a62136c29c81c900f62fbc5dc803701b622d42c083e70cbe049203dc07b177e2d2c27c80330cc101ee01b80730ed21dac409877706662d5c45a84f9079618d431c84a71c762d82029c09700ee1174005809500a612f426784db17822fc405f8b5880a7025c005800900ee122401e805708ba1c0c382807b01a607ec26a8053032a30445e08425006e01cc1e287690ede207c3da80611842141c2a180cb0bd216f40e481f3175d01ee38187051906025c0058077091200f402b845d012a1ccc380872f0e0e0b7c0538b95002e030c759807b17722d445b6880d08b2053405b407b8cf2189400580170e5e025439982df007a01dc22e86eb0e021c1438380df1696161c03d83611aee1efa06fc0090016) (ReplayFast.packedGroup 6 0x7041b080e1012a00cc5b38b6d16ca00f415683bb16d63ab45b74033806e000401581670e621ccc001906103820d8429680e10e021c1401c803d0066001c73a4033812a2fd401982ad1d5a2f9a01cc52d178a2f1c00d85951269000e000802b02ce058401b852d01c21cc439987010e0a071c01c806d000600ec5d28b4b178a06742ba801a80771ccc000802b02ce00dc39881c701c2015c0b080390a5a1c04382870704720d844f9897313c6066c75680070065000e04a8b6716da0acc00140398a5a000438186eb0e021c1438386ef139226fc05b83f316f22dc42ca804d210a16444e0402b806e14b40708001012a1cc438187330e021c143978707050235ac21482df062e00ac2c38b6716da0acc16684fa806f14b4070800100de025439887030dda1ccc38087050e5e1c1c06a816905023e340408d6b003e013416f8037122a0c5c036875f05da0a9434781d704ae13b4346861907e2001407b8c04806f1cbc04a873305be1cc4381870109f62d9c5b68b710006188415989c8806702546008bf507762ec2015c0010e0a1c1c0b3812a80431c0c382859e802f01fc000400b80021c0c382851c80131c0438285990b02006a003c59500350006000874d001600ec0b280090e021c14383860b000e2ddc6118055006e27d42038a848017000438081ba800f002c36e8001808a002c0048007002e0004015803306c2008438080358d5e28f2010d0a90ee21f7c180874921521dc43ef82fd05560d843808707092614b4381870515ea2c745158d19007e1f8c01086370192347c2f2854880672f5c5d38035007200cc5e88b4d09aa42a45ec8bd50ee617ac2798206806b01cc3b887730fbe211484f8bcf0e822f7427b84191d7a07b4330402b812a001c142802b006a0aac0228009000e2f5c00080170a5a1c0c38087050e0e05948548b6917b2126c3b9801b1d7221142c084bd07ce17a42974035800e00ac0008017001601140b28b69006a366a022d1150f7a2492015c001002e002c01582fd1f061f6a015c70101c200ac38187010012005c2968001008a038458e8707092608cc19c8d0b00421fa431b88731c56126a022c705003200fe380870709261c0c58e803f008a01cc0608769075a40142ff90f8808b00d401c8c9a807f1c0c3808b1d0e0e124c2fc83ad005728f41b08924800300ac592800102ca00ee00488e6800300ac5928001166e001c597806300122cf43828707191a04ac0ca803b168613dc02284bd097e131459d8b231d320d6470881b10b5a2ca407180eb18b6021201dc00700761c1437586f10e0200fc59f82eb0b1e1d041af9114807f002459e8007165e018c0058001166e00ec0158b250e0a1c1c0958195167213d401f874116462cd40d883b7165501160158b250076002c0038b2f00122cf400b87030e0a3a0c29482ab108203a482b8b2d193e0ce488a402b8076000459b87010e0a2cfc2b4800f80322bd2000c009167a002c00086db16810006005800f00b200ac591804500122cf400b87030e0a0bf43f088450096090400084bd0982320c3228b3a80031ccc04a872f0056005c0048b3d0016003c5918059008a001c59782fd0fb21ddc3f0884500960b6c74180930e5a13cc0008b43167618d43c9404b8e021c1c38187051d72273c25e87470a5d011638182ab055e1044598402b968200ac0048b3d09aa2cec279800f0016001c59780170e061c1436d8e8305fa12f43ed8bd320660f4459c863d1dc900ee004800b0dba2cf2015c4d5001e0164381872f0e0e0aac0a9802b001e08cc1f28009167a002c38187010e0e2d0436d804b06c2124c5908b1d05a628f2015c009167a002c5a086db0096249200bc007012a0a1422e87030e0a005c0158b3700122cf469e83d11672119c59f402b8012005c1058b3c802f002400b802b0212308a015c009002e117412187030e0a1074004800717ae002c398872f07a205fc69e822516b608545e140178076003e003802a8017002404a8bf31666002c004809517e62ccc007876f0f6a1c043828017008a06540d2809502b605945fa8b87083e2ea2022c01700121c14383812b0e621c040b288bc802f002404a8bf31666005c0228b6d0e0a006402f4045812a2d44007876b0eee06541e7837102f22fb425e85db17e1005e04a8b6d00122fcc599801701c2011402fc7050e0e1c0425587050e0e1c0423540578e061c04382866315d10116004804480ab164c00d4045880e16ca00bc09516da1c0438287071b1e02cc3808d8f012a2db401a800f0ed63fb43b4905300be065400b8b8701ca042c01b809517e900de2cb801a802f02545b6801703be160400d8bf4802f065404a8b6d22122e6477e80e7019e07641e68beb03a62bc43328bdf096a2fe2007d0a9012a002e2408bf4800f001c00480950e061c04383800b17e6309409b80e1002e003c11c8b1d05f22a2a007c0950012001c38187010016309413987330e5e011402b82d68017025400580070e621bc4399872f0e0e09cc00782ab006e1efc4638339069e0d841a9838905b22fdc5e38c0317260acc0ea8b5f024e02d427d4037812a1cc438186eb0e0200dc00280e100aa2ee436d82d906c22a5426f87a31929015607087010e061c1c09b8239163a1d3401e4037812a2fdc5e382ad17d1003e13980950016001c3818701001e)))) (q (q (ReplayFast.packedGroup 6 0x5c02e85fb072a0e2c1c3816d02261bdc0938c8902571d0c3558e5701cd049e1ca83870dee0e2c0c28dd90cb5017602e8038824b273402b4121872a1a9400040718d4e01c2055c16d0155047e016874280a7146c02940ab93fe044a047c1930c52023c0f880aa80971784400804b09e1046e219852c823319b429641178b5a12da08ac5ad0321044e0c482a2821f171c15140a38b860a8a015c0a3005501861ea8060821b1c6c12a410b892604263a68092820720d42a9849d099103de389843a81eb08e483387e90fc6221c3fd830d0c1d01ee186830b00f503b636680de81d71b9c56e862710a21b9466c40378d4e00da074ca830bae0a8c2a583650926037c04a869110ea0b3c1d8803481cf025c3a6809a802f005c21e40e5802e12ca071c0171b1d038600b843881bf005c25540dd802e04ca06dc0171389035600b8a2a81a7005c58b40d1802e1d92067c017085d033600b836e8193005c4b740c5802e27d2061c0171cd5030600b8f80817f005c7ba40b7802e240205ac01711c102ce00b8b068163005c52340ab802e27da054c0171481029e00b8a848143005c54a409f802e287a04ec0171591026e00b8a5e812f005c5694095802e268a049c01713c5023e00b89f2810b005c50d4083802e273a040c017136501fe00b8b1280fb005c525407b802e284203bc0171301016600b89c0804b005c0128dbd087900ae1d88d470bc6175c18c871f1aea01642ce8f4900561a1a01cc017051d00662ab82a2802f006401c87bd002d01ce18c801e807300e435f87c5003100e60398039003210d403b40738f7a02c2038c39b000100e63a4837b1aaa00e411c8745147e0c3409f8a8d0f7a002c058403986f201dc1ca872700e600e42ee807106d501ce03980778f7a026a039c073072a0de43a485cd0c16093401040738ac60062038cabf076206dc218806f8d12351a036c3ef0a5901ae2ca852c80cf0dac38f83190762177429540658a9e3eec3888fbc80c71aa401c40618ae61c3202dc239065d014e02d805280bf178c25740598726031202bc0570e2e22ac02bca730e8a29d202ac5d7054500060008670809f000404e404d80021362025c00102c501260008512808b0004086404380021e0a01fc0010f7100f6000856c807700043bf40398002134201bc0011ea100ce00081b4806300040ed402b80020f1a014c0010459009e00089ba8047000470b401f80021bfa00dc01b0ff21bd4455401b9506008c00d801e80471a9c34f8346803f00c42e78315009e007c1b28026803f007c541802300d50086000873a803f377c00f8395081636c414d80310a6e008c10881130142049c03a401f9506000420585cf006205543dc82110726046200dc00302a9005e00b872706d5005e1bc801700360cd400d8251002d006e3ee80178e92006435f809b0e4e005c08d836a802f0d9429686bf00020de46288a13013619bc05884d90246104c2d2872a80270004501400b8a7e1f2a004c5210a59001e1f9852c8007101430b8029003e1a7c2f18135063620f414e80ca80031bbc39787050e021ccc37587310002000c003800900fe005c2468d2d00160024000801700061234696807f0025005e004800100fe005c00380030e621bb438087050e0e006c0958491004237cc2268f5b06c616f4033402180120004001809500fe005c381870100422fe46078c27185a1b6c4088281163a18845e440218e0a0024000809500fe001c381870100560f0c32e80208057177400b80090e0a000400d849100fe1c1c64683a680370004004807f000602543808705000e006c2c082eb00ce1cc4207807d002e1c0c248850f01963d6c32e8c2d00432fdc36a8c2480370004004801708ba001c00180950e621ccc397801b16fa2dc422b828104f62d9c5b482a709f5005e00080090006122c69680070e621bac39987010e0a1cbc377807f002e002e2c08591003601245be8b7309f6204400540178002002403f8003091634b4009c0070e021c142f3827b00250026003800300021c0c37587010e0a1bbc0048017009a3d9420e8423210a05841f68d2d0b2209ec04180130265005e00180010e061bb4375870100420004004821b0a5a001c00187310dda1bac399872f181a13ec230801b182e160400b8b488013000c00086ed0dd600ac00b80088057000c29680070e061c046968005182e119c61240078006000438186ed0dd61c040038c290043001400bc27b0ca9001e04a8bf5000630ac00087030e0230a43688007182a34b431c813300fe060a003c00118521c14245848d05020064003400b8c7204ca004c00b0a5a000c04a872f0e621c0c3808705000a3a3c6168bf7184a303427286d5029d001e04a87030e022fd45e28c2318161b6c3108b1c80071c040708d8f002e000439887330e5e14b4015816700062de427d846d08f22dcc0058b7080070004010872f012a1ccc00182df05ae03340708007006600242f184b4806724d4614400780560004010872f012a1ccc001836104f60b5c155816702c200dc29680e10e021c14383800717622fd45c88bd9041e30047568efd078227d2010c2810001000e000802b02ce00dc29680e10e061c043828003006627244df83f30042001c1668c2880431cc45b38b7916e2010c01085f4806700dc000802b02ce1cc4399800320c2) (ReplayFast.packedGroup 6 0x21e2d4810302ae0a1c25c404f811a0b3c0ca804f0e6e0ec438f82bb056e08cc11c8287002e35646e681290aa61a1a03ec0e7059e00bc1d8831906aa02343a68057016a3eec79f8c3702da05c40b9849f094200e41c7828700c60ae43e985d30fce0cbc1948105061e16d203ac08d056e1f4c3f3832f0062038a031c2330472018a025c5e9150500be1b2810b009600bc54140498e36178435980cb07661d0a017c0e700560b3c1aa80e30062201404680990e2a153c1858c570fd21f8c3f5883510ae205c3d6884f186e3eec2fb803902da068c0f5802f0d362b741a580a2805f37ac417827d1d3a03c408e85590b1a00bc39b80748063065416780ff020e1a6c3b185e30dea1bf4243803101760ecc02f838e806317243b185e10ab6178c065868500f900ae04582cf006200e40248087005627341b2810b07262a0c073809900aa06342a784a30d4a005c2fd809f0e9a0214185871502dd027e01a87151a45021e02489cd06ca042c1c98031007203fc0438a8301ce01540c684a30d4a005c2fd80990a9e02ac3a6809f006902ae02a854f0726063435280170bf603fc1b2810b0062021404fc30b0e2a2c4414387630bc61bf41914087806200ae0158a828093043c541803100720124352801701ce128c2fd83650bba02ac0618861140e21c4425869b12f603b41a54049806200ac1b2810b072600e4010809f09461a6c2a58049015621844258086801b003406e408795ba0f94622808680930d9406f804901c102ae2ee80c30b61027e04b8049013d022e15583650d420b3c085839301162a0c2f480910041022e3508393031a2a0a043c34b002d01f610285c9139a37ac2bf80d90a99012e01a874d010901262e5804a808f03d401c401f802e03542498cd50069000602a84bd01fe08042e680010072007c251858307fe23fc6d881c10116151c1f2816d099636642db400181fe08042e680270002003c2c188ff0a460702000c2010b9a01240008ad502da17d425e820101fe06f402385cd09c205ac00e81e706aa1532000c39b0d420002024c02700fa173443087e700920d94249906704660354031c891002d007e07f8097001e08042e680390946007c1ca80ab038e218c045883509921454203401f812e00e4251800f0a9603fc03e80e90fc60d9401685dd092602cc186906700c605b432580fb01f227fc00f886310ce21942fb8887100620ec33f8375117200d2031c23309260c3410085cd010e070404180d50e6e0a2400b80d100c503a604b84a30a7502ae0138395007202ac0e040d18e223242014c60b01b601b42b540158d560db400a80390d5a03747058dc90c0e1c6c07e4015897a0154355836d06ca233434e826b021a037425e86ab06da1ab401c88cd0d3a06bc00a8021073a034438f8d47087e00a2068c0d104ba0daa068c11f005a0ee402f40a786da01540058c310071009e013869d0079028e13a801680970d9408580a306ca00b4185804b002e005405380390136182c251854b01ca034406e40e58c022af464b40d18d2e031404d80770e6a3734303800d1a1a03bc089404b81ce028c34d854b06ca1a5c1fa874d0096031401c8add0bf6213c41d85dd00ad029e3a683650d2e1ce404b8095001e124c06f8a830146067c2a582cf009e00d443a83e5014e0fd400b40a78e6a005401c8caf01ba180407b404f8056013a048c04b002a005c34b874d012a003c03f808301a2028c1ab82cf01d20b8a025c365002a005c34b87350136028404880a70b92028c01680c50c16152c1fa834b109a21cc25480eb01ba08e479a853f01020a6402540918e96028200aca830b920244072873506ca182434b802d01de01dc062809b01520054028811388a20202072c09101ca005416740e581721cd41b286090d2e172401680ef00a21d3404b809501a6114404140b986ca042a048c3650216028c2e48697012202e43a680768173028c2e484530d35024604a8453001d01be35586b3107a037454e803880c7373406e4027804e2a0a02ec0b903fa061465b402786ca009c012805d002e00c41ca805500c601bc0728035012e124c05080d51a160c2c3f187ed06aa215c3f780b30122153c38a8e41028217fc06e8527073e16c41a2849f0c5d03960728109004e0e54018802500c601bc02e801701ce044c3a68055010a182c32883f501ba064c35e85e1046231dc08c877b09e1044e01685190b9a01741ca82870d12047c1c285e1024e070c101808b01fe389a037c151076201ba072c031013b048c071402f805e0a8439086990a1a13c204cc0e500ad0096018869f004901760188804808b1d34040403d872a0002018c031007a0e546dc811302da1c7c1d88121002e01742fd812a807b004c541809d0e7e0ed41d98121072a17342f08127024a032c04c8cd703860e0c01e85dd0b9a1cfc41485f5008a3a043e841278bc216f2092c09d02420ecc1da8124813b00c409382930242027408f8a830bc604962f085bd0756157c1b5410f80aa2a0a04ec127050e048400b805d0bf60d9408586ab0d022214087816d022604941aa809d02ee1d342a780b2813b027c718809c821f048400b805d0bf6049c14386ab0d0222143f3836502160e541c48309025a043c01082c906560712096c5fb024a0d54073874d196202ca092c08501360dfc09241278242)) (q (ReplayFast.packedGroup 6 0x13aa005c0030172002406e80170016011418680070472009c114854701fe203a005c9cd016202cc2a280588013002400580130001002e5418007013a00260048a830002001c00d85cf026a062c2f085e30e3627343598611019601a4705400986ca000c00b8009001e0e7401c871b00160b3c3a6800c8017001c00085cf06ca024c040800b0151003e004800106d6010454140098a7e0daa001c0e30002001c2e780330002001c001801700121c6c06e85f9000e000400d80050e3e1c2437a83650b9e273401c85790aee03fc1f286e1013221b443b811b10f21fb432186ad003d002600380010012000e0018a828013001c0078001001200445a38417150604d402f80148023001c007855900321bf40008009003604740308011003a121c1c4802307660082011c5590036173c4e680bd014a112c183850500a500860038001019604d4541401d818e178c1eb8fdb0976139a008c737060e004200ac559026a178c24385e105ce10aa007c0010012001c2e78579031615f40888a8300aa04d42f185df1dd6017c2f082e7071d003608580f50105002e000802100761a8c0054007803a13bc00382ab003a003c541800d0001001e003801d012a003c27780d3004600e4541800101c601542ee854b016600541b0809e80470074041800f000e034c011801700b61fac4278a8306aa038c02a80b315ba3f2c03583e50049008e003801d01a6008c19787eb109e001c00e80d3001e2a0c00080550bba091c7e5806b0165008e34e8609046618b200ec007004600a4192874d0c1601dc062802b1506000401680e300aa00fc2ee85cb073a026428c87a300d63f2c42887ed1d760072015c2ab000e1d3403b860b0052008c541800100aa00fc1ab80be80471d3401140258a160002011c00706ca000401c860b00ee024c06280e3150601542ee8099002a008c56e8fcb07ca142c06d4023950601542a583650126213c41d801d86c2021200ac6e50bf6180400b80dd0d46314c035872505e90026012803c800f038c1b0800706da00f40128008800f0b3c05c800101c60054007801d002e01c401a800101062a0c1aa8d1900aa080463580990fd6152c035800718c9007606780350142000403d835d01062a0c02a85dd040231ac04c806b0e2a0c7407f801d0466419c3f187eb0ff6213c1b982d104ea00e200ec54b0d46007442382d107ca18c40ab85f706ce00e200ec6a30ff638b41b9842d05fe17dc01c828702da18c46e58552802b1a6c05c80e300020b3c541874d002617741008c6b010a020406d801500021a8c04285dd00ae1c5402a854b002602041008c6b00f600741f280230466419c3f18e2d0bee18aa011c63102ae17dc30380391072035c06e401d8ad6211c42888530fda419c1198dcd01ba046c71b4015864a005c11c8119000e023a006c03700aa03341ab80c08017011c00b40018096002c03f85dd001602cc006800b00fe025c000800b016601fc02a800906ca124c04b906f0fc6215c00a8c3700710056011800b0166005403f800906da0072011c00b01660054041807f00aa153c004836509260c3404b801700b61fa43f688870282029c06e4015801601fc02a800906ca124c04b800d009a00e400a802320dd0056005807f001a025c000c00101c500360058365014201fc02a854f012e0024249830d06da02dc04a8175033e041407f80c901be04043b185c90bc604c421f8fbb1f8621844318867077e0e7c06783a30fce221c4018d4720ce01bc6cb8205042e312470f400b802a002c541874d001a0d5402b400d8072003400b80e700aa17ec2a78a0700aa00e425186d30d9a178408b85e30cb63bca006c0e7028a00e4006800900aa1804356874d00ee0e64015401580162a0c00a80448057177404c401580720024014805501ce128c144830d139a02642a780d101ba1c6c07a8017002a186a014c3650211009e18681b880172a0c00580270a7e02ba013c36502160374005805500120c344e68027019a05d473280170e9a17e402a806500ad009e35082ab00860634048400b86ca0424541800906da002c00ec69d0c120154448829109ae178427f400b80120c341b680170016037428f80448013043c01582cf06aa007405c8ddf0012039c04c8095004e0e5401c806700020d8401a8c5700471f8c42b8c3680130b3c00e8ddf017200ac3a68077013600f402e80270072128c1aa874d00ae153c2e6839500ce048c1b0869b010a0c2c07280dd0bc2012405d8685001200a40368612803b00ac1678355005e1c7c18c83b10096013c04180970166028403f808d0a9e351c6ec86ab003a018c0b6817102e60e3c14388c90c3601cc01c843f0a7e008c01580830142025c0468365092606541de83c10062068c71387ab002e1f9c028832f046601d2018c365092600c406440759a9e349c6a68237046a0222031c3c103410076167802f0762012c027807f0bc600ac1aa80b30a9e020c04b808d01420c6438f819500c635640b68eeb1196068400e80f300e60efc0568c73031e23b469b4063859e00bc1d8804b009e01fc6a386ab00560d5405983650926025c04182870c3601d40318038809f00ac02282cf005e2a0c1d88d470bc602e403e886110c621c42d48835110e039c046806f0176013c36e84c9099a128c1f280390a7e03740438e45002d) (q (ReplayFast.packedGroup 2 0xc08d8098800700040058013139a0264006801706ca0004005810b00060024003801b000a27342e786a7080603742fc8711001e1d3404a830d000e2a0c02a854f033e01e407f83a4801f01dc541805502ea39740f18114801b000c167400b80060b3c05c80070002006c004800501ba0d9400b800b01aa) (ReplayFast.packedGroup 0 0xe7d0002001c1ad8007139a000400d800901ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36217 : (runProg 6 (evenMask 217) (s36217,get4 s36217 0) p36217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h23 h64 h69 h84 h92 h96 h108 h111 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,Z5403,Z797,Z797⟩,⟨Z1739,(R Z6586 u108 108),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z7247,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5634 u96 96),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1836,Z6773,Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7472 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z446,(R Z4721 u120 120),Z446,Z446⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5804 u120 120),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u71 Z2007 71),(R Z6899 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7778 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z624,(R Z4989 u96 96),Z624,Z624⟩,⟨Z1484,Z6178,Z1484,Z1484⟩,⟨Z2189,Z7057,Z2189,Z2189⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5471,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z6670,Z1761,Z1761⟩,⟨Z2576,Z7309,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨Z1067,(R Z5669 u120 120),Z1067,Z1067⟩,⟨Z1876,Z6811,Z1876,Z1876⟩,⟨(R u126 Z2807 126),Z7552,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z484,(R Z4804 u12 12),Z484,Z484⟩,⟨(R u121 Z1280 121),(R Z5869 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z6931,Z2042,Z2042⟩,⟨(R u121 Z3058 121),(R Z7814 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5049,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z6278 u108 108),Z1554,Z1554⟩,⟨Z2254,Z7123,Z2254,Z2254⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R Z5519 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,(R Z6729 u116 116),Z1789,Z1789⟩,⟨Z2632,Z7338,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),(R Z4010 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5703,Z1105,Z1105⟩,⟨Z1928,Z6850,Z1928,Z1928⟩,⟨Z2864,(R Z7621 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z518 u12 12),(R Z4859 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1359,(R Z6022 u116 116),Z1359,Z1359⟩,⟨(R Z2079 u120 120),Z6981,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z701,Z5283,Z701,Z701⟩,⟨(R u64 Z1626 64),Z6378,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2346 u125 125),Z7175,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z5608 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1820,Z6752,Z1820,Z1820⟩,⟨Z2668,(R Z7384 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z386,(R Z4461 u96 96),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5771 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,(R Z6876 u116 116),Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z7678 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4889 u12 12),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z6098,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2131,(R Z7025 u116 116),Z2131,Z2131⟩,Z3333⟩,⟨⟨(R u71 Z745 71),(R (R Z5349 u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z6458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7219,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z806,Z5410,Z806,Z806⟩,⟨Z1746,Z6610,Z1746,Z1746⟩,⟨(R u121 Z2538 121),(R Z7268 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3818,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R Z5640 u96 96) u120 120),Z1032,Z1032⟩,⟨Z1845,Z6778,Z1845,Z1845⟩,⟨Z2749,Z7478,Z2749,Z2749⟩⟩,⟨⟨(R Z461 u12 12),(R Z4749 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,(R Z5820 u120 120),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z6906,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z7785 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z635,Z5000,Z635,Z635⟩,⟨(R Z1496 u125 125),Z6198,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2226 111),Z7063,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z5485 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z6694 u108 108) u116 116),Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),Z7320,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1075 u69 69),(R Z5677 u120 120),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1895,Z6823,Z1895,Z1895⟩,⟨(R Z2821 u120 120),(R (R Z7562 u108 108) u116 116),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4828 u12 12) u96 96),Z488,Z488⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5966,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u8 8),Z6953,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z3088 64),(R Z7823 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z681,Z5220,Z681,Z681⟩,⟨(R Z1574 u23 23),Z6306,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2267 u12 12),Z7145,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z5575,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1794,Z6737,Z1794,Z1794⟩,⟨Z2655,Z7347,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4038 u12 12) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,Z5723,Z1112,Z1112⟩,⟨(R (R Z1948 u46 46) u54 54),Z6858,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),(R Z7639 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z525,(R (R Z4865 u12 12) u120 120),Z525,Z525⟩,⟨(R Z1365 u28 28),Z6042,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2086 57),(R Z6988 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z705,Z5301,Z705,Z705⟩,⟨(R u1 Z1666 1),Z6398,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),Z7181,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z5613 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,Z6758,Z1824,Z1824⟩,⟨Z2674,(R Z7390 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),Z4506,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5777,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1973,Z6885,Z1973,Z1973⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7708 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4895 u12 12) u120 120),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6118,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2151,Z7040,Z2151,Z2151⟩,Z3351⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5356,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1717,(R Z6486 u116 116),Z1717,Z1717⟩,⟨Z2454,Z7226,Z2454,Z2454⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z810 u96 96),Z5429,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1752,Z6630,Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R Z7279 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z269 u8 8),Z3824,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1049 u23 23),(R (R Z5647 u96 96) u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6789 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2764,(R Z7510 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z470,(R Z4780 u12 12),Z470,Z470⟩,⟨(R u57 Z1248 57),(R Z5847 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),Z6916,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7799 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z649 u69 69),Z5019,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u126 Z1533 126),(R Z6218 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2239 u108 108),Z7076,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z859,(R Z5496 u120 120),Z859,Z859⟩,⟨Z1771,Z6714,Z1771,Z1771⟩,⟨Z2611,Z7326,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z310 7),Z3868,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z5693,Z1082,Z1082⟩,⟨Z1905,Z6830,Z1905,Z1905⟩,⟨Z2831,Z7606,Z2831,Z2831⟩⟩,⟨⟨Z492,(R (R (R Z4835 u12 12) u96 96) u120 120),Z492,Z492⟩,⟨(R u92 Z1316 92),Z5982,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2057,Z6966,Z2057,Z2057⟩,⟨(R u126 Z3205 126),(R Z7832 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z689,(R (R Z5244 u96 96) u120 120),Z689,Z689⟩,⟨(R u127 Z1592 127),(R Z6334 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z7154 u108 108),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z5589 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,Z6743,Z1805,Z1805⟩,⟨Z2659,Z7364,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z4246,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1119,Z5748,Z1119,Z1119⟩,⟨Z1953,Z6864,Z1953,Z1953⟩,⟨Z2885,(R Z7663 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z541,(R Z4871 u12 12),Z541,Z541⟩,⟨(R u92 Z1373 92),Z6058,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u57 Z2097 57),Z7009,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨(R u7 Z716 7),(R Z5324 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z6418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z7193,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3778,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z997 84),(R Z5619 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,Z6763,Z1828,Z1828⟩,⟨Z2683,Z7405,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z422 65),Z4582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5783 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7719 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z603,Z4935,Z603,Z603⟩,⟨Z1464,Z6138,Z1464,Z1464⟩,⟨(R (R Z2162 u46 46) u58 58),Z7047,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5379 u120 120),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1724,Z6510,Z1724,Z1724⟩,⟨(R u111 Z2489 111),Z7233,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5440 u96 96) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6650,Z1757,Z1757⟩,⟨Z2556,(R (R Z7288 u108 108) u116 116),Z2556,Z2556⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1058,Z5661,Z1058,Z1058⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6802 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2770 u125 125),Z7533,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z478,(R Z4790 u12 12),Z478,Z478⟩,⟨(R u121 Z1274 121),(R Z5857 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z6925,Z2033,Z2033⟩,⟨(R u121 Z3047 121),(R Z7806 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z654,(R Z5039 u120 120),Z654,Z654⟩,⟨(R u126 Z1545 126),Z6250,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2247,Z7112,Z2247,Z2247⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5503 u120 120),Z882,Z882⟩,⟨Z1779,Z6724,Z1779,Z1779⟩,⟨Z2619,Z7332,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),(R Z3986 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5698,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1922 u69 69),(R Z6835 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z7614 u108 108),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨Z512,(R Z4845 u12 12),Z512,Z512⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,⟨Z2069,Z6975,Z2069,Z2069⟩,⟨(R u126 Z3209 126),(R Z7839 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z695,Z5256,Z695,Z695⟩,⟨(R Z1600 u96 96),Z6358,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u111 Z2323 111),Z7162,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5598 u96 96),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1816,Z6748,Z1816,Z1816⟩,⟨(R Z2663 u116 116),Z7376,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4422 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1125,(R Z5758 u120 120),Z1125,Z1125⟩,⟨Z1962,(R Z6870 u108 108),Z1962,Z1962⟩,⟨(R u64 Z2896 64),Z7673,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z574,(R (R Z4880 u12 12) u120 120),Z574,Z574⟩,⟨Z1378,Z6078,Z1378,Z1378⟩,⟨(R u121 Z2117 121),(R Z7018 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R u71 Z736 71),(R Z5343 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z6434 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2431 111),Z7204,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3546⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3784,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R Z5627 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1832,Z6767,Z1832,Z1832⟩,⟨Z2719,Z7455,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z430 65),(R Z4662 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,Z5794,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z6894,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7729 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨Z1474,(R Z6154 u108 108),Z1474,Z1474⟩,⟨(R Z2185 u108 108),Z7052,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3375⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5394 u120 120),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1734,Z6530,Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z7242,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R Z5405 u120 120),Z799,Z799⟩,⟨Z1740,(R Z6594 u116 116),Z1740,Z1740⟩,⟨(R u57 Z2521 57),Z7259,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5635 u96 96) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1837,Z6774,Z1837,Z1837⟩,⟨(R (R Z2743 u54 54) u61 61),Z7474,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z450,(R Z4722 u120 120),Z450,Z450⟩,⟨(R u84 Z1209 84),Z5805,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2010 71),Z6900,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7780 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z625,Z4992,Z625,Z625⟩,⟨Z1485,Z6182,Z1485,Z1485⟩,⟨Z2193,Z7060,Z2193,Z2193⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5476,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z6674 u108 108),Z1762,Z1762⟩,⟨(R (R Z2581 u54 54) u58 58),Z7313,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨(R Z1070 u69 69),Z5670,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1879,Z6812,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z7553 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z485,(R Z4809 u12 12),Z485,Z485⟩,⟨Z1282,Z5954,Z1282,Z1282⟩,⟨Z2047,Z6939,Z2047,Z2047⟩,⟨(R u121 Z3059 121),(R Z7817 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5054 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1556,(R Z6286 u116 116),Z1556,Z1556⟩,⟨Z2256,(R Z7124 u108 108),Z2256,Z2256⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z5539 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z6730,Z1790,Z1790⟩,⟨Z2634,(R Z7339 u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),(R Z4014 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R Z5705 u120 120),Z1107,Z1107⟩,⟨Z1931,(R Z6852 u108 108),Z1931,Z1931⟩,⟨(R u127 Z2865 127),Z7622,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z519,(R Z4861 u12 12),Z519,Z519⟩,⟨Z1361,Z6026,Z1361,Z1361⟩,⟨(R Z2080 u120 120),Z6983,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z702,(R Z5289 u120 120),Z702,Z702⟩,⟨(R (R Z1627 u28 28) u30 30),Z6382,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z7176,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z5609 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1821,Z6753,Z1821,Z1821⟩,⟨Z2669,(R Z7386 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z387,(R Z4462 u96 96),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5772,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z6877,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R (R Z7683 u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z583,(R Z4890 u12 12),Z583,Z583⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6102,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2136,Z7026,Z2136,Z2136⟩,Z3337⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5350 u96 96),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1706,Z6462,Z1706,Z1706⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7221,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3610,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z807 u96 96),Z5413,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1749,(R Z6614 u108 108),Z1749,Z1749⟩,⟨(R u121 Z2541 121),(R Z7274 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R Z1044 u23 23),(R Z5641 u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1848,Z6782,Z1848,Z1848⟩,⟨Z2757,(R (R Z7484 u108 108) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z462 u12 12),(R Z4772 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5825 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6910,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3020 57),(R (R Z7792 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z5010,Z644,Z644⟩,⟨(R Z1497 u125 125),Z6202,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2230,(R Z7064 u108 108),Z2230,Z2230⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5486,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,(R Z6698 u108 108),Z1766,Z1766⟩,⟨(R Z2607 u116 116),Z7321,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3863,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1076,Z5678,Z1076,Z1076⟩,⟨Z1897,Z6824,Z1897,Z1897⟩,⟨Z2825,Z7572,Z2825,Z2825⟩⟩,⟨⟨Z489,(R (R Z4829 u12 12) u96 96),Z489,Z489⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5970,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u8 8),(R Z6957 u116 116),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R Z3095 u28 28) u58 58),(R Z7825 u116 116),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨Z683,(R Z5237 u96 96),Z683,Z683⟩,⟨(R (R Z1577 u23 23) u63 63),Z6314,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2268 u12 12),Z7146,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5584 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1796,Z6740,Z1796,Z1796⟩,⟨Z2656,Z7348,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4042 u12 12),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6859 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z7641 u116 116),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z526,(R Z4866 u12 12),Z526,Z526⟩,⟨(R u92 Z1369 92),Z6046,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u57 Z2089 57),(R Z6990 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z6402,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),Z7182,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z5614 u96 96) u120 120),Z954,Z954⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨Z2677,Z7391,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5779,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1974,Z6886,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7712,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4896 u12 12),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R u92 Z1443 92) u96 96),Z6122,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7041,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3352⟩,⟨⟨Z758,Z5361,Z758,Z758⟩,⟨Z1718,Z6498,Z1718,Z1718⟩,⟨Z2472,Z7227,Z2472,Z2472⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5434 u96 96),Z811,Z811⟩,⟨Z1753,Z6634,Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z7281 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z270 u8 8),Z3825,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1051,(R Z5648 u96 96),Z1051,Z1051⟩,⟨(R Z1866 u108 108),(R Z6791 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2766 u125 125),Z7513,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z473,(R (R Z4781 u12 12) u120 120),Z473,Z473⟩,⟨(R u121 Z1268 121),(R Z5850 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6919,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z3033 57),(R Z7801 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u69 69),Z5022,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1535 126),(R Z6226 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2243,Z7089,Z2243,Z2243⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5497,Z864,Z864⟩,⟨Z1773,Z6715,Z1773,Z1773⟩,⟨(R Z2612 u116 116),Z7327,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,Z5694,Z1088,Z1088⟩,⟨(R Z1919 u69 69),Z6832,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2847 u23 23) u63 63),(R Z7608 u108 108),(R (R Z2847 u23 23) u63 63),(R (R Z2847 u23 23) u63 63)⟩⟩,⟨⟨Z493,(R (R Z4836 u12 12) u96 96),Z493,Z493⟩,⟨(R u92 Z1326 92),Z5986,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2058,(R Z6967 u108 108),Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R Z7833 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z690,(R Z5245 u96 96),Z690,Z690⟩,⟨(R u127 Z1594 127),(R Z6342 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7158,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5592 u96 96),Z915,Z915⟩,⟨Z1813,(R Z6744 u108 108),Z1813,Z1813⟩,⟨(R Z2660 u116 116),Z7370,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4350,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1121,(R Z5750 u120 120),Z1121,Z1121⟩,⟨Z1954,(R Z6865 u108 108),Z1954,Z1954⟩,⟨(R u64 Z2887 64),Z7667,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z544,(R Z4872 u12 12),Z544,Z544⟩,⟨(R u92 Z1375 92),Z6066,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u57 Z2100 57),Z7010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3318⟩,⟨⟨(R u7 Z719 7),Z5325,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z6422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z7196,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3780,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5622 u96 96) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1829,Z6764,Z1829,Z1829⟩,⟨(R Z2689 u20 20),Z7417,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z424 65),Z4590,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6890,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7721 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z606,Z4950,Z606,Z606⟩,⟨(R (R Z1469 u30 30) u61 61),Z6142,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2171,Z7048,Z2171,Z2171⟩,Z3359⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5380,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1726,Z6514,Z1726,Z1726⟩,⟨Z2495,(R Z7234 u108 108),Z2495,Z2495⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R Z5441 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z6654,Z1758,Z1758⟩,⟨Z2560,Z7298,Z2560,Z2560⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1060,Z5663,Z1060,Z1060⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6804 u116 116),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2771 u125 125),Z7540,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z479,(R (R Z4796 u12 12) u120 120),Z479,Z479⟩,⟨(R u121 Z1276 121),Z5858,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2035,Z6926,Z2035,Z2035⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7808 u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R u126 Z1546 126),Z6258,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2248,Z7113,Z2248,Z2248⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z5504,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,Z6725,Z1782,Z1782⟩,⟨Z2620,Z7335,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5699 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1923 u69 69),(R Z6837 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z7616 u116 116),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4846 u12 12) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1352,Z6006,Z1352,Z1352⟩,⟨Z2071,Z6976,Z2071,Z2071⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7844 u108 108) u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z696,Z5266,Z696,Z696⟩,⟨Z1614,Z6366,Z1614,Z1614⟩,⟨(R u111 Z2332 111),Z7166,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z3729,Z87,Z87⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5602 u96 96),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1817,Z6749,Z1817,Z1817⟩,⟨(R Z2664 u116 116),Z7377,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4451 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1126,Z5759,Z1126,Z1126⟩,⟨Z1963,(R Z6872 u116 116),Z1963,Z1963⟩,⟨Z2897,(R Z7674 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u92 Z575 92),(R Z4881 u12 12),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1384,Z6082,Z1384,Z1384⟩,⟨(R u121 Z2119 121),(R Z7020 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨(R u71 Z739 71),(R Z5344 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z6442 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2432 111),Z7209,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3786,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5628 u96 96),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1833,Z6768,Z1833,Z1833⟩,⟨Z2732,(R Z7464 u108 108),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5796,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z620,(R Z4982 u96 96),Z620,Z620⟩,⟨Z1475,(R Z6162 u116 116),Z1475,Z1475⟩,⟨(R Z2186 u108 108),Z7054,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3378⟩,⟨⟨Z785,Z5395,Z785,Z785⟩,⟨Z1735,Z6570,Z1735,Z1735⟩,⟨(R u57 Z2512 57),Z7243,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z5406,Z802,Z802⟩,⟨Z1743,Z6602,Z1743,Z1743⟩,⟨(R u57 Z2524 57),Z7266,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5636 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1838,(R Z6775 u108 108),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7475 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z457,(R Z4723 u120 120),Z457,Z457⟩,⟨(R u84 Z1220 84),Z5809,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6904,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7782,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z628,Z4993,Z628,Z628⟩,⟨Z1487,Z6186,Z1487,Z1487⟩,⟨Z2198,Z7061,Z2198,Z2198⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5478 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z6682 u116 116),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),Z7314,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1072 u69 69),Z5673,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1885,(R Z6814 u108 108),Z1885,Z1885⟩,⟨(R u126 Z2816 126),(R Z7555 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z486,(R Z4811 u12 12),Z486,Z486⟩,⟨Z1288,Z5958,Z1288,Z1288⟩,⟨Z2051,Z6940,Z2051,Z2051⟩,⟨(R u121 Z3060 121),Z7818,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z679,Z5206,Z679,Z679⟩,⟨Z1559,Z6294,Z1559,Z1559⟩,⟨Z2259,Z7127,Z2259,Z2259⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),Z5549,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z6731,Z1791,Z1791⟩,⟨Z2651,Z7342,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5714 u120 120),Z1108,Z1108⟩,⟨Z1937,Z6856,Z1937,Z1937⟩,⟨(R u127 Z2866 127),(R (R Z7628 u108 108) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z522,(R Z4862 u12 12),Z522,Z522⟩,⟨(R Z1363 u28 28),Z6030,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2081 u120 120),Z6986,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨Z703,Z5290,Z703,Z703⟩,⟨Z1659,(R Z6386 u108 108),Z1659,Z1659⟩,⟨(R u126 Z2380 126),Z7177,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z5610 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨Z2671,Z7387,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),(R Z4463 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1971,(R (R Z6879 u108 108) u116 116),Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z7699,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u92 Z584 92),(R (R Z4891 u12 12) u120 120),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6110,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2138,(R (R Z7032 u108 108) u116 116),Z2138,Z2138⟩,Z3339⟩,⟨⟨(R u71 Z748 71),Z5353,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6470,Z1712,Z1712⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7222,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u96 96),(R Z5415 u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1750,(R Z6622 u116 116),Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R Z7276 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3821,Z267,Z267⟩,⟨(R Z1046 u23 23),(R (R Z5644 u96 96) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1851,Z6786,Z1851,Z1851⟩,⟨Z2758,Z7495,Z2758,Z2758⟩⟩,⟨⟨(R Z464 u12 12),(R Z4774 u12 12),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5835 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),Z6911,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7797,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z646 u69 69),Z5012,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1498 u125 125),Z6206,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 Z2232 111),Z7067,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5491 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R Z6710 u116 116),Z1768,Z1768⟩,⟨(R Z2608 u116 116),Z7324,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3864,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1077,Z5685,Z1077,Z1077⟩,⟨Z1900,(R Z6825 u108 108),Z1900,Z1900⟩,⟨Z2826,Z7582,Z2826,Z2826⟩⟩,⟨⟨Z490,(R (R Z4831 u12 12) u96 96),Z490,Z490⟩,⟨(R (R Z1313 u30 30) u58 58),Z5974,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2055 u8 8),Z6964,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7828 u108 108) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z684,(R Z5238 u96 96),Z684,Z684⟩,⟨(R (R Z1578 u23 23) u63 63),Z6322,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2295,Z7152,Z2295,Z2295⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z5587 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1797,Z6741,Z1797,Z1797⟩,⟨Z2657,(R Z7349 u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z4082,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,(R Z5740 u120 120),Z1116,Z1116⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6861 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2883 64),Z7654,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z529,(R Z4869 u12 12),Z529,Z529⟩,⟨(R u92 Z1370 92),Z6050,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u57 Z2091 57),Z7002,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z710 7),Z5308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),Z6406,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2390 126),Z7183,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5615 u96 96),Z961,Z961⟩,⟨Z1826,(R Z6760 u108 108),Z1826,Z1826⟩,⟨Z2678,(R (R Z7393 u108 108) u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z4558,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5780 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1975,Z6887,Z1975,Z1975⟩,⟨(R u121 Z2951 121),(R Z7714 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R (R Z4898 u12 12) u120 120),Z599,Z599⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨(R (R Z2159 u46 46) u58 58),Z7042,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z768,Z5371,Z768,Z768⟩,⟨Z1720,Z6502,Z1720,Z1720⟩,⟨(R u111 Z2482 111),Z7230,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3625,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5437 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z6638 u108 108),Z1755,Z1755⟩,⟨(R u121 Z2550 121),Z7282,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z272,Z3830,Z272,Z272⟩,⟨Z1053,(R (R Z5650 u96 96) u120 120),Z1053,Z1053⟩,⟨(R Z1867 u116 116),Z6799,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2767 u125 125),Z7516,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z476,(R Z4782 u12 12),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5854 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z7803,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z5026 u120 120),Z652,Z652⟩,⟨(R u126 Z1536 126),Z6230,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2244,Z7094,Z2244,Z2244⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z869,(R Z5500 u120 120),Z869,Z869⟩,⟨Z1776,Z6716,Z1776,Z1776⟩,⟨Z2613,(R Z7328 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z3881,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5695 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1920 u69 69),Z6833,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2848 u23 23),(R Z7610 u116 116),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z505,(R Z4843 u12 12),Z505,Z505⟩,⟨(R u92 Z1328 92),Z5994,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2061,Z6971,Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R Z7835 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z692,Z5253,Z692,Z692⟩,⟨(R u127 Z1595 127),Z6346,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7159 u108 108),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R Z5595 u96 96) u120 120),Z917,Z917⟩,⟨Z1814,(R Z6746 u116 116),Z1814,Z1814⟩,⟨(R Z2661 u116 116),Z7371,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4382,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1123,Z5754,Z1123,Z1123⟩,⟨Z1957,(R Z6867 u116 116),Z1957,Z1957⟩,⟨Z2888,(R Z7669 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z545,(R (R Z4873 u12 12) u120 120),Z545,Z545⟩,⟨(R u92 Z1376 92),Z6070,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u121 Z2112 121),(R Z7012 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨(R u7 Z722 7),(R Z5327 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z6426,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2428 111),Z7202,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3782,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z999 84),(R Z5623 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1830,Z6765,Z1830,Z1830⟩,⟨(R Z2690 u20 20),Z7428,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z427 65),Z4594,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5786 u120 120),Z1177,Z1177⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7722,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4963 u120 120),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z6146,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2180,(R Z7049 u108 108),Z2180,Z2180⟩,Z3372⟩,⟨⟨(R Z782 u8 8),(R Z5387 u120 120),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1729,(R Z6518 u108 108),Z1729,Z1729⟩,⟨(R (R Z2506 u108 108) u128 128),Z7237,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R Z5461 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1759,(R Z6658 u108 108),Z1759,Z1759⟩,⟨Z2563,Z7300,Z2563,Z2563⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨Z1062,Z5665,Z1062,Z1062⟩,⟨Z1871,Z6805,Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z7546,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z481,(R Z4797 u12 12),Z481,Z481⟩,⟨(R u121 Z1277 121),(R Z5860 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6927,Z2036,Z2036⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7810 u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z663,(R Z5044 u120 120),Z663,Z663⟩,⟨(R Z1547 u96 96),Z6262,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2250,Z7117,Z2250,Z2250⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z5506 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,Z6726,Z1787,Z1787⟩,⟨Z2623,Z7336,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),(R Z3994 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5700,Z1103,Z1103⟩,⟨Z1924,Z6838,Z1924,Z1924⟩,⟨(R u127 Z2862 127),Z7618,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4847 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,Z6010,Z1355,Z1355⟩,⟨Z2074,Z6977,Z2074,Z2074⟩,⟨(R u127 (R u111 Z3254 111) 127),(R (R Z7851 u108 108) u116 116),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z699,(R Z5274 u120 120),Z699,Z699⟩,⟨(R u64 Z1615 64),Z6370,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u111 Z2334 111),(R (R Z7168 u108 108) u116 116),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R Z943 u23 23),(R (R Z5605 u96 96) u120 120),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨Z2665,(R Z7381 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4458 u96 96) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1127,Z5766,Z1127,Z1127⟩,⟨Z1965,Z6873,Z1965,Z1965⟩,⟨(R u64 Z2898 64),(R Z7676 u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z577,(R (R Z4886 u12 12) u120 120),Z577,Z577⟩,⟨Z1385,(R Z6086 u108 108),Z1385,Z1385⟩,⟨(R u121 Z2121 121),Z7022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5346 u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1701 65),Z6446,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7210,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3548⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3795,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5629 u96 96) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1834,Z6771,Z1834,Z1834⟩,⟨Z2735,Z7468,Z2735,Z2735⟩⟩,⟨⟨Z436,(R Z4698 u120 120),Z436,Z436⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5799 u120 120),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u7 Z1996 7),Z6896,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7772 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z621,(R Z4985 u96 96),Z621,Z621⟩,⟨Z1476,Z6166,Z1476,Z1476⟩,⟨Z2187,Z7055,Z2187,Z2187⟩,Z3380⟩,⟨⟨Z788,(R Z5400 u120 120),Z788,Z788⟩,⟨Z1736,Z6574,Z1736,Z1736⟩,⟨(R u57 Z2515 57),(R Z7244 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),(R Z5409 u120 120),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1744,Z6606,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z7267,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5638 u96 96),Z1023,Z1023⟩,⟨Z1839,(R Z6777 u116 116),Z1839,Z1839⟩,⟨Z2748,(R Z7477 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z459,(R (R Z4748 u12 12) u120 120),Z459,Z459⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5814 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u71 Z2013 71),Z6905,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7783 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z631,Z4995,Z631,Z631⟩,⟨(R Z1495 u125 125),Z6190,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2210 u47 47),Z7062,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z6686,Z1764,Z1764⟩,⟨(R (R Z2585 u54 54) u58 58),Z7319,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1073 u69 69),Z5674,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1894,Z6822,Z1894,Z1894⟩,⟨(R u126 Z2818 126),Z7556,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z487,(R (R Z4823 u12 12) u120 120),Z487,Z487⟩,⟨Z1296,Z5962,Z1296,Z1296⟩,⟨(R Z2052 u8 8),Z6950,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3071,(R Z7821 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z680,(R Z5219 u120 120),Z680,Z680⟩,⟨Z1565,Z6298,Z1565,Z1565⟩,⟨(R Z2266 u12 12),Z7139,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z5557,Z897,Z897⟩,⟨Z1793,Z6732,Z1793,Z1793⟩,⟨Z2652,Z7345,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z331 71),(R Z4030 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,Z5715,Z1110,Z1110⟩,⟨(R (R Z1945 u46 46) u54 54),Z6857,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),Z7637,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z523,(R Z4863 u12 12),Z523,Z523⟩,⟨(R Z1364 u28 28),Z6038,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z6987,Z2083,Z2083⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨Z704,Z5296,Z704,Z704⟩,⟨(R u1 Z1663 1),(R Z6394 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z7179,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5611 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1823,Z6757,Z1823,Z1823⟩,⟨Z2672,(R Z7388 u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z392 1),Z4478,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5776 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1972,Z6884,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7706,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4892 u12 12),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6114,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2140,Z7039,Z2140,Z2140⟩,Z3341⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z5354,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1713,(R Z6478 u108 108),Z1713,Z1713⟩,⟨(R u111 Z2449 111),(R Z7223 u108 108),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R Z5428 u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1751,Z6626,Z1751,Z1751⟩,⟨(R u121 Z2544 121),Z7278,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z268 u8 8),Z3823,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1047 u23 23),(R Z5645 u96 96),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1857,Z6787,Z1857,Z1857⟩,⟨Z2761,Z7506,Z2761,Z2761⟩⟩,⟨⟨Z467,(R Z4775 u12 12),Z467,Z467⟩,⟨(R u57 Z1244 57),Z5841,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6912,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3022 57),Z7798,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z647 u69 69),Z5014,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1499 u125 125),Z6210,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2233 111),Z7075,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3417⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),Z5494,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R Z2610 u116 116),Z7325,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5691,Z1079,Z1079⟩,⟨Z1903,Z6828,Z1903,Z1903⟩,⟨Z2828,Z7599,Z2828,Z2828⟩⟩,⟨⟨Z491,(R (R Z4834 u12 12) u96 96),Z491,Z491⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5978,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2056 u8 8),Z6965,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 Z3204 126),(R Z7829 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z687,(R Z5243 u96 96),Z687,Z687⟩,⟨(R (R Z1579 u23 23) u63 63),Z6326,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2313,Z7153,Z2313,Z2313⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z5588 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1799,Z6742,Z1799,Z1799⟩,⟨Z2658,Z7352,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,Z5741,Z1118,Z1118⟩,⟨Z1951,Z6863,Z1951,Z1951⟩,⟨Z2884,Z7661,Z2884,Z2884⟩⟩,⟨⟨Z540,(R Z4870 u12 12),Z540,Z540⟩,⟨(R u92 Z1372 92),Z6054,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u57 Z2095 57),Z7003,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z713 7),(R Z5310 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,Z6414,Z1680,Z1680⟩,⟨(R u126 Z2391 126),Z7187,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z969,(R Z5617 u96 96),Z969,Z969⟩,⟨Z1827,(R Z6762 u116 116),Z1827,Z1827⟩,⟨Z2680,(R Z7394 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5781,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1976,Z6888,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z7718,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z602,(R (R Z4901 u12 12) u120 120),Z602,Z602⟩,⟨Z1461,Z6134,Z1461,Z1461⟩,⟨(R (R Z2161 u46 46) u58 58),Z7045,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3355⟩,⟨⟨Z774,Z5375,Z774,Z774⟩,⟨Z1723,Z6506,Z1723,Z1723⟩,⟨(R u111 Z2484 111),Z7232,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3627,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5439 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z6646 u116 116),Z1756,Z1756⟩,⟨(R u121 Z2551 121),(R Z7283 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z284,Z3833,Z284,Z284⟩,⟨Z1056,(R Z5660 u120 120),Z1056,Z1056⟩,⟨(R (R Z1868 u108 108) u116 116),Z6800,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R Z7520 u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z477,(R Z4787 u12 12),Z477,Z477⟩,⟨(R u121 Z1271 121),Z5855,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2032,Z6921,Z2032,Z2032⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7804 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z653,Z5027,Z653,Z653⟩,⟨(R u126 Z1544 126),Z6234,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2245,Z7101,Z2245,Z2245⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z881,Z5501,Z881,Z881⟩,⟨Z1777,Z6720,Z1777,Z1777⟩,⟨Z2617,Z7331,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z319 71),(R Z3974 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5696,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1921 u69 69),Z6834,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2849 u23 23) u63 63),Z7612,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨Z509,(R Z4844 u12 12),Z509,Z509⟩,⟨Z1339,Z5998,Z1339,Z1339⟩,⟨Z2067,Z6973,Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R (R Z7838 u108 108) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z693,(R Z5255 u120 120),Z693,Z693⟩,⟨(R u127 Z1597 127),Z6354,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7161 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5596 u96 96),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1815,Z6747,Z1815,Z1815⟩,⟨(R Z2662 u116 116),(R Z7373 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4386,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1124,Z5755,Z1124,Z1124⟩,⟨Z1960,Z6869,Z1960,Z1960⟩,⟨(R u64 Z2895 64),(R Z7671 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z573,(R Z4874 u12 12),Z573,Z573⟩,⟨(R u92 Z1377 92),Z6074,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u121 Z2115 121),Z7016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨(R u71 Z733 71),(R Z5342 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z6430,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7203,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3545⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3783,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5626 u96 96),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1831,Z6766,Z1831,Z1831⟩,⟨(R Z2691 u20 20),Z7438,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5793 u120 120),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6893,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7723 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z611,Z4964,Z611,Z611⟩,⟨(R (R Z1472 u30 30) u61 61),Z6150,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2183 u108 108),(R Z7051 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3373⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5388,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1731,(R Z6526 u116 116),Z1731,Z1731⟩,⟨Z2507,Z7240,Z2507,Z2507⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5462,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z6666 u116 116),Z1760,Z1760⟩,⟨Z2570,Z7301,Z2570,Z2570⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨Z1064,Z5666,Z1064,Z1064⟩,⟨Z1873,Z6807,Z1873,Z1873⟩,⟨(R u126 Z2806 126),(R Z7548 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z483,(R Z4801 u12 12),Z483,Z483⟩,⟨(R u121 Z1279 121),(R Z5866 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,(R Z6928 u108 108),Z2038,Z2038⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7813 u108 108) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5045,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨Z2253,Z7122,Z2253,Z2253⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),(R (R Z5518 u96 96) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1788,(R Z6727 u108 108),Z1788,Z1788⟩,⟨Z2626,Z7337,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z327 71),(R Z4006 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R Z5702 u120 120),Z1104,Z1104⟩,⟨Z1925,Z6849,Z1925,Z1925⟩,⟨Z2863,(R Z7619 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4856 u12 12) u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,(R Z6014 u108 108),Z1358,Z1358⟩,⟨Z2078,(R Z6980 u116 116),Z2078,Z2078⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z700,Z5275,Z700,Z700⟩,⟨(R u64 Z1616 64),Z6374,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u111 Z2336 111),Z7173,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z5606 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,Z6751,Z1819,Z1819⟩,⟨Z2667,Z7383,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4459 u96 96) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1128,Z5768,Z1128,Z1128⟩,⟨Z1966,(R Z6874 u108 108),Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z7677,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4887 u12 12),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1393,(R Z6094 u116 116),Z1393,Z1393⟩,⟨(R u121 Z2125 121),(R Z7023 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u71 Z742 71),(R Z5348 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6450,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2434 111),Z7216,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3550⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3799,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),(R Z5630 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1835,Z6772,Z1835,Z1835⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7470 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R Z4699 u120 120),Z440,Z440⟩,⟨(R (R Z1206 u8 8) u23 23),Z5800,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z1998 u47 47),(R Z6897 u108 108),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7776,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z623,(R (R Z4988 u96 96) u120 120),Z623,Z623⟩,⟨Z1481,Z6174,Z1481,Z1481⟩,⟨(R Z2188 u108 108),Z7056,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3382⟩,⟨⟨Z795,Z5401,Z795,Z795⟩,⟨Z1738,Z6578,Z1738,Z1738⟩,⟨(R u57 Z2516 57),(R Z7246 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36217 ok36217)
