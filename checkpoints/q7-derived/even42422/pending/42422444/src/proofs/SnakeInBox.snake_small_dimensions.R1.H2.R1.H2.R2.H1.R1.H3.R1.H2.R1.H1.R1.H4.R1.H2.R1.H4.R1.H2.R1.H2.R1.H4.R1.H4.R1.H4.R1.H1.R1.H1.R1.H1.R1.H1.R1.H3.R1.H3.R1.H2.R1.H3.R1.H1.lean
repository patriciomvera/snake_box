import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s20472 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1130525563401519142) (lf 286739) (lf 286739)) (lf 100617327796375) (lf 131407277777095) (lf 102266124582956)) (node (node (lf 100066162565266) (lf 882793492458504200) (lf 100066162565266) (lf 100066162565266)) (lf 9371810785588751483038) (lf 974899) (lf 128654404042796)) (node (node (lf 15235080355) (lf 1044923084413141024) (lf 15235080355) (lf 15235080355)) (lf 12175328519692063694914) (lf 893021) (lf 9372062998708729348180)) (node (node (lf 846773498580123812) (lf 8560081973902582349860) (lf 846773498580123812) (lf 846773498580123812)) (lf 120410684874907) (lf 3244351) (lf 138000119005226))) (node (node (node (lf 10000375941) (lf 1130534360165761072) (lf 10000375941) (lf 10000375941)) (lf 34638576115739) (lf 15638257893) (lf 136351656640566)) (node (node (lf 102265185853586) (lf 14497021960) (lf 102265185853586) (lf 102265185853586)) (lf 869299194305118384) (lf 2056403) (lf 116560447045686)) (node (node (lf 1368103) (lf 891820488291565636) (lf 1368103) (lf 1368103)) (lf 7449862223) (lf 140203773386943) (lf 128658296356966)) (node (node (lf 11879702699) (lf 855785095410728998) (lf 11879702699) (lf 11879702699)) (lf 8523604047) (lf 3490133) (lf 1130511268676403222))) (node (node (node (lf 647215) (lf 1130525565414785092) (lf 647215) (lf 647215)) (lf 12953559227) (lf 131407411962027) (lf 125358553464916)) (node (node (lf 4228112407) (lf 738671712144752652) (lf 4228112407) (lf 4228112407)) (lf 15235342531) (lf 8523800631) (lf 8633941019886220738618)) (node (node (lf 58827831861283) (lf 8560009910810986151962) (lf 58827831861283) (lf 58827831861283)) (lf 121510599237843) (lf 3211535) (lf 137999849668616)) (node (node (lf 12953460909) (lf 8560081977201117233194) (lf 12953460909) (lf 12953460909)) (lf 15772475619) (lf 3457387) (lf 1130531060154433562))) (node (node (node (lf 14161191059) (lf 1130534363252768862) (lf 14161191059) (lf 14161191059)) (lf 106115691405471) (lf 13503584176538181550126) (lf 136354877866086)) (node (node (lf 4362346513) (lf 792716007721795606) (lf 4362346513) (lf 4362346513)) (lf 647239) (lf 136905775325369) (lf 8634058116775067467840)) (node (node (lf 1053944578930204834) (lf 7305793446681575456800) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 2031833) (lf 3326251) (lf 1130493675819008012)) (node (node (lf 1499191) (lf 130856380727406) (lf 1499191) (lf 1499191)) (lf 128108474179749) (lf 3506553) (lf 1130500274499485732)))) (node (node (node (node (lf 1204357) (lf 1130507971483648042) (lf 1204357) (lf 1204357)) (lf 7010591510958326464662) (lf 131407143297191) (lf 125355869110316)) (node (node (lf 100066162565266) (lf 1044923081459761160) (lf 100066162565266) (lf 100066162565266)) (lf 35738356162593) (lf 679987) (lf 9150611975841031946284)) (node (node (lf 1351717) (lf 882795696850763812) (lf 1351717) (lf 1351717)) (lf 1663173) (lf 2007261) (lf 8486529214475047567450)) (node (node (lf 846773498580074636) (lf 909828290805055524) (lf 846773498580074636) (lf 846773498580074636)) (lf 9224362949183415074970) (lf 3408193) (lf 138002266488906))) (node (node (node (lf 13221666949) (lf 16443441336) (lf 13221666949) (lf 13221666949)) (lf 11585104749883086422042) (lf 136355080093924) (lf 1523770)) (node (node (lf 981886983952621714) (lf 891817184522125320) (lf 981886983952621714) (lf 981886983952621714)) (lf 869298094524989600) (lf 1728691) (lf 125356540198966)) (node (node (lf 10847144912193109418018) (lf 828752501456273430) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 745555) (lf 1148555359906676926) (lf 139653681234026)) (node (node (lf 11745452199) (lf 999900283486847014) (lf 11745452199) (lf 11745452199)) (lf 17047478490) (lf 3490139) (lf 1130531059885998102))) (node (node (node (lf 1140957193) (lf 134704671539270) (lf 1140957193) (lf 1140957193)) (lf 1564735) (lf 1126029114627145898) (lf 126458467762266)) (node (node (lf 10805829783) (lf 891794099475628044) (lf 10805829783) (lf 10805829783)) (lf 6778560579) (lf 16712130791) (lf 8412697184591615311930)) (node (node (lf 10994736881380318601250) (lf 891813891624452122) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 121510599237781) (lf 3408153) (lf 138001460477960)) (node (node (lf 417811) (lf 972886382974910512) (lf 417811) (lf 417811)) (lf 15772442787) (lf 3342703) (lf 1130496975696117792))) (node (node (node (lf 12013756563) (lf 84672327663624) (lf 12013756563) (lf 12013756563)) (lf 140200686117039) (lf 17114718439) (lf 100067101294636)) (node (node (lf 12886220958) (lf 738675011216506906) (lf 12886220958) (lf 12886220958)) (lf 1884359) (lf 1121531563521802424) (lf 128655746220096)) (node (node (lf 26941055131661) (lf 8191246169420499304480) (lf 26941055131661) (lf 26941055131661)) (lf 51133398212635) (lf 3375413) (lf 1130507969470382092)) (node (node (lf 34638307581975) (lf 8560181067388035842110) (lf 34638307581975) (lf 34638307581975)) (lf 1099005867796758692) (lf 3375485) (lf 1130512369127571492)))) (node (node (node (node (lf 1597587) (lf 1130525563669954602) (lf 1597587) (lf 1597587)) (lf 9076653869361651826838) (lf 9076843046387410583718) (lf 139649520484396)) (node (node (lf 3959644179) (lf 118758261948424) (lf 3959644179) (lf 3959644179)) (lf 106115691421881) (lf 2007267) (lf 8043618185729653817398)) (node (node (lf 10773348923200854310916) (lf 118758397083686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1613965) (lf 2089087) (lf 8634112174264247173210)) (node (node (lf 4228259887) (lf 972881984123027492) (lf 4228259887) (lf 4228259887)) (lf 761941) (lf 3162443) (lf 1130488178931875862))) (node (node (node (lf 139273) (lf 1130512370872401982) (lf 139273) (lf 139273)) (lf 103916399648923) (lf 61030076801099) (lf 139650460008506)) (node (node (lf 156136825372684) (lf 118760409694216) (lf 156136825372684) (lf 156136825372684)) (lf 5570650179) (lf 2007253) (lf 139650191573046)) (node (node (lf 100067236438178) (lf 828753600967917590) (lf 100067236438178) (lf 100067236438178)) (lf 14698569923) (lf 3219847) (lf 9150639029324633423974)) (node (node (lf 16040452263) (lf 972881984257245222) (lf 16040452263) (lf 16040452263)) (lf 139652943790238) (lf 3391845) (lf 1130496975293464602))) (node (node (node (lf 3288604689) (lf 134704671572042) (lf 3288604689) (lf 3288604689)) (lf 69823350956063) (lf 1957999) (lf 1884262)) (node (node (lf 12819095707) (lf 972865489837752332) (lf 12819095707) (lf 12819095707)) (lf 125908377182403) (lf 16577781943) (lf 125356808634426)) (node (node (lf 102815948431523) (lf 8560027928508030550048) (lf 102815948431523) (lf 102815948431523)) (lf 9002984002601856041108) (lf 3178789) (lf 16443441160)) (node (node (lf 12282388627) (lf 999906881764573252) (lf 12282388627) (lf 12282388627)) (lf 59930430971941) (lf 3424627) (lf 1130511269347491872))) (node (node (node (lf 14228299922) (lf 14496727048) (lf 14228299922) (lf 14228299922)) (lf 140200551866551) (lf 1144045712696983726) (lf 9371783753541599313964)) (node (node (lf 2885984291) (lf 118757591777306) (lf 2885984291) (lf 2885984291)) (lf 7047012361) (lf 1007723) (lf 9150639008433912496192)) (node (node (lf 97318390292645) (lf 1044953871544025120) (lf 97318390292645) (lf 97318390292645)) (lf 50033349713947) (lf 3506485) (lf 134704671064076)) (node (node (lf 11437512784544503578646) (lf 999917877820375110) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273252903) (lf 3473789) (lf 1130496976098770982)))) (node (node (node (node (lf 2483101701) (lf 1130512369932877872) (lf 2483101701) (lf 2483101701)) (lf 136352328261814) (lf 66527500755045) (lf 1490998)) (node (node (lf 10404369013426501148690) (lf 118758396182536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557171377) (lf 2023651) (lf 8043645207327418089526)) (node (node (lf 125355869642914) (lf 108864000393286) (lf 125355869642914) (lf 125355869642914)) (lf 6375989323) (lf 14093884496544902529086) (lf 126459138850916)) (node (node (lf 7449468971) (lf 828755801064947750) (lf 7449468971) (lf 7449468971)) (lf 1826911) (lf 3375445) (lf 1130496975025029142))) (node (node (node (lf 11543879812) (lf 1130534361105285182) (lf 11543879812) (lf 11543879812)) (lf 9224227824150620029082) (lf 109412288176133265261609034) (lf 128655746220096)) (node (node (lf 4228128799) (lf 999907975236206600) (lf 4228128799) (lf 4228128799)) (lf 14161584323) (lf 991351) (lf 9150639002936354357302)) (node (node (lf 1035927981531652258) (lf 972886381230080022) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1531274456545771588) (lf 3318163) (lf 137998775795720)) (node (node (lf 11215908654132681342992) (lf 8191246172719034187814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15504023779) (lf 3457383) (lf 1130511268944838682))) (node (node (node (lf 5570256915) (lf 134705074339934) (lf 5570256915) (lf 5570256915)) (lf 96114251527134608588390430) (lf 69826438291535) (lf 128658162139236)) (node (node (lf 14966841503) (lf 828755799320117260) (lf 14966841503) (lf 14966841503)) (lf 125908377182341) (lf 25233924214) (lf 9150620990736868098106)) (node (node (lf 129205167022243) (lf 972874287273082912) (lf 129205167022243) (lf 129205167022243)) (lf 1540295950055653446) (lf 3162411) (lf 138004682096648)) (node (node (lf 20669939748) (lf 999907981276201030) (lf 20669939748) (lf 20669939748)) (lf 13134550210374361710628) (lf 3408249) (lf 1130531060557086752))) (node (node (node (lf 1237015) (lf 882790193923571720) (lf 1237015) (lf 1237015)) (lf 140200551833759) (lf 1908913) (lf 8486484153190006341676)) (node (node (lf 12013838499) (lf 855771900063236128) (lf 12013838499) (lf 12013838499)) (lf 58829979607107) (lf 2056427) (lf 128657088397396)) (node (node (lf 95119232770189) (lf 972868789983297572) (lf 95119232770189) (lf 95119232770189)) (lf 122610379350171) (lf 3391803) (lf 137999447916576)) (node (node (lf 135802505339063) (lf 8781695136252470034526) (lf 135802505339063) (lf 135802505339063)) (lf 61029808136231) (lf 3383707) (lf 1130507971215212582))))) (node (node (node (node (node (lf 548883) (lf 1130534359494672422) (lf 548883) (lf 548883)) (lf 105015642742935) (lf 131407277777063) (lf 105564659515436)) (node (node (lf 10604437650) (lf 891800691847462920) (lf 10604437650) (lf 10604437650)) (lf 9371810785588483047582) (lf 1007699) (lf 136350985551916)) (node (node (lf 12013887651) (lf 765702106538917924) (lf 12013887651) (lf 12013887651)) (lf 14698504387) (lf 208915397443676) (lf 125358956118106)) (node (node (lf 792728653582860428) (lf 855785095276511268) (lf 792728653582860428) (lf 792728653582860428)) (lf 9224371956933029675210) (lf 3277119) (lf 138001461182526))) (node (node (node (lf 11074117765) (lf 138001461477438) (lf 11074117765) (lf 11074117765)) (lf 34638576050203) (lf 136904835916005) (lf 139650191573046)) (node (node (lf 119857371898002) (lf 122058139484168) (lf 119857371898002) (lf 119857371898002)) (lf 869299194305118368) (lf 2056371) (lf 119858981978166)) (node (node (lf 1324087980348203042) (lf 118760410349636) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1728595) (lf 1148555360443678942) (lf 136354877866086)) (node (node (lf 11879702695) (lf 882806693175001126) (lf 11879702695) (lf 11879702695)) (lf 8523603999) (lf 3539285) (lf 1130512368188047382))) (node (node (node (lf 1216014783430770704) (lf 1130531062973005892) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12685107373) (lf 1126030764498763978) (lf 128657088397396)) (node (node (lf 6375596055) (lf 101165003014156) (lf 6375596055) (lf 6375596055)) (lf 14161633475) (lf 974951) (lf 9371810782835944980538)) (node (node (lf 10994520702001000833058) (lf 828752501724708890) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311307530437) (lf 3244303) (lf 138000118136840)) (node (node (lf 105564995961004) (lf 972881984525680682) (lf 105564995961004) (lf 105564995961004)) (lf 15504007363) (lf 3211631) (lf 1130534358689366042))) (node (node (node (lf 10403111059) (lf 1130534363923857512) (lf 10403111059) (lf 10403111059)) (lf 140200686117051) (lf 16040943847) (lf 136355146301546)) (node (node (lf 12886220958) (lf 101165137297430) (lf 12886220958) (lf 12886220958)) (lf 843847) (lf 136904835801273) (lf 9371927879724791709760)) (node (node (lf 1053944579064422562) (lf 972885282389524512) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1794139) (lf 3178801) (lf 1130494775330652172)) (node (node (lf 34638307680295) (lf 7305793463174249873470) (lf 34638307680295) (lf 34638307680295)) (lf 1099005867797004484) (lf 3539321) (lf 134702523777060)))) (node (node (node (node (lf 1335429) (lf 1130511270018580522) (lf 1335429) (lf 1335429)) (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 126455380754476)) (node (node (lf 2214780937) (lf 101166075904008) (lf 2214780937) (lf 2214780937)) (lf 1441187619047604256) (lf 13651140118577370775602) (lf 9150638997438796218412)) (node (node (lf 6778298403) (lf 891802896105521188) (lf 6778298403) (lf 6778298403)) (lf 1810635) (lf 2007229) (lf 8634103167064992415834)) (node (node (lf 1433647) (lf 999900283352629284) (lf 1433647) (lf 1433647)) (lf 1810525) (lf 3440961) (lf 138003608666206))) (node (node (node (lf 13221798021) (lf 138003608961118) (lf 13221798021) (lf 13221798021)) (lf 105016045559979) (lf 61030211084363) (lf 125356808634426)) (node (node (lf 2214813709) (lf 118760006991880) (lf 2214813709) (lf 2214813709)) (lf 1597507) (lf 9224480056518695862450) (lf 126456051843126)) (node (node (lf 100617059360931) (lf 7231862349700968775702) (lf 100617059360931) (lf 100617059360931)) (lf 14698586323) (lf 3162371) (lf 139654620758136)) (node (node (lf 12819226795) (lf 1044936279760633894) (lf 12819226795) (lf 12819226795)) (lf 14967062686) (lf 3277151) (lf 1130534358420930582))) (node (node (node (lf 3288473613) (lf 1130525565549002822) (lf 3288473613) (lf 3288473613)) (lf 35738356244535) (lf 7315742821) (lf 128657491050586)) (node (node (lf 12819112095) (lf 118757189058572) (lf 12819112095) (lf 12819112095)) (lf 6778691653) (lf 16712130743) (lf 8486484160886587736122)) (node (node (lf 96218878664867) (lf 828752502127362080) (lf 96218878664867) (lf 96218878664867)) (lf 119311307415701) (lf 3195163) (lf 138001863180296)) (node (node (lf 3959873587) (lf 8560181059691454447664) (lf 3959873587) (lf 3959873587)) (lf 8634112179769926238370) (lf 3482023) (lf 1130500274231050272))) (node (node (node (lf 14161240211) (lf 87970862596104) (lf 14161240211) (lf 14161240211)) (lf 140200686117023) (lf 16040911023) (lf 8412535047308448284716)) (node (node (lf 1573025) (lf 855768601528352794) (lf 1573025) (lf 1573025)) (lf 15436669122) (lf 1121530463204868280) (lf 136352327729216)) (node (node (lf 24741897609229) (lf 8560181050895361425440) (lf 24741897609229) (lf 24741897609229)) (lf 52232909905995) (lf 3391797) (lf 1130511268005314572)) (node (node (lf 65425170161703) (lf 972886384317087812) (lf 65425170161703) (lf 65425170161703)) (lf 1892455) (lf 3391869) (lf 1130514568150859812)))) (node (node (node (node (lf 1597603) (lf 1130531061228175402) (lf 1597603) (lf 1597603)) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 102266795671606)) (node (node (lf 6107127827) (lf 999889283538255880) (lf 6107127827) (lf 6107127827)) (lf 106115691389105) (lf 2007251) (lf 8486340043499488362550)) (node (node (lf 125905692565667) (lf 792727002838073386) (lf 125905692565667) (lf 125905692565667)) (lf 1810573) (lf 69826975227967) (lf 9371981937213971415130)) (node (node (lf 7449485359) (lf 8191237164420267802660) (lf 7449485359) (lf 7449485359)) (lf 14832853205) (lf 3195211) (lf 1130491477466808342))) (node (node (node (lf 1155085) (lf 1130514569895690302) (lf 1155085) (lf 1155085)) (lf 103916399583387) (lf 61030076801067) (lf 119859653066816)) (node (node (lf 1302559) (lf 999906875724562440) (lf 1302559) (lf 1302559)) (lf 6644392003) (lf 2023543) (lf 8486529194683838267446)) (node (node (lf 126455515504802) (lf 972868789043773462) (lf 126455515504802) (lf 126455515504802)) (lf 14698569875) (lf 3227907) (lf 137998104625160)) (node (node (lf 16040583343) (lf 8560145025396877279270) (lf 16040583343) (lf 16040583343)) (lf 6913040483) (lf 3424613) (lf 1130500273828397082))) (node (node (node (lf 1204243) (lf 1130525565817438282) (lf 1204243) (lf 1204243)) (lf 69823216705591) (lf 69826438324327) (lf 1917034)) (node (node (lf 14966579355) (lf 828752500785184780) (lf 14966579355) (lf 14966579355)) (lf 15369674949) (lf 2039929) (lf 128655343566906)) (node (node (lf 129205167038635) (lf 828753601639006240) (lf 129205167038635) (lf 129205167038635)) (lf 9003002017000365523092) (lf 3162407) (lf 16846094344)) (node (node (lf 12550824099) (lf 1044942878038360132) (lf 12550824099) (lf 12550824099)) (lf 57731139018789) (lf 3539315) (lf 1130512368859136032))) (node (node (node (lf 116558232961156) (lf 127553281785864) (lf 116558232961156) (lf 116558232961156)) (lf 140200551866543) (lf 1958121) (lf 105564659515436)) (node (node (lf 2886000675) (lf 1044919785878257690) (lf 2886000675) (lf 2886000675)) (lf 7046995977) (lf 1007707) (lf 9371999937318829768768)) (node (node (lf 103915728511147) (lf 8560289137286418513952) (lf 103915728511147) (lf 103915728511147)) (lf 104576584825608357357961242) (lf 3522869) (lf 1130525561656688652)) (node (node (lf 101717107957927) (lf 1044953874094161990) (lf 101717107957927) (lf 101717107957927)) (lf 61029808365607) (lf 3506557) (lf 1130500274633703462)))) (node (node (node (node (lf 4630585349) (lf 1130514568956166192) (lf 4630585349) (lf 4630585349)) (lf 16644513974) (lf 7047274597) (lf 125356540198966)) (node (node (lf 102815008776339) (lf 792726996127137800) (lf 102815008776339) (lf 102815008776339)) (lf 106115557171361) (lf 2023635) (lf 8486367065097252634678)) (node (node (lf 125355399856260) (lf 14497022100) (lf 125355399856260) (lf 125355399856260)) (lf 7449731147) (lf 14093884496544902398014) (lf 128658162139236)) (node (node (lf 4228243495) (lf 972870989140803622) (lf 4228243495) (lf 4228243495)) (lf 8523604059) (lf 3391829) (lf 1130500273559961622))) (node (node (node (lf 253969) (lf 1130512371275055172) (lf 253969) (lf 253969)) (lf 9224227824150619963546) (lf 109412288176133265261609002) (lf 136352327729216)) (node (node (lf 2080595991) (lf 1044943972181000200) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 8121147447) (lf 9371999931821271629878)) (node (node (lf 1400875) (lf 8191246163922941165590) (lf 1400875) (lf 1400875)) (lf 186923151433810) (lf 3449251) (lf 137999044263944)) (node (node (lf 1369121227842879504) (lf 8560289140584953397286) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 15772459235) (lf 3359083) (lf 1130512368456482842))) (node (node (node (lf 10134659219) (lf 134705745428584) (lf 10134659219) (lf 10134659219)) (lf 96114251522628260181950494) (lf 69826438291503) (lf 136354743648356)) (node (node (lf 8191210140627843104918) (lf 8560054939110678544396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026937276495052932) (lf 25233924200) (lf 9371981919621785370682)) (node (node (lf 837765199746654370) (lf 882806692772347936) (lf 837765199746654370) (lf 837765199746654370)) (lf 16644776148) (lf 3195179) (lf 1130485979237498892)) (node (node (lf 2523186) (lf 1044943977549987910) (lf 2523186) (lf 2523186)) (lf 128108474425541) (lf 3424633) (lf 1130534359092019232))) (node (node (node (lf 253975) (lf 891797393312530440) (lf 253975) (lf 253975)) (lf 7084410014100092207262) (lf 15973810352) (lf 8634058105779951190060)) (node (node (lf 15235063971) (lf 882793497827508256) (lf 15235063971) (lf 15235063971)) (lf 1486237360290619458) (lf 2056411) (lf 136353669906516)) (node (node (lf 103915728511141) (lf 828755800930730020) (lf 103915728511141) (lf 103915728511141)) (lf 122610245066955) (lf 3440955) (lf 90169886597156)) (node (lf 101717107859607) (lf 108203214782563847118798918) (lf 3408255) (lf 1130511269750145062))))) (node (node (node (node (node (lf 548899) (lf 1130500274902138922) (lf 548899) (lf 548899)) (lf 135802505322663) (lf 135805324288199) (lf 119858310889516)) (node (node (lf 12215050386) (lf 118757993480200) (lf 12215050386) (lf 12215050386)) (lf 9371806279240076607646) (lf 1007667) (lf 139649520484396)) (node (node (lf 15235113123) (lf 792723704303190052) (lf 15235113123) (lf 15235113123)) (lf 15772377291) (lf 2056413) (lf 128657491050586)) (node (node (lf 846773498580123788) (lf 882806693040783396) (lf 846773498580123788) (lf 846773498580123788)) (lf 9224371956933029675162) (lf 3326271) (lf 134703328952388))) (node (node (node (lf 13221601413) (lf 138001998348358) (lf 13221601413) (lf 13221601413)) (lf 11585104751532957909034) (lf 16712016103) (lf 105565599039546)) (node (node (lf 119859250970779) (lf 127555697704968) (lf 119859250970779) (lf 119859250970779)) (lf 869299194305052832) (lf 1859795) (lf 8634058111277509328950)) (node (node (lf 1324114368627269666) (lf 118760544567366) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 696403) (lf 1148555360443678910) (lf 139653412798566)) (node (node (lf 12819243183) (lf 909828290939273254) (lf 12819243183) (lf 12819243183)) (lf 12913288357382577569822) (lf 3359063) (lf 1130514567211335702))) (node (node (node (lf 1433759) (lf 1130534361507938372) (lf 1433759) (lf 1433759)) (lf 12953559213) (lf 1126030764498763946) (lf 139652204838996)) (node (node (lf 6375858207) (lf 855765302456598540) (lf 6375858207) (lf 6375858207)) (lf 15235375299) (lf 7986798647) (lf 8634031091878768312378)) (node (node (lf 10994736874783114616866) (lf 828753601236353050) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117112149942421) (lf 3260687) (lf 138000520839176)) (node (node (lf 450611) (lf 972886382572257322) (lf 450611) (lf 450611)) (lf 15504007331) (lf 3285391) (lf 1130493677161185312))) (node (node (node (lf 12013723795) (lf 81373255794696) (lf 12013723795) (lf 12013723795)) (lf 106115691372719) (lf 17114718443) (lf 139653681234026)) (node (node (lf 1319070) (lf 118757323341846) (lf 1319070) (lf 1319070)) (lf 1630402) (lf 1121531563521933528) (lf 125357211287616)) (node (node (lf 1417261) (lf 8560172043696106668064) (lf 1417261) (lf 1417261)) (lf 52233044189259) (lf 3211569) (lf 1130496974353940492)) (node (node (lf 34638307680279) (lf 8560172060188781084734) (lf 34638307680279) (lf 34638307680279)) (lf 1099005867797004452) (lf 3187075) (lf 138001058660388)))) (node (node (node (node (lf 1597573) (lf 1130512369530224682) (lf 1597573) (lf 1597573)) (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 128654404042796)) (node (node (lf 18790744086) (lf 882795691481792520) (lf 18790744086) (lf 18790744086)) (lf 175926223028272) (lf 2023669) (lf 9371999926323713490988)) (node (node (lf 6778363941) (lf 118758262865956) (lf 6778363941) (lf 6778363941)) (lf 1663117) (lf 1810621) (lf 9150612001129799385178)) (node (node (lf 3288719403) (lf 1044936279626416164) (lf 3288719403) (lf 3288719403)) (lf 6241869909) (lf 3522881) (lf 134705744871528))) (node (node (node (lf 882795696851353733) (lf 138004682702958) (lf 882795696851353733) (lf 882795696851353733)) (lf 105016045559963) (lf 61030211084331) (lf 126456320278586)) (node (node (lf 6241345549) (lf 1044939574134423560) (lf 6241345549) (lf 6241345549)) (lf 5033730115) (lf 2040053) (lf 128655075131446)) (node (node (lf 127005875298467) (lf 972867689532129302) (lf 127005875298467) (lf 127005875298467)) (lf 14295916739) (lf 3187075) (lf 9150621013826612281444)) (node (node (lf 16040452267) (lf 1071957877524906022) (lf 16040452267) (lf 16040452267)) (lf 139652943790238) (lf 3318163) (lf 1130491477735243802))) (node (node (node (lf 2214731785) (lf 1130531063107223622) (lf 2214731785) (lf 2214731785)) (lf 69823350956091) (lf 7315742765) (lf 139652607492186)) (node (node (lf 14966595743) (lf 1044916486806503436) (lf 14966595743) (lf 14966595743)) (lf 14295802051) (lf 17114783975) (lf 8634058113476532584506)) (node (node (lf 102816082665643) (lf 7231862355198526914592) (lf 102816082665643) (lf 102816082665643)) (lf 9003002018649834406084) (lf 3490077) (lf 138001997414408)) (node (node (lf 12550856883) (lf 909834889216999492) (lf 12550856883) (lf 12550856883)) (lf 1876069) (lf 3359091) (lf 138001058627616))) (node (node (node (lf 7748434236364146507923) (lf 96766955749384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015911309487) (lf 17114718383) (lf 7084387488397454164012)) (node (node (lf 1335331) (lf 882790199292624922) (lf 1335331) (lf 1335331)) (lf 7047012421) (lf 2056315) (lf 139650862661696)) (node (node (lf 26941055082509) (lf 8560199065293870940192) (lf 26941055082509) (lf 26941055082509)) (lf 52232909905947) (lf 3424565) (lf 1130512367516958732)) (node (node (lf 65425170161687) (lf 1044953873959944260) (lf 65425170161687) (lf 65425170161687)) (lf 61029942616135) (lf 3416479) (lf 1130525563267301412)))) (node (node (node (node (lf 106663500726404) (lf 1130534359763107882) (lf 106663500726404) (lf 106663500726404)) (lf 136902151184567) (lf 9076870067985174806694) (lf 105565330604086)) (node (node (lf 6107389979) (lf 1044925280483049480) (lf 6107389979) (lf 6107389979)) (lf 106115691389089) (lf 2007219) (lf 8633913996089433210934)) (node (node (lf 125905692565637) (lf 104465953882174) (lf 125905692565637) (lf 125905692565637)) (lf 120959836651660) (lf 69826975096895) (lf 9150639022727563657306)) (node (node (lf 3154468903) (lf 972886382169604132) (lf 3154468903) (lf 3154468903)) (lf 1810651) (lf 3293515) (lf 1130493676490096662))) (node (node (node (lf 1206988890464952324) (lf 1130525565012131902) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 105015911211163) (lf 61030076604459) (lf 1572928)) (node (node (lf 2214846491) (lf 909835981346619400) (lf 2214846491) (lf 2214846491)) (lf 13356277955) (lf 8523817079) (lf 9150611981338590085174)) (node (node (lf 126456052375714) (lf 972874286601994262) (lf 126456052375714) (lf 126456052375714)) (lf 981901281160872082) (lf 3252619) (lf 16442884104)) (node (node (lf 8781505959783715651750) (lf 972885282792177702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7181475939) (lf 3457381) (lf 138001058578458))) (node (node (node (lf 1812127763) (lf 1130531063375659082) (lf 1812127763) (lf 1812127763)) (lf 96111964126363120197550110) (lf 61030076833871) (lf 2031736)) (node (node (lf 12819095703) (lf 8560027917512914272268) (lf 12819095703) (lf 12819095703)) (lf 14295801989) (lf 206716307161192) (lf 139650460008506)) (node (node (lf 102816082649251) (lf 972868789714862112) (lf 102816082649251) (lf 102816082649251)) (lf 9003002018649834291348) (lf 3227943) (lf 138003608223752)) (node (node (lf 12550824083) (lf 909835988728627270) (lf 12550824083) (lf 12550824083)) (lf 13134568226422340206660) (lf 3252619) (lf 1130514567882424352))) (node (node (node (lf 116558232961156) (lf 720658405899026440) (lf 116558232961156) (lf 116558232961156)) (lf 140200551866527) (lf 16040927409) (lf 8633941012189639344172)) (node (node (lf 11208532131) (lf 738678309751390240) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 1007675) (lf 119860995244116)) (node (node (lf 97318390292621) (lf 8781695102167609573408) (lf 97318390292621) (lf 97318390292621)) (lf 104576584816600607743361050) (lf 3359031) (lf 1130534357749841932)) (node (node (lf 105015777091751) (lf 8560289158177139441734) (lf 105015777091751) (lf 105015777091751)) (lf 56631493189671) (lf 3539325) (lf 134702523793446)))) (node (node (node (node (lf 2483134469) (lf 1130525564072607792) (lf 2483134469) (lf 2483134469)) (lf 16644571321) (lf 8121032807) (lf 126456051843126)) (node (node (lf 120409073901723) (lf 118759067353096) (lf 120409073901723) (lf 120409073901723)) (lf 106115557105825) (lf 2023603) (lf 8633941017687197483062)) (node (node (lf 1026915284114751620) (lf 127555698065512) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375989319) (lf 14093884496544365527102) (lf 136354743648356)) (node (node (lf 7449468967) (lf 828759099599880230) (lf 7449468967) (lf 7449468967)) (lf 69825364451407) (lf 3424597) (lf 138001058545686))) (node (node (node (lf 385041) (lf 1130514570298343492) (lf 385041) (lf 385041)) (lf 9224218816401005428890) (lf 109412288167125515646877738) (lf 139650862661696)) (node (node (lf 4228112411) (lf 127557845188616) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 8523800679) (lf 8043645209526441345082)) (node (node (lf 58827831877675) (lf 8560181045397803286550) (lf 58827831877675) (lf 58827831877675)) (lf 1531274456545771588) (lf 3178765) (lf 137999446966280)) (node (node (lf 1369129474381430800) (lf 8781650069469870669862) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 15369789635) (lf 3391851) (lf 1130514567479771162))) (node (node (node (lf 10403094675) (lf 138004682965102) (lf 10403094675) (lf 10403094675)) (lf 106115691405495) (lf 13503516619794991923246) (lf 139653278580836)) (node (node (lf 1318945) (lf 828759097855049740) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 136905775456473) (lf 9150639005135377612858)) (node (node (lf 1053937981860438178) (lf 891813892027105312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1777876) (lf 3244331) (lf 1130488178260787212)) (node (node (lf 20669939748) (lf 122060287705182) (lf 20669939748) (lf 20669939748)) (lf 128108474425509) (lf 3449251) (lf 1130494776941264932))) (node (node (node (lf 450583) (lf 118757590777864) (lf 450583) (lf 450583)) (lf 9371810785588751548590) (lf 974947) (lf 125355869110316)) (node (node (lf 11476983971) (lf 891800697082265632) (lf 11476983971) (lf 11476983971)) (lf 1486246156383641666) (lf 2056379) (lf 139652204838996)) (node (node (lf 97318390243469) (lf 8560054952304818077732) (lf 97318390243469) (lf 97318390243469)) (lf 122610245066907) (lf 3506491) (lf 137999716352036)) (node (lf 135802102669479) (lf 108203214782563847118798886) (lf 3539327) (lf 1130512369261789222))))) (node (node (node (node (node (lf 1161964990027153412) (lf 138001058709546) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 135802505322647) (lf 128108608413863) (lf 1409068)) (node (node (lf 12215107735) (lf 999887084514967560) (lf 12215107735) (lf 12215107735)) (lf 1581121) (lf 811059) (lf 8486529189186280128556)) (node (node (lf 8338730055520019054755) (lf 101166076821540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 128657491845314) (lf 2056381) (lf 136354072559706)) (node (node (lf 846771849111306380) (lf 891813892295540772) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956933029609626) (lf 3350935) (lf 138001998053446))) (node (node (node (lf 11074183301) (lf 138002266783818) (lf 11074183301) (lf 11074183301)) (lf 11585104751532957909018) (lf 16712016101) (lf 119859250413626)) (node (node (lf 119859250946194) (lf 882809985133166600) (lf 119859250946194) (lf 119859250946194)) (lf 869299194036617376) (lf 1859763) (lf 9371927874227233570870)) (node (node (lf 1324114369164197927) (lf 972862191973908502) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 6107603027) (lf 1148555360443547838) (lf 136355146301546)) (node (node (lf 16040468655) (lf 118759605190694) (lf 16040468655) (lf 16040468655)) (lf 140202699612319) (lf 3440987) (lf 1130525562327777302))) (node (node (node (lf 1425566) (lf 1130514570432561222) (lf 1425566) (lf 1425566)) (lf 105565801365676) (lf 1126030764498567338) (lf 1785946)) (node (node (lf 10805829787) (lf 882786900220870668) (lf 10805829787) (lf 10805829787)) (lf 1613893) (lf 17114800375) (lf 119859250413626)) (node (node (lf 10994736881380318609451) (lf 882806692369694746) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 121510599237829) (lf 3293455) (lf 16845832200)) (node (node (lf 483379) (lf 972881984928333872) (lf 483379) (lf 483379)) (lf 15772442819) (lf 3309935) (lf 1130494776672829472))) (node (node (node (lf 14161207443) (lf 118756651139080) (lf 14161207443) (lf 14161207443)) (lf 106115691372703) (lf 16040943791) (lf 139654620758136)) (node (node (lf 12886220958) (lf 1044917586855002134) (lf 12886220958) (lf 12886220958)) (lf 15436669122) (lf 1121531563521933496) (lf 126456722931776)) (node (node (lf 26941055131685) (lf 972886381901168672) (lf 26941055131685) (lf 26941055131685)) (lf 52233044189211) (lf 3244337) (lf 1130500272888872972)) (node (node (lf 30239992635415) (lf 972886383914434622) (lf 30239992635415) (lf 30239992635415)) (lf 1099004218327990436) (lf 3219847) (lf 1130507971080994852)))) (node (node (node (node (lf 1335443) (lf 1130514568553513002) (lf 1335443) (lf 1335443)) (lf 9076626847213796245654) (lf 8781695141208057757862) (lf 136350985551916)) (node (node (lf 1269787) (lf 891802890870751240) (lf 1269787) (lf 1269787)) (lf 175926223028256) (lf 2056437) (lf 7084387493895012302902)) (node (node (lf 6778298373) (lf 101166211039270) (lf 6778298373) (lf 6778298373)) (lf 1810629) (lf 137455329837244) (lf 9371972930014716657754)) (node (node (lf 3288719399) (lf 1071957877390688292) (lf 3288719399) (lf 3288719399)) (lf 761947) (lf 3547567) (lf 138004682408046))) (node (node (node (lf 1140924421) (lf 1130511271360757822) (lf 1140924421) (lf 1140924421)) (lf 103916399648939) (lf 59930564976683) (lf 128655343566906)) (node (node (lf 156136825421850) (lf 909834881834975240) (lf 156136825421850) (lf 156136825421850)) (lf 5033746499) (lf 2007269) (lf 136351656640566)) (node (node (lf 127005875364007) (lf 8560027923010472411158) (lf 127005875364007) (lf 127005875364007)) (lf 14295916691) (lf 3195139) (lf 9150639028225121796196)) (node (node (lf 12819226791) (lf 7305766428382346068006) (lf 12819226791) (lf 12819226791)) (lf 17047478430) (lf 3514795) (lf 1130494776270176282))) (node (node (node (lf 3288473609) (lf 1130534361642156102) (lf 3288473609) (lf 3288473609)) (lf 69823350956087) (lf 7315693613) (lf 1867876)) (node (node (lf 10671579287) (lf 972859992279531532) (lf 10671579287) (lf 10671579287)) (lf 15369543875) (lf 17114783927) (lf 9371927876426256826426)) (node (node (lf 129204361732267) (lf 972867690203217952) (lf 129204361732267) (lf 129204361732267)) (lf 9003002018649834406036) (lf 3522845) (lf 138002265882632)) (node (node (lf 12282388643) (lf 118760410644548) (lf 12282388643) (lf 12282388643)) (lf 59930430971973) (lf 3391859) (lf 1130507970812559392))) (node (node (node (lf 10000416900) (lf 12349243400) (lf 10000416900) (lf 10000416900)) (lf 105015911309471) (lf 140203773452463) (lf 8633913990591875072044)) (node (node (lf 2617548835) (lf 891797398547382298) (lf 2617548835) (lf 2617548835)) (lf 4765294601) (lf 1040507) (lf 9371981922920320254016)) (node (node (lf 59926672416805) (lf 999917875270238240) (lf 59926672416805) (lf 59926672416805)) (lf 52232909840411) (lf 3473717) (lf 1130514566540247052)) (node (node (lf 65424633159703) (lf 8560289157077627813956) (lf 65424633159703) (lf 65424633159703)) (lf 61029942616103) (lf 3441021) (lf 1130534359360454692)))) (node (node (node (node (lf 872488965) (lf 1130507971886301232) (lf 872488965) (lf 872488965)) (lf 12886417590) (lf 1908841) (lf 116560447045686)) (node (node (lf 50031738740763) (lf 101166210138120) (lf 50031738740763) (lf 50031738740763)) (lf 106115691323553) (lf 2056439) (lf 9371783759039157452854)) (node (node (lf 94569074278532) (lf 107764488765508) (lf 94569074278532) (lf 94569074278532)) (lf 5302214727) (lf 69826438225983) (lf 9371999951612480929882)) (node (node (lf 4228243499) (lf 8191246171619522560036) (lf 4228243499) (lf 4228243499)) (lf 1810645) (lf 3342667) (lf 1130494776001740822))) (node (node (node (lf 11610988677) (lf 1130531062570352702) (lf 11610988677) (lf 11610988677)) (lf 9224227824150620029098) (lf 58830516477995) (lf 125357211287616)) (node (node (lf 2214846487) (lf 118760543928328) (lf 2214846487) (lf 2214846487)) (lf 13624713411) (lf 8121147495) (lf 9371981917422762115126)) (node (node (lf 126456052433063) (lf 118759605059606) (lf 126456052433063) (lf 126456052433063)) (lf 1744981) (lf 3293443) (lf 16845537288)) (node (node (lf 1450033) (lf 972886382303821862) (lf 1450033) (lf 1450033)) (lf 7181492323) (lf 3424615) (lf 1130507970409906202))) (node (node (node (lf 3422773267) (lf 1130534361910591562) (lf 3422773267) (lf 3422773267)) (lf 96114251527134608856825886) (lf 69826438324303) (lf 2080894)) (node (node (lf 14966579351) (lf 828753600296828940) (lf 14966579351) (lf 14966579351)) (lf 15369543813) (lf 206716307161192) (lf 8634103149472806371386)) (node (node (lf 129205167055019) (lf 8560036935707285307424) (lf 129205167055019) (lf 129205167055019)) (lf 6375923735) (lf 3309863) (lf 138004279394312)) (node (node (lf 837769598262853778) (lf 118760544862278) (lf 837769598262853778) (lf 837769598262853778)) (lf 13134568226422340206628) (lf 3375481) (lf 1130525562998865952))) (node (node (node (lf 14228299908) (lf 101165404733448) (lf 14228299908) (lf 14228299908)) (lf 140200551833775) (lf 1958065) (lf 9371810775139363586092)) (node (node (lf 11476967587) (lf 101165808386080) (lf 11476967587) (lf 11476967587)) (lf 58829979639883) (lf 2089211) (lf 125358553464916)) (node (node (lf 103915460059301) (lf 828753601907441700) (lf 103915460059301) (lf 103915460059301)) (lf 104576584825607806998102042) (lf 3359035) (lf 137998776827926)) (node (node (lf 105015777091735) (lf 8781650087062056714310) (lf 105015777091735) (lf 105015777091735)) (lf 65428391780391) (lf 3359103) (lf 138001058676774)))) (node (node (node (node (lf 4630618117) (lf 1130531061630828592) (lf 4630618117) (lf 4630618117)) (lf 1531963) (lf 8121032805) (lf 128655075131446)) (node (node (lf 120409073868947) (lf 111063023042568) (lf 120409073868947) (lf 120409073868947)) (lf 106115288670369) (lf 2056419) (lf 9371810780636921724982)) (node (node (lf 125355869642884) (lf 882809990501924926) (lf 125355869642884) (lf 125355869642884)) (lf 7449731143) (lf 140204310388959) (lf 139653278580836)) (node (node (lf 7449600047) (lf 972874287675736102) (lf 7449600047) (lf 7449600047)) (lf 69825364451359) (lf 3473749) (lf 1130507970141470742))) (node (node (node (lf 385055) (lf 134704671522884) (lf 385055) (lf 385055)) (lf 9224227823600260169882) (lf 109412288176132714901618730) (lf 1736788)) (node (node (lf 6375596059) (lf 1044957166320730120) (lf 6375596059) (lf 6375596059)) (lf 14161600707) (lf 1040503) (lf 8486367067296275890234)) (node (node (lf 58827831894059) (lf 1044953870872936470) (lf 58827831894059) (lf 58827831894059)) (lf 186923151433796) (lf 3162383) (lf 137999715434504)) (node (node (lf 11879702701) (lf 828759099868315690) (lf 11879702701) (lf 11879702701)) (lf 15369789603) (lf 3441003) (lf 1130525562596212762))) (node (node (node (lf 12013707411) (lf 1130531064717836382) (lf 12013707411) (lf 12013707411)) (lf 106115691405487) (lf 13503584176538449985582) (lf 128658296356966)) (node (node (lf 532513) (lf 8560081960708442816524) (lf 532513) (lf 532513)) (lf 6912794691) (lf 136905775456441) (lf 9371999934020294885434)) (node (node (lf 1053944579064430763) (lf 118759605141536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16644776148) (lf 3309867) (lf 1130491476795719692)) (node (node (lf 2523172) (lf 127557845844072) (lf 2523172) (lf 2523172)) (lf 125909316706469) (lf 3473785) (lf 1130496975964553252))) (node (node (node (lf 100615985488019) (lf 101165807435784) (lf 100615985488019) (lf 100615985488019)) (lf 9371810785588751548574) (lf 974931) (lf 126455380754476)) (node (node (lf 12013854883) (lf 118757994430496) (lf 12013854883) (lf 12013854883)) (lf 1486246157188972619) (lf 1007709) (lf 9371999948313946046548)) (node (node (lf 103915460010125) (lf 828759099465662500) (lf 103915460010125) (lf 103915460010125)) (lf 122610245001371) (lf 3522875) (lf 137999850569766)) (node (lf 105015642841239) (lf 128108608643271) (lf 100067101294636) (lf 1130514568285077542))))))
set_option maxRecDepth 524288 in
private def p20472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6bc555c0cb008d2a4e2f385648cf72a4454181af09fa13ec27c84f703ea2a2413e828502620a1c05980d901a2004c07680f5060e19ec3e587b30ec302ac3b3467b95522a4c33d816702d21d82554c7650f622a6e05587c884ff06bc13f80f515362a8c06a80cb15492a9e2ea8542954b1e743a3808b0f992a8e0d7804695432a843df80c30f212a8605d80bf0f4d2a7e0c98a72953303d454ac023022d09fe0d7827f008d1df63d880bb0f3109fe28381af04fe060454a803900421df254ac0cb01aa2a543e5879b01161d1254ac11f035e09fc54a8a9901e2032c06880d90166141c0c0816715362a7c028867b061a1f5254fc199153e158c296853f10560c840214a9f833206ea54ec1af153707d40984a99835e04c40fa88068cf7066427d84f9063610d433d81450ab614c42a0804300a21eb41b787d68c5b13f427b813d0c62114c3164a9789f213dc306861108a6182a54ac00b0a0e06bc13f818100712a4e0cc881b0fd61f54429816700a20c84539427f89fa13e454a411f8a0e13f427c811f04fe05040d78a9303022a5607e8162952705044168a7989fa13dc14981f504f9050613f87ef100603bc08f81650a0e13f427b8141007600fc0598a790fb62a2c410818103560a141408a5b83c20a1c54a41419006296c41081a5152e011c08f8a9302ea20540ca84fd09ee03644308a630086150c29a855514ee07840a04a9794b6208454587db009a1d620a0c14104f9296e13f87ef100603bc08f81650a0e06dc0c081ab14b6156402887db151220b252dc1ab14c6011c06c88608ab3063c27e84f7008629cc2a182870a6a09f42aa81e1024509fe549811f02ca13f427b817902fa2054410818d04fe02cc06c80cb10c21f6c53180510086150c29a855514b6200c5398a77050e078413e427f9526047c0be882102f220540c681650a0e13f427b8a7b0f8609fc0d78285050207d4101828705521eac05d8759009e29f213fc82d04fe1f6c295c29501c509fe549811f02fa20843ac804f02f2205440180f314f61f0c0c6816509fa13dc13f827d050e06e42b1852d06220c342958559108a215c0a1801b055a02440034a7d89f613dc5398a6314f9296e0d780f514b604c213fc08b04fd2a560dc8a2b02452a4e3ba811f15222a2c3ed8a9501a22a4a54ac11f1522069427e84f702820a02549c0ab0f852a4628384fd09f206140c481ab151f03dc0b14a8d8bce1502545c0cb09fa13dc0d282970501047e4168a8b023e208414981c2951313f427b80cb052a0a0208fca83102a2a2408f4a8b823e2a0c40a81a510422a260b3816914df1fbc3ba8a03804600e20a0c293105904fe29c8556823f13ec27b86110c0a047c06c839b10c1047e27c860d09fa18045418815027e0504501860908960ed427d860509ee184408f824914de09f414081e1035e069440188210246155429a85431512010c0278758951313b453182f70a3a10e42fd85bd8bda16f2537c82d052a29bc3ed4a8783ee0202542c557008614e42a34a7589fa13ec53a4a8389fa13e4540c1ab02bd29f65068860823f29e43ed8a7d0f8602ec3d58a7f1059046608c800b023d29fe27e84f703ee0a5413e4a7d816629ee27e84fb014929e605984fd09f602d405b87c314ea1eaa53bc0f3024509fe13f87aa94eb018c0544a73837229c602185630bca14fa537c4fd09f629b405287c294db02ac3c78a6b8eea29a6010803894c713ec27c831d063229864278a3110ad280e53184f709da092453081a50c1e1844501841708f5298653084fd09ee0a1406c886109f613dc533c61107361812532c0f50261298e53184fd09ee298413e8497091e139c149847a94c3217424f848f14c20f941f1802b022e003c3c7834b00e529865308a6390ba138c4164a6194c2183c12484ed082e280c27b861094c3127c24783e30eb2218c24f849705e2213c5078a5b0819297e0068013022d17a62f4850294bb13f427d80a8940712d45014a5b83ea20b213fc1f7105909f613f804504f90406234852481ff03fc08084aa815f02540574a598bb2295e2f6856a851b06dc146435989860b8c1ac4a55899612b410a84e8948f12b45234a5381f60052528c0d9075d15d62fc8574949f09cc1d7456d89de146a29dc56d051e14ec2c545f78bee17e42b44a278a06289c2b64a4d872a143a2e8c5d1091516762ee859c949713dc2638524949316a42d7857c948f109427245a78916169c2ee85d08b4b17e42d2423b89fa08e411d81d302b9291652084aa948717742b64a41801e00441e54a3f820a06b40ae4a3d8356056a51dc1a902b928e625783e2946f06ac0ae4a3581ee05dc0ad4a3384c608e2518c2bd060d28be02d806e945b06ec515c5530bca158a11ec4fd048608f2514c4fd04791016122850e87ff0b9c1ff8405095516ce28185b3144f17742f740fb81f203ec2554a2589f20c1a511c4c7075128860308334943f03341d54a1d8192039250dc36309ee283450944eb895a13aa50cc4ad098e13a250bc04501cd285627b84f909fa1b7a509c74f06de1d52508c0cd01c9283e15a82e6941b03341d64a0b8a060a342f585ed0b1128262fc85e8940f06b40af45b18bda16c2502c4a90936033c068820c9407135c28c85d7140317e42fb49ff80d6028a4fec4bb09b127ee196832f002904e607e81a90271) (ReplayFast.packedGroup 6 0x2b9615a82e495c703340734ae182fa280a56eca8b0f652b4607e81a902c52b1e2af8007158316b429b4aa98f4e145c3d54a8d834604c22f5c5030bb217b42f54a2d8b8a15123bfc4e30435176e02d80848ad712d426b41cb8efe1fca05bc4fd09f202dc31781cb0c7213dc332824d01ba0a3c5468588839702dc0e5856b0f6e0a543da456b945a02da0e5c1cb00f202dc27c84fd0c5e13ec27b86650946125c12482530c3e083410a829f0cc615ac06380a48af317742ed456b89f213f431781c709ee199425a850709da1ecc26c85d90bda15ac2bc81d9045204240b3813b030218322f1c547008515de3db8a130f3d072e27c84fd0c5e071c0ed8aa909f213dc33284fd0c5e071c27685690bf215dc113824d0c72072c30f85730b1e178c10a8663054712d426c40b789f213f431784f70cca141c05b8249049a094c31c861f0546085433184b5038e076c2b9858f0bc61362554c79d0a37284c3da40b789f213f431784fb0c9613dc33284ed097e0e6c28d85fb0bda15e405b459b8bda166a546c5ed0af22a3254bc1c703b52a3627c84fd0c5e13b405b4a89860e20ca34ec16310111a3614384f909fa1a745448a148ceb13e427e8a8c8cdf13dc27c84fd0cde1a341268674951b1a7436046f389f213f453b8123156e1ec235dc2930f691a7627b84f90d3a092c12986f28d3b13dc27c86bb049a1a72544c24f0d2915960a4855d0ab617542f385550aca2a1e53b824f037929fe0e381d894eb20cc18d883894cf03441424a2d818e29ea509c0cf14e9197e27d84fd0c0b017405341cb8396094c11340b7838e089a04bc1b7049213ec24f849709da13dc27c84fd016e047c10181930c221804302860d152e2b9422b840d082a183c20b8a31096a025c29cc1c7044e15dc2fc85d709ad025e04b8a71009e0144563451d8f6210d43de439f94261cea1cec097073e1efa05bc4fd036613dc28e8281016e141c0db82a9073a13ec27b8a0c873b13ec30284f7073a184228ec0b709f613dc06c8a6710550e761cd882a8243022c3a140bb863a0c6456e40b7836e02dc3bf81b315122b4c27d860509fa180427b861108a2092427681c703b615cc2b4858f0bf217f42bb8225044e063404b8a71073a147205bc0b703662a245418ad30176002432f8120817702ec29c865f81aa2a1a29cca83016e06cc5448ad3024304843a1852b8cbe1f22090c1b3031e13dc27c847107d628b455a40bb816e06cc5448ad30176063c0908a8309f613dc27c80110a5611c418383eb01a200e455484fb09f218143068a7105ee2b02295c011016e06cc5448ad30176063c0908a8309f613dc27c84fd05020a1c302860d14e60bdc238830707d62b0440740bb816e06cc54484fb09ee13f4059828503ee029405d40b789f21834295811f031e048454184fb093e125c27c8a7f0a7202da05dc0bb0f2202d43c940b781661f2405a80b70f6229d43cc4a7f8a56047c5418a7f151a2b443be4a8d831e048427d849f092e13e429cc435152e0fac29ac41514622b02295c1b70a5514c60a28043151a156a295c52b023e1dfc5708ae30a620c6c18f8ada8a63047c3bf8ae10a562b8c02881930ab21d0c02185410a8e14c429c85930b8e14d40b48af10e6514d608f81930086150c29a85550a8214c42ad80f309fa13dc0a2843515b60fe409481e114e60a1c13e4af183260c343a7843508ba0fac1fc874d05ce0aac17e4ae380a213f427c8ae30356058c009855909f613e418d8321060e214c577c0d9008d2b8e571831b063e2bb404587a495db13ec27c8a3101161e8a575c4fb09f2203c518880c95c70144296865f81161e62296c1930086150c29a85550a7e14b42b18ae28a571dfc08f8193040613ec27c849f092e14ac5698aeb0faa28c420a87d3063e0fe432f85590f9218b45384aeb83260c6c021853f0a8614b429a85630aaa2bac3e48559835613f427c815f02c60594076855895d7064c571c4fd09ee2b8c53b4ae994ee049c1fc880c95cf17542aa4ae5893e125c54b842508192b8606a81f7010d2b6e27d84f90e9e28c43a6477f84062b6c06a81f70102016c3bf452b819614aa56fc4350ffd2b6e1018797023e2b7c0c984fd09f22b6c3f881ab02be2b3c0b287c700a202dc5384adb84061e5c56d8ae10f8d2b8e0f0827d050e06f2570c08b0e812b7e27d84f906360c7c56ec7ff14621ff256dc203023e032c27d84f909ee2b6c1d887fd100228c43ff84350c960e6c3324adb89f613dc1ab83b110012b662fc857695af013c025830d0e652b5627d84f914620c343b64ad380a2013c39e4ad181a229ea05dc0b701761eb2549c55b152606ea567c4fd09ee128c24b80cb1512083c1424acd8ffe0fe44234a7194e206ea565c1e114ed2b2627d84f90f5e1ef41fc8a310f752826245850314121732563ca1b0e792b1606a8ab310220dbc05f8ac30086013c3a14ac38a82150c29885350b261554092800505f52a9e553855495831ffc3a78ab5009e28b255fc53f0bca14f255ec31b063e211a55dc5351573150c0214ab781da058a55ac0f302492ace27d84f707612ac627d84f906360c7c556c81b14622062552c435055e0dbc1804a9f82d2012c54f467b9462212a13fc4fb09ee0c8450688108407047c13f867b0a0e13f427b8aad055209f41018aa4955f1eec51887bc955b)) (q (ReplayFast.packedGroup 6 0x11542e7429f808a13e427e80ed01e6058c3cc402f8036035c06c879f0c0a1e443cb80cd0f260134017819b0aa617942b1829f037a2a3a14fc0d7003603343c9804d0c0a1e443cb80d90f3e066c05985570b5a151c02185550baa16042ae81ef0f3203cc11182570292115c58641ef8c0a035c3c880cd0f2601140ba8af4805f066c059804509f613e427e8ab70aae154c2aa85ad0bca17542a385630b02010c12a82230f32058c0af801302ca0c1c0dc87a50f360c6c586401b8946125c03c808b168a006c0f7824903d2084c2f6802f0742012459e81e900f20a7c0f4819b008a13e427e82b10446096409180ed01de058c3ef878084b302cc27d85550baa160412c839b0d450e860f485ed0336092403c860501662cf406d829f0ace03bc09185570aaa16b42ea85470b02010c1d082588c2713ec27c831b063e2c5214fc2490c0a13f406d882b103a0a7c34c80950d1d00be0458b45003607bc0f480790946125c12482130bda066c0278697005e2cf4430819b09fa1f9440882230c251f96059804509f613e427e816302be004c0b2830714e60c6c429402f833607a402786970bda18140598045005e0ac43f2851706422c4a3f2c4f909fa29f458286f382ca057a34bc04509ee13e423883eb0566049a2f6c19b0c0a02cc0228b470de6154c2aa85e50baa158c2c082590a2e1f0c23b87b3009e06f22b3c0450562088c3c08567053e025434c4567900e2bec3f242b189f613f434b869083df18140f787b701161f3c5a2869d00f2128c24b8213008a079c5a8801b16a6208c2b382b1107217b4547804f0a6d17b627c84f7008a11c427d849f092e11d42f68410856318143db869d00f202cc02284fb09f2067419085cf151e28ac09285570b5a151c02182b1009220cc3b4836f02ea1b8421a8808945713ec27c83f9106217b6518883306de18ca2e7c19d009e2c422b3c69d0166011427c84fd053e2a3c027818f0a6e20e41908a7302ca057c4048a9f02ce1da450187e68a6f063c02284f709f211c41f58125056728ac0de41ef808a01e404581e716a2006c5a28605159e1eb457c81ef031e06543e587c903822a0a0f7c0b3008a13dc27c84fd0f9a0a4c3e5804f03de1f6c23883eb037a159c2ea8555024a2ad458f428b82c61f220f7c7cb0642156429687c88037022c03c8605008a2d3c0f3801b0f6e2b3c3d641e7819a03643e7401b808a01e40458b4f16a20a1c5a284a3092e2be41098b530036063c0ce8b1b151d006e5a981ef03ce1a7402a828b024a155c2d682b110660c6400d42b189f613e4592428b808a13dc27c83eb08e220e41fc82e91061006e05984ed0a8e14dc021804f00360a2c003858905620acc2f685cf09152d4e27d84f906ae20c4518883306de1a8a58dc47710712be65a2808b00f2011427b84fd159e09f40f0802f031e067458d87ca805f01545a987d5063202cc59085570b5a151c29b804315a600bc1ab87d315f203bc17282ab000d2d4e27d84f914620d5c3e94b51906a2b3c3eb4b4f968a01e42518497049207a41098b4d89ee13f43118b4b849a184a5a4c16502852d1e3df80cd0f591a5e27b84fd07361a5a5a2c08b00f2181402284fb0946125c27c87af0f8e2b3c06682130ff220045a28b1906de1ffc51883570ff92c6627d84f709fa2c64125824f0d9d2d1604587c7019a200405d804500f22b3c3fc84a3092e084c30287af016613ec27c84fd168a1fc40b1815f0026059418387ff06de1a640e087f3009e0644539469989f613dc27e86990dc6094c35e4b4581161f1c0668801008a01e456787f90c0a1ebc27d84f709fa088c5a286c307361af25a2c04500f2022c3e38acf0ff2065c066880101762d143f9829f0fed2d16059804f14e61f760b2816902ce1d8e3b18a030fb91f7e3b28ae10fbd2d0e0e082a49683088c12a401b802e006c3b48311105d1a7602284f909fa03b4079869c967f037403c860501b62cf627d84f707512cee05587649673205457d87ee966f211c18482f310752cd6186880e9667065c0c688169663011427b84f9062e0c6c4258861165f10242384b2d886a214a05dc4fb09f202ea595c19f10292ca614481bc8fd713ec27c87eb14620d5c3f44b2789f613e44198b2594620d5c4184a65808a2992591c4fb09f228c418387a3056e0bbc3d04777808a13dc27c84710812100c3d182f10f51100e02284f709f2100c23846058c0a1dda55bc04509f213f453b8123156e1e62302c0c709f613f404586049643011427c84fd14ee048c58fcab70f912c761908a62954f2a9c0934b1b88ee1f6a58cc4fb09ee13f4353824d0d212c5e23c885e962b1f5451887d29627010c12c85450b8a160a588c043161f14fc2f2856303792c3623b87aa8eef284c32f8776961705d43ad4b0989f613e418c831d0f4a28c43d14a8f902e07a43cd4a6789ee13f40d28a668fc31a34360455f8b5a157a3c0c4f909fa1f84547880480b71e04408805b160d2c1658287c295f703dc57d4b0781ae020a582c22310292c0e08c811b01ee0612580c1a10fe105d627c84fd02ea057a55fcabf00852bfe07b811695fb2014111881695f713e427e817102c12a7607a8a9c95f3013402487cb0f8a2b843af4af781561d8a57ac0ab0eb52bce27b84fd01a20694140477989f213f456846058c0a1de2578c4e306c1) (ReplayFast.packedGroup 6 0xc3402284f709f211c420480dd016613ec27e82a50cda0a241118a730d7a1b0417b885505e2211a34ec0dd0a0e025c152866d0512180a336c01b008a13dc27c84710812100c2bbc83705e220c22a8c289044619b2017c01b0c0a011427b84f9005e0c8418c831d0516298c238840903df211c05dc0ab15a900be1cc80dd0c0a006c3bc80b3008a00bc10180db0222010c29f85e50ac61de405d8b2901ea04c40fd8822805f0e6406e860500361de4059802f01b6044402180bb0a7e17942b18b291046049e0fd8a6482232ccc0c888088177010c538853f0bca158c594880902ce1f9a017c0d50036022c3bb401b816600bc0f780d50192006c09387c70ff2200405d804d008614fc2f2856302222ca43f9411188ee0442093c04509f204440f780c9005e13f42a881270fae013423b881d051214dc07680f302c62042093c01b008a13dc27c811108e20fac0f780c90c0a02cc27e81270f5a0134145857702c603b422a45778f6203cc22a428b89f613e418c831d155d049e00d804509ee13e4088847107d607bc06480b309f6049c145840108aa0c6418e8b148803013c23b87ca8517011427c84fd01da03cc14541278aa2006c02284f709f2044423883eb016613ec24f849709fa0134200841708220b74518857701da0004079816315d60c641b780430a82150c2a285e70baa17142a585550b5602640938253074915de22a81250632154c2f284770ac62ca440d4401809a154400d8111016611dc200857700860a245874401808a13dc27c847109fa0c6418e8401051214dc07680f302c62baa200c81f080220622bbc11108ee11cc40f45518036011427b84f9022211c41f581ef0192035401780b30f9e1a7441a804d08aa0b9e27d84f906320c7441982b1946220c200dc04503de032406a801b0562066c0c781950aee1f3c4048a2b102d0ac602281ef0192035430287af0f8e1fe40cb81910fe21f7c3f9411183de035408881eb83d606740cf87f883d7200c0cd883882230ac40f780c901aa00bc059804509f213f40f588030fb620e44308a63008614fc2a185e50baa15442aa82e7102a058c0af80ed01ee05943f7801908aa048c08881e1083620b442e877f10c50b9e30287c30166298c02185410bce156c11180f30286059453641eb856207bc06a802f0c0a13ec27c81eb100220d43df82e71022088c3c0831b063e19ee33d88528f030b9c40880f3016613ec27c80430a82179c2ad8149086a1a8e42985cf94620c1c42582b705de2102173c0b3008a13ec27c84fd02c6004c076830710a60c6c22a83eb07f20b9c42541eb856207bc06480d50a0e13ec27b87e5054a07ac53e86a30b9e1f1c3fc87ff0fe6145c54f45cf8b9e141c06a80c9054a011427d84f709f213f407680ef0d3a058c3c085170f92203c54fc28906de1b8a2e7c3210166010c2a185d50aaa141c06a80c9054a115409183f903c22adc28b8a9f0b9e1f541b78b18956f0fac02284f909fa20c4404816300260baa54fc5170b9e0a2454f8b188b9f0c8427d84f70dc6173c54fc36f103529f60f780d501920c8430280b314f907ae0f780d501921f941908605016607ac53ec7af0f6e1eb43d982890b9d1f9619082b10c0a13ec27c87e5016e1ebc53e851d14620c1c3dd8a8f856e2a1617787b894fb1814059804509f213f40b1801301da11541f583f905ce1eea3f2c321056207bc06480b3008a13e427e80430a8617542aa81eb0fca1f1c3e48163001e2c840f080848fcb0c8415880b3008607ac35185450b8a16ac0f780d5008a29f428b87e506de203c0ba80ab0edd29f60228809145705d405587688fcb02cc1d2440d85d211e420647df82ea2bda3cbc51706de0e92351c04509f613e427e82f5060e004c15b81630d2f202c1778aea83d70c8415880b3008615142e285830a82179c2c981ef0192035427d84f903d628c418382b7061a1a5c35180ab0ed91a8e17780ab0ed51a5e3e9868d85de1f420f5c321016607ac41985ed86de0bfe21a82fe83d713ec27684f709f213f428b82230d9e096c36f836f06da0d9c219842d0ffe07ac0f18a08853f13ec27c84fd053e1f3a2b3c4350d990ac60f780c901aa00bc302804509f613e427e804d009e01243d687cf0fae1f6c3e5875f02ea0c343e4829f8faa088c21a836f0d9907be017801b0166011427c84fd0f2e1e9c14f8b0903de1e640b1801305621eac0ce856708aa013c0248b0b0f35159e1f583f905d61e8a158c01b005e1e9c27c80450f2e2c2414f80b309ee11c41f583a108aa063c1584455950a04920f7c01b005e1e9c5848797053e02cc02284f709f206540f787ab08e20fac09285570b5a151c02183a1809e0ac623b879a83df006c3cb8195005e1e9c58486050f2202cc02284fb09ee13e459187a506de10d438b85170f3e2b3c3c9804d008615042f3859305fd00be00d80d70f2e03643cf80cd0f26128c24b8213005e0a243468b190f362c3414f819b009a02cc0f785570b5a151c02182f7063e2bb43d241ef833613dc27e81230496093c318402f8036035c3cb829f0c0a1e4406c879f033603343c9804d0946125c10980b3008a13ec27b84f9005e04941f582b108e21e6c3d583f90f4628c43d2831b008615042f3855b03de1e64111843502910ac614f8793009a1e7c0598507036e0a9433a85370f56))) (q (q (ReplayFast.packedGroup 6 0x36c204811f0332010c2a085e70ab613ec27c836f03de28c43ea87a501561e243b78ae114d2059434641ef86de07bc3e94409805e006c30280db14f2016c02280051049095600d802f00b6095412bc4fb09f211dc58e884b166219b212ac01b0ef2016c04880d50126065c11180b309f613e402185410a8a179c2e2855b0b06100c12a884b10c2051e3eb8a310156214c3c58773086a29a40b2814684ab024c0cb822309f613e41b781e70a2e095c06f87d314620a7a0f3c4fb09f22982049c4fb09f220c441a8a3106de20ca048caeb06de204202dc67704aa100c00d877909f613e427e809100b61b3404980d9101220e43ce84351065024e27d81e7012213e427e805b0d9a13dc367840908060b740178605093e125c06d811f08a61dfc365405b83ce024c02d41e78812095406e81e68cdf20240cc883888130954204840300361de4059807901aa19bc40488390332010c2a085e70b261e7455288328f3b095427d84f9060e1e0e17782b7105d024612a809100b6037406481e78196079c297c3570f3d016e02d80d900b60354017801b14f21e741ab882a80b709542048403005e006c3bc80b3101220e43e781990156010c3c187690a822b8453485e70fce0594297855b00b51e5627d84f709fa1e54367809900aa2aa23cac2230ce11e0628b825a8d1b050c0a380f10fde1fb421a87ea8cef100c30284fb09f21d8454783068bdb10b421981e48aef03c45a4425580361de412a86770d1a006c3bc83110bd9095620185770ec2006c3bc84090166184c02185410bce156c11187810286059412a47818806006c16e802f008a03b424f84970efe04ca12ac4030aee1d84111801b0ef210240598613008615142e2858305ba00bc022849f092e09543bfc4790815095609b81c303c20a1c12a476b89f613dc27e86cf06de0d5c3d2476180361de4302851d816e14743e14301886a0c02351c22114111a3600d87790f92181459d87b08cef032406686718f320d5c4084613832e2caa2bbc2f506120c342bb45ed85de202a2bbc6050aee0bbc3dc876b0bda02ac06487d08bdb0d5c3d045778aee033433845778d1a18142bb80d70f7e02ac3b945778c0a022c3ad80ab0f21102620182dd0c0a0c7c18e81270f86218418680cd0eea02ac3ed440388ee00ba0f3c1e7106a032c3eb41ed94f220aa017c02f03da205c06580d50aee1f2a0f6c01b005e18143d9804503da2ac4410800510320c7418b881d1036033418687610f9507b600d8779005e20140cb86050f6602cc02284fb09f2010c2a085e70a96156c2c981ed103228c440d8003000a208417cc43505f9001627b84f9165d000e0cb82230006001404c82f9029107b600d8779005e20140cb80b3008607b4178881e83db15142e285830c0a00bc3d9801b01660114201882103da1f2c204881d01ae15de045879a88131de44028197044613ec27b84f909fa145c367825b06de078440d830704ff004c09841ed819203343cd812186ae2072017c01b008a13dc27c812108e2100c20481ed005e0324066827f0aee0bc442f83570f5115de302801b0ef2064405980430a82179c2a587bb109620343d1822300aa0264538836f02d22b54423427f84fe212c4268319166d09fe18e82f110bd00be27c84f7008a048400d840308e21024017827e83db048400d804509ee13e42388409080600bc0f6827f8fb20bc43e941ed8242006c02284f709f211c42048403019615da090c01b0ef2080c088802f0c0a02cc27d84f9024207b43e187db160a032406687ab10c2015453180430a82179c2a5809906de215c5188357109d07b6302801b005e080c3bc8111024213ec27c85ed04fe10b421a84330c2619dc0f687ad168e1ef40648a310f220d5c3dd467789f613e428b8671019a1f5451883070fa60adc346467189f613e4351461389f613e430983210ced07b627b822309fa13ec367802f003602cc27680430a8a17142c1825b03c219c406481ed071e0ca40f246718ef2141c27b84fd14ca1f140c081670ce107b659187a483cb07b40f28a0884ff02cc3e487b104fe032406680430f3220442a285c50b561e5c1ab8aea8bdb13ec27b84f9016e17b43e480c9019a1e64408851706ae1c5c1b78aea8bdb088c2f64677863e033433d466d9462214a2f6c4f909fa18ba090c7790166079c3e787b71072202441a80c905ce1e7c02185410bce164c2f68b2680b7006c3bc880909f613e400c80f1000e05141558435151100be06e801b0ef202cc0228507005e0484101847b054a044402d81650302061407a830d0266101c0938a730512022c3374127957a213c18b885680b7181400d87790166022c337805b0cda19dc0b3812680b7016c3cc467782d219b2337c83501ae1e7a336c4f709fa0a242a8866f14e619dc22b87c2824300bc33681650242059c0b481268d3b14fc021412780361a7406b87ed024e20aa3bbc30d10651a76045875b15321e52090c01b005e1de440880d702421e62336c01b008a13dc27c8471081200bc3bc80b30a0e1a740c2830d0cda2044406880f01b20c5c0888a708cdb006c28387790d3a0614186804509ee13e42388409005e1814059818d0efe0364336877705121eec3de831714e51dfe00d804509ee13e423884090166212c429831714e11dde0c6801b0806141c3bc869d030a) (ReplayFast.packedGroup 6 0xa7c04881e5012605f42978199163a02fc021853f0bca14f41558203102e072c09342ab8126096e00c81978346011a0bec0bf044607bc0d1843309f613e40f783070026068c0cb8b1d008605f42a285470a2e17142d685830b8e096c23081e107d604d20becb1d032e010c29f85e50a7a20840be81cb82d2005a049c29f03ca02440f785510126012409381a50865024e04881e5053e07bc2a8852f09f613e418382b7031628c458e80bf0126069421682ab07f2072a049c5650125154627d84f9060e0adc518822309ee13f41b685170c61072e0e587f6885b14bc41887fd0a5a206214fc42d03ca13ec27c829f0aa206ac183878301251596177882e8aa30a7c0f284fb09f213f41b3452f823e20e214fc1e509f613e418382b7053d10ce18683a0885b024427c84fb03ca28c418382b709ee13f41b68517012a1b521b6c84f05de21121b3c16304ff004c1834017802e00d20f2c36f01222c7405f885703de14bc40781e5106606bc0d2825704fd07961b7852f101e07bc0c5809110ae0d9c1b68b1d017e006427684f709f213f411185170dbe10b421985510346206c02780430a8a17142c1825b03c207942b2455181220dbc42b85170a5e203c11181ef031602fc00c87ff01e615440f081e90acb021c337455184b616042ea8555024514be0488b1d017e07bc0c5836f0342206c027877910ae06ac419851708060fac1748acc8807010c2a385ad0b8e118212bc04d009e095c3ea427f8ffe14b440d41a795960a12048c4fb09f209fc2e7827f012a214c0f7818b034e06c40d981ad103a200441a8811009e03cc05e84031096024417b85651429024622a83eb141e11cc0484403862e11541f8847310bd0ace1598a7688030a4c415427f83de0dbc27d84f904fe28c41848473080220ec179884c88030bc4177884285570c7455d82aa8743013c0248766855715541778ab50ff50a7e1b7869684ff11ac239885505e2211c50782f31079095e545881a83df0064023414782d2154205dc167012d016e24f849709ee13e43bc802f835a11c400dc47308210066302802f009e012400c87b30eba0c3423b8760803302ec27e84fb0d8e016c065801b005e013c00c822300921da43bc8afd062211e4090c82f05e620da00cc01b00321de440682e505d20ad4203880b05e6204a05dc019005e013c0248ad501761dbc40d831108f220f417988548177016c1b7802f019a01243b9804f103a0c4423c809190820bcc42f401980b6033406580c9005e012400d877909f613dc27c84fd0122006433880bb04461b343678121086a145c0a381ef0f4d048643083570f5502ee29788348033024402d80cd0192032c0178049009e006c3bc80bb0242049c11181ef028e0dbc00c881c83df0d5c0f3c30d0ee505f61868774828f215c42985170ed5006600d8779005e012402d80cd0176032c09382230192048402a8091007a0abc1b788610ee610d400c8ae10fd9049e41a876906de1dda090c66f061a1d6a05dc8110eca0dbc59a409180b60334064802f009e0e8423b812080b700bc027804d00361f2c02d8a790f99016e017804d00921d7c18687d500b60ab418887d080b700bc02680490ebe0c343ea801b0ef21f2402d87db086a013c3e5803d0f9e0a7c11187d701ae1e4c02a80190f8a03d40be8a94803300640788ac70291016e017804d080100be00d8605008a13ec27c805b005e1eec51880050ec100be02d802f00361de40598045012202ec06480cb019a15dc12b80430a8215142f385c50a96156c2c985ab024e001427c84fb024e28c40a380db04fe015404c82230bd9036e3d580db1071051e4048aeb10221e5c40a41278f46203441880db80aa088c04c40bb8806036c06b80d90122016c27d84f709f213f40a381e7017628c43098a7504461b3c366845701161f6a05dc7d30176049a0f3c1470806011400d805b01b603642bb80d7012200bc05984fb09f2010c2a085e70a96156c2c981e703de28c413f80550132088c59f87ce84ff1e7c3d28003060107be418822303dd051e06d80d7028d036e00d877901b6100c022805b0aee047c0cc802f14f2201a06dc403003600bc02d825701221de4059804301b629e408f868d04fe13e427d8a310166010c2a085e70b2602441558301104d1a3602d882484ff006c3bc880681b715142e285ab0a82179c2c9855b0a9602cc27d84f901b6079c13f88310cef28c42f6c2ff106509fe27d84f709f213f411181ef0d9e1b3451885171659079e3ed883914da088c0b280990002050a06dc8091022205428b83a48123016c017801b0ef202cc02284fb09f2036c06480cb019a024c2bb809104ae010c2a085450bce17142a5855b0b26160c201827f1462079c337822309da0e3c12a885306da145c50a85ed04b519be3d3836f0f49079e430836f03cd09fe3bc8091044613ec27c884f10960dbc28b884704b60c1c0f0827e8c271eac18d87a48aef15dc0cb81991062001441c45778ef2202440680050c250aae15582e48a572bac18d88148813184c33740db967a036a12ac00305f107be3e980ab0f0e1db45708a690aee1fa20a3c01b0ef214aa06dc60500361de4017805b04ae02cc048825501b6102408f8199008615042f3855b09f613e404a81ef028e212a0f7c0950c0a006c3bc802f00b6095c059809104aa)) (q (ReplayFast.packedGroup 6 0x13ec27b81b9015a0fac1b6864d037b13ec27c84fd08a61b3412681bc86db0ba442741b980b6015c00c81b5008d02b6021853f0bca158c27c84fd015a11540f080ed163205840b281b8824302fc02d81eb0086150c2ea85550a82179c2ad854b00060b74090836d04461fe429783f915690db624b849f082a00f427d84f709f213f436686cf01321b2c000845302861e3c1b6816502d200a401c87748243016c0f580bf000613e427e81210ff2202429783f9073b11540f2c0ed02c205945384121807a016c24b849f05ba105427d84f70242200c04984331001048601e805b092e127c16e8415017e07ac02185430baa155429f85e50ac6000c27c84fd024229c40de8165163205840f080ed0245048616e84fb09ee13f440a8ae907f21b2c129871280b702fc02b805b073a2ccc29688310ff203cc0f28a0f08e60482296c0430a82179c2ad854b000600f427d84f709fa088c36780990002050c0b2816902ce1d8c216c0430a8617542aa853f0bca158c543439d80320e740938808873b02fc00180190322010c29f85e50ac610b40de8b29050e03a43e440bf817a02d41ce80be80b7016c02b8b33000600f402185410bce152c2ad852d0ff2088c04c80010fba050a296c5430baa155429f85e50ac629dc55a81e107e211cc0de8b19106d016e16e805b05e211cc409400380ae00f400c84fb09f2000c2a988210ace14b42e7c577100a160621a864a8aef06ac023456784061fcc41084fb093e125c16e83f9082a19222b2c30d0309154e0018461803201560d980468007015c40b80bd000620840cf80430a8e16b42e380551032205c410819f012620740c9c51708c20fac174405580ae205c05e8003007a015404981928007015c40b80bd000601563bc80548007015c40b80bd007a006409480430a82179c2a5855b0b26154c2968127000620122a9c057102e02f416e805b00ab01544024551844607a4348452d89f613e4556451595662072216c019024d064e16e8497093e105427d84f7102e1fcc410881d0a2e0fe4389405580ae2ccc02185410bce152c09d803d00322bf404c805300aa10b20a0c1eb03260502216c0830f35103627d84f709fa088c28b86ce84b7010c216854080af096c02b440189f613dc1d884fb09f213f4425881110c228c4111856710a502461d8803d10c22044048885307eb0abc18042b1906219dc29740bf817a02fc41a405780ae06940f74175803213dc0d284fd05020a4c54587cc815b2a9c0214057807a006427d84f900ae05d423b8a75015a0ac20bac057003213ec27b817505ff0ec441a417580ae00f400c84fb09f202fc23b81eb0a5e010c2a085e70b2602b44188a311066011c0d082fe815b14bc3fc84fb093e125c27c84fd05ba0fe420a87110d96011c0d08809037e04f433c4057807a006427d84f700ae0ec427d84f908ee2c74430831f063619b42004057812600f400c84fb09ee13f423b80571002200c28b86cf008e088c5804057817a11dc0f5804300ae11dc24f84970819015e0f5803d003213ec24f849709ee13f420a840100ae0fe436587130446145c02cc3f71021015e2a085e70ab6152c05e803d09f613b427b84f909fa21840ba822301e61b34367809902861b2c28a805900ae059422683f514121e3c0568a6a8867145c17187128007000c17d442d8bce164a200c4fb09ee13f4425884f0a2e1b3c111880d07ef068402342ff85fe20221f9c76902de20221cec4fb09ee28343e7419d89f628920c9c193033a1fca18bc1e9055710d434a429f89f613dc50687ca84ab13ec27b8a0d0f9205bc3af41ed902a05bc3ba41978a96156c2c98196800b06c400241e785121b020f2c3eb08a9065e05e825482fb13ec27b830d141a2a6c3b2403d812600f20bac5430baa155440a8779100609240f5801909f213f459c81a101de058c091800f03c207a404087aa82930b7418b805b101d04a60c8819b0fe5049e0d68046812713ec27b80190761024604980bd0121024e02481e6812321840cc84f909f628c4425831f008614fc2f2853d0122207418681cb0ee5024627c84fb14622184425831f0332010c2a185d50aaa096c43081991096006440080f307f204a40f081e9010e1e9a01ec093007a13e427d85ce807b024404988610032214c093804d009e01243eb881d0ee62a2c41a816f102210d41118197009e2074024877302de204401e8861100203cc0a4855d0baa15540ba83ef162d05d601e8ab482df06840ba41278122024c43088530636049c41a816f102210d40be880103da080a0bec091012621840b78811011e13dc27c84fd02fa2074332852d073a18ba0bec01909ee13f40d28401050105be00c84f709f213f43bc81ab150620040b18285050205940ce80ed03c20a1c09185570aa616b42f285470ac6010c0dc80b5103a2a2c3eb41278122024c430831b017a067c02185410bce152c2ad8593024e1de412a8810824f02440498861063602f40cf80430a82179c2ad8801024e204421a822301e60522093c09310020244430831b017a067c021836906e2049c40e819f0086150c2ea855509da13e427e8a7102ca058407680f708aa048c3f683f707e6078c0b78a08824f14fc2f2853d012613e427e81a102ea057c3b98165002d024e048801903ca0a7c049817d0556012455181268557) (q (ReplayFast.packedGroup 6 0x13f43a087450e7a1ce414481e90d1d024e283818500021d0c0498744816f039405b40c180021d1205bc4fb09ee0ec40264093800213f439e81470e6501362838019054a000427d84fd0e861d1439e839f0446044200cc0010e7600043a48019007f00043a74019803200fc066804d02de024a026c4a3092e02dc1098477009900fe2518497016e084c23b800109f613dc3a087390eb20e7c3aa81e9007d02de23b80190192035c0008759073e1d5439e840d0e8605bc055873281270004040c73301561cf202dc2230555013600087430446013200cc3f70031016611085131411015e55f803480a700043a4404d800213e427e87410e720c5c3ac403f8a2e1a9a01dc4a3092e084c00084fb09fa1d0439c8749073e154200cc00308ee147400084fb09f213f43a4874f0eb2088c21a86cd15660e7a001c74300030164001809300b2014c001800109f613e427e80190f6206ac1b34019818200043d987af09f213ec0298a3105ea000c05b849f092e006408f8415159218b4305830d15210066026803b007e000c00c84f70101014e02c80c1009a00ec01f80030002006427b84f909fa1ebc3d98053150606ac0b1816505020a140768a5a80a70004026803b007e000c00c84f709fa014c02d87b0809b015c00c8a7b00060134049c01909ee13f40d7828503ea00043da404d81260164026412195e6299c149820e809b013c026800300022b743d640938032024c53d84fd0006006427b818b050200043d7818f0d761eca049c059018200043d987bd0f5e048418c80930f7d04860008003003213dc27e80430ab2150c02987b10baa06cc2aa81a68183000c00080190946125c27b84fd034a0a0414282930a36083a001c001000601643db400389f213ec0018a310002006427e80c10f7602a402e87868183000c27c84fb003213f406080a901b7004418340c180022a3c0ce405789f213ec51880010032067400882b714ba1ee417787ba807b0ec44294003807a030401e81eb00ae016400080190f86014c3d987bd0f5e0c6c06d8ab30005036e027800109f213f4021853f0a8617942ea85630aaa036c3c881e903ca048a06dc04f09f213f406d800f02c205940dd40db8032020a060c77900b2014a020c0410f55026640d8805086a208201ec0010032026401e805700b204a4000801909f613dc3de87af0762000400c81270f6203cc05b842f086e1ecc02784fb09da13dc27e80030f7e0a2c22a8043085a150c2ea855514e229dc09e84c503c61b3c1b583651411026600c8a7b00020bc423987c080af000400c84fb09f213f404c805714620c1c3dd801101510266000801909f613e402b830700220adc52e8a8480af11dc00c8a7b00ad016600c8a7a80af00641fb805380021472020c4350f3100f60028a7b0f75000e06080c50f4e284c3df4001803213ec27c803d0002013c001804107420c3412b80550b9e047a020c003000201340ba4003808200f40008049000613ec27c80530ed214bc18685811065014e27e84fb007a036c020c03d0002013c001804d09f613dc029829f102e2084020881c80a7000402483f3000201240268255000607b400c803d09f613dc02c80418a2e1932001c4770002013c00c84fd09f600f400180db102d000601e801900ae000402080530242047c1018091063e15dc04c852a82431184029411185121af2029c001003213ec27b805305ce0bfa06dc2230c4d014e029822309fa00f427d8626815b2c6434c40538002015c01e801900a62c7404880ad063e0c6c55984fb09f219ea056c50709f613dc2978861141a0a943ed82890c650246558882080a7000400c812700a62bac18c80931021014e18e814902fa2042001c1271009000602b803d00060004029811f04060504048809989f6127c24b84f709f213f4313864d0c96114c09e84350a6a1922048c0570002014c1018141023e000c01e808f003213ec24f849709ee13e42bb87f10c9a192c2298649082a0b745758ac50efa2b0c021408189fa016e0d9828503c20a0414382b280a7006402a80018006015c01e801909f613e405f80530ef2044402185410bce152c2ad859300b6020404882b1022202fc11180990002050c0b2816902ce29bc20684008123020402d80bf0006015c02987790222010c2a085e70b2614fc2f2853d007a024429783f510660c340e587688123020402d80bf0006015c02987790222010c2a085e70b26156c2a5803d003213ec27b8223013200040a1816502d2059c537840d0121020602d805700a61de44038081101a11ec20382e88103014c3bc880900b602fc00180570222010c2a085e70a9600f400c850709f613dc0408b190d320a9450680870f2902063bc84fb09ee07ec1d8867080b7014c0d881ee80a702fc001803d09f613e402d81eb008614fc2a085430bca179c2ea85630a96156c2c98555024202b402988310ff214bc5188833156a0c041f582ad141e20ba029c03d03d602fc27d84f909fa088c36680990002050c0b48ad500a62b7c4014053817e00f4111809900a613f427d84f70d9e006453b8ab503c206f404080da815b048405f805b03d6000c05688310ff2202417484f909fa0fac1ce40ad824202fc02d81eb0086151c2d685c7015a200c3fe809303262002056c121017e016c0f580430a7e17942b18003007a) (ReplayFast.packedGroup 6 0x3d4099455b834205c42acc0f702b5155e10b817485f70dbc17d4555804e01ca0d2c1a50385154e0d781308aa300ac00a454f8786153626884aa8113033c03180888a97290c2c5454784ba07340a4454587660f5a03bc05d014101c603b800900e1150e2528a38850706ac14145418656067229fc2bd05d514e60e2834f03b114de180829e86eb0e6c1ba45358656065a299c4f90a1d14be1dd8305147211cc0c5452d86560b4c0cb438585260bdc1c2452b85a606ea294c57b0a4f290c54b45258a320cea291c3bb031514761ca83050395146e1df80148a330c042f084d88a2b06ac1404513877e0ef400a45038656072a276c1bf008d13a6121850e86e70e341b944e788da011a272c22d0a1d123e17b82928917054c12b44618776096222ec465047d08a60e3822888af03dc0ae44558bd61362224c57b0af21362223c3b507090dce1938372888b002408b4443872a078a21fc3c1031510f60678063014110ee1be89fe887310e407540d581aa020a1e4c34906b9024e1e480928873008403b839709620a7221bc2c1057e12aa219c28904490a7614e850e88630084517442f81aa011a216c00f00dd10ae14c850e881b109c10e4409877628e214bc465032509ee06c827a831b0a5c0c6426184c2011a203c1a515dd100606c805487eb035402a420784220b6a0ffc20703fe12aa1f9c1c704490fa61cb81ec86a312b4287428986a20a221f3c0d907550f961cb850e87c703ec08e43d38a4206cc14143b181aa021a15dc3130a1d084615d82b90955063606580e281e306340b380f115260512104c209093a08421d2c4bb0a710e860c88b28873f00041cf439d804e045a1c4c4fd14650e1e278843e870b13c421e438389e210ea1bbc4f108710dd62798376844b13d4112437389e60dd21b8c4f306e508a627a8228844f13d4113436d89de1462048c4f701210dae2ee85d086d317742db40078baa001a1b2c5e50d390d562f2859086a7163c2c643518b1e15fa1a7c58f0ae50d362c7854e862f16bc2d443018b5e168217fc5af0a990bde2e585c085cf172c2dc42dd8b9616d2142c5f905090ace2fc85ba8563161c2e442ab8bea140a14fc5f30a050a4e2f88502851717bc28142898ba6122a142c5cd0915001e2998006820313dc0804259895e0f9212bc4f90889095627b8528847f13dc292423989fa08e211bc4f70a45088627b852683df12b427241ed89620d3a0f4c4fb0709079e27c844883cb13ec1c341e389f60e220e5c4fb070506f625783e8837712bc1f341b989620d520d3c4b106a10676258834c832f12c41a9419389f2111a0c5c4f9088505f625684e682eb12b4274416f89fa08fa0a4c4fd046d016617a8058828f000456d41418992291a094c2bd05c904960008754824300043a9411180021d2a076c0010e810386000873e817b000439e40b780021cda056c0010e650266000875681270f1c00a409188ca14a202cc0050946125c02c8a13024102062c3859680b3006402c800509fa069427b829305020364000839f09f613e43254059800a2a2c02c816f0002020439d40598002016202dc0071582155a02cc74308ee10d43ac4005800a0136000865f0e6d010e0698046803300043a340058082014c00c8223000a13ec27e86270002286a00cc0190ef2000a002c0010e9200043a780190086141c152877900021d14049804d000a1d34239875706220bb43a5404380021d24000874f003211dc3bc840903460004247849f09f213f43ac8743063610d411181970bce170c021874d08f211743ab83eb0266283c07a874b07c61cfc1e986d680870c6c000847908ba0fb43ab401980320106000873a80330064029403b835a11c200cc4fb09ee0064506803b007a00041cf87550a2e13ec27b864c807b00043ac40198076006409480bd0a0e128c24b84f709f213f4152803d008a01043ff881b10ae1f5414480510222214c06b82130f4a19d40f4868f0d3e088c22b880f0de629ca020c03d008a141c00c82a50076128c24b84f909fa024406b82130082057c02c87c70fb61e4c0f48b4d008501660b284a3092e084c0568129017a030414480510cea0bdc5394043815a0da41b884ed09ee13f402c86748083128c24b82130a0e0a9409484f909fa026402087c70f921f6c3c981e900b50106056836906e202f427684f709fa0a24028867505ee010402185450b8a160c05b8435086210ac3f881e90d1e1a7c25f86a2816f02f4401881503d22d0204cc4f909fa026457e87e08123141c00c82a5007603b43e58091104202dc40e403d8a0e0064152803b09f613dc070881b0faa0a2401e811190ae13ec27b84fd0a2e1b8c04a86c281c3006401d80e1156603b202cc43108561a3c02c869e81db141c00c82a50076000427d84f70eb21cf41cf87550512145c37140e18a0e0a943e580911042145405bc129017a13ec27b836f0a2e1b8c07083a5008628b42d5404d800213e427e87590e861cf421a822303cd00ee05b801909f200ec0d684fd02c6013407681290946125c27b80c908e2084c1f580cd019200043a0839f0eaa1ce458c812503d2096205bc1270075013600c84f9007606b427e816301da049c06080010e821cf456982890a6d00ee05b804d0192033401d8002809b02dc00c85070946125c152804d01ae084c00182230002))))) (q (q (q (ReplayFast.packedGroup 6 0x6e00d840502760bd405b82290daa1bdc05b827f04520bd409d86d502ee0bd409d86d506e61b420bbc17715a228c409d82f50d921c3c18b870d152e15ac2b7841705ee103c1448708862f1b2409d82f506ce109438482890a4e16fa114c27f016e04ec17a83f308321b1437f8095045215f418b8374883302dc13f83f302760bd43178373812a0dcc524822886cf05dc23d81a106cd0fce0bb8ad1146204ec366870b0e2e0fcc38a856b082e106420787108ad72a5c52c856a87e7071c0ed856915b20fcc124824d04a61b843528245038208541504177835a0d9a05bc4af060e004400682c5056e01d40dd8177061602dc2874735860e0b1415b8a3884ff09fc0b181ab035a0952399c10501ee0962390c24f0b421bce2fb836c8dbb13642ec86d994ae166c36b46d38b0e0cea337c4230cdd14de29b833c8bc3138c43f457b8992102a292c4130bb1101600d840506160c1c15b8011001a01d412184fd0a1e11e43c2873505e61e3223ec4fd04ea05ca202c01b02a2090c27e830d0312101425786788867112c3724405860e0e1e006811a82e70884246850e80370e540b981e90926129400d86f909f60e5409d82f50a1e05dc21986d50ded00be2138258803705cc379839503d20ccc252849b09260c8c00d847d005d0a261db8453070d00be181802f0dbe005407b8432805f13ec1ca840515a20c0c09d82f505ca00bc20a86d50dca1b44144824d0e3d11f6379839503d2129424d8493064613ec17a813b0b72143c110823702ee09242288525037609641638417084e0ce42cf859906020bdc56c85e1070e0fcc23e83b709aa1b62292c6d5051313c43688719038e0fcc1db84c30511006e0b986f3072a07a429284a50936124c191839509f6143c12281770dd20c0c00d8433861206ea00dcad108660b9400d8414886704ec21986d3049a1ca2292c4a50936124c191839509f604ec2878221046e05dc1248469086606ec12c8427058e149419e86dd0b32071c2bd471385c62492219c6d30e421c6c27a81c709860ecc21946f3872a07a424984fb09d1149625c85248ccb071433289fc8dbf0b5c2e6c1150375112652181da86d70dac2df443d818e011a1c0c48703b505ce186839509f61b8c21e873915a21b7c3998173095e143c12281770e260e0418481bb094e1264109821906b617321c0c427061206f20b9c7390e661b7c17a817307020c2409d808f0e721ccc379873b0daa1b4438f871d045212d4224473b8df21ca438d86d30dd20b2c126891e87031ce439982f50276023c36f81730442133c26686f306120d6c3a087430daa0e0438e83a5883a1c621c0c6d50da21c7435483a50dc905ce36f8739087a0e5427d84ad0e6e143c122871309f60e541c08303095a143c0b9873b09920d7401d847b09be17323a1c71b0596248a3a0c6f70daa1be21c2c4f107091cfe19f858703bd1cee256850f0ae61cec0b98163084a1cf60d6847a8de70704379473b8ae60f2c255806900291bce12286f28e73002c0048163008a028239bc4c704411cce02e8074874b092c1d24713818e039a379c18901ee046a371c14d013a011a36fc1ab01a2011a36ac4f108961b5236bc33b0912076a36ac3b507091b0625a84548cbf086441443a589ea0e9201ac4a70d81007600e80348c9b193432f437586520dd21d0c05107411a76069869c819f018c06743d381b20f4a00bc049002d0e2612083888337034c0cd443b81a610ea220c441147d1b3e15b81968d9707a42548a288d8f12740a446c3801e002408d46c1847205bc1218a3e8d7b129c20845cd8bde22820cdc06b0b99048e077819b02451aee19581e880ef034c03b40af871e02ba353c4ab04221a8e1e280148d3f03f451d469d86fe0eb234cc02500711a5e0e28a088d2b0e5c0cb4691871a0c9c19c468f822e06ea346c4b10cf712b41ad46798616143a33bc35b109119d625281968ce30b4c337418f831e065444d403582da00d2337c3b9147119b6077812289af135c332ca5903b5197e4f582f313e5193617782f113d9192e0b68a708c93131c0f740bb8176000a02cc059007d18ce52b85a08c5b23bc47e80ab1191189e1da844b07ad104e52b81de881f104c24c840e8c270c140c5460b8bb2181652b81d88bfb21ac43280ab10d114ee29d8a968bf3131c0be42a9848a070415445f5899608540be45f38492084a2f8c92d1122022c4a745ef91ee022c47145ed89f629322f5c5eb137626e41f689bc8bd717ac4fa83ef13ed17ae1f883f913f1179e265817c86a70d4c2fe45e585a60d722f1c2630bbb090415245d5877210422e9c4a50952041a2e8c2430471033e0678082834f003400989fb034d173e267823e8b9b0df405445cb81fe04c22e4c0c5033e1e02061c0c30bc5171e16284aa8b8b002c03745c38526170617b83768a8f09042a345bb89fa090428745b988d2133411b458d876a0f5223fc47f090216322dbc3bb029e095a080c4cd020116d60b688d88b5f13240be45ad88e608da2d5c3ab04a916a62288249047d168e1eb82dd0add16860e281da8b2f23d405588c08b27289c53f4591895e143a2c7c3250675163619d858b83b6161e1a785a2891f123c1c1458191d6160447c458391a602ac4a14581815623122bfc1a901fa04ca2b3c1a30acd15ee56c82248ae7040c08284aa8acf) (ReplayFast.packedGroup 6 0x8e2058c1cd04e2052200dc4fd002a074c35340078ca6006c0038397060e004c008800d05860dd2003c007003612c4195839303d202c426383768163006c1c98007065607a425883f302860e3400d800706560e4c0f48309016105ce08686068163050c25884fd0726143c118829f0656027417a8367033a002c094804706d2182c0b980750956137414686e701621bb2146c657051a02c43554369884a11ac207828b834611ea0b9c4fd0c1601d425584dd0e3e1b9414686a882870e4c195842705a606f41628366800f001c0a1801b051612c41cb83f30bbe0bd41c781730e390a4e26883c509550a2e00d8143000e0e141b4838f09e2112c1458a4305261684357429388960a4a193c10d0c1d0a4e0e684fd071e13c414982f709620bd4183854f064d0e1600d840507090e3e1c78706870b050c00385df0e390e065148a3704710a7e25883970b75050e0a18007053d05ce20c845102e50a7e164844b09e20a7a1b4c32d060d0b261c786468287001c00d84b1072e0fcc0a1427f894e05220a1c27f0592177c1c084f1051615e42dc81430e310b2613f85df0e3e0e041c2427f871e177c38140b1897e0ed4229844705c6106c2df836907f5001e32a800700360bd413f839305a60cac28081e909620b241bb822907aa176426c84b501610f5611485bd0cae111c328427f89e209fc14f438589e21b0214fc45505161204224427f80360cac1c981e9000e0b4c11484b104fe0b2414f837789fa139411042c9893212cc29584d90212149214fc44d0d0a12d426c85d914ae076c33f848708a61672114c3b9084228e20a1c4b709b102c625b8724800f19540588501043e0bd432780070217043420985d9053d001e1da841f09b617642d88a570b7a0f5c1ea822906ee042c08782c90332050c2ae81db0392001a058c27f003613c417a838d051615e4058829f883e136a058c32b072607a404784f1053e0bfc1458a430162077c0ed867d090e05ac1c2438d88960e06226867c869f168c0ef433d839a09b40a4427f84fe006a193c72b088e1c8a162c39306560aae0158027032d01d625684fd039a132c255401b803618fa02ac1cd02dd006e02a8075067a01d428d805500ea16e42bd82ab00360b1438d834f0e621ae438a868b076613142798327089e1a5a1a7c055055612e416286dc855701d402a82ab067b006c2ef42ab80ea15ec2dc82f500360cf4263823708a20aaa159c10d0c050aae1c88419072213c41c0844d0bd20aac159834f06ee16841db86b287030c942e3433d80ea006c2bd85b905ea05cc2288391083211fc2e0844d0d1105ce2608254803713f4121801b02e611f41398046858b0e34382401b8716006a03ac0550d4a177c16280550d4a0c1c0098011001a0adc08e80750cb21a0408682cb12110b161c8801b00aa177c23f83910036015433584f107220cf42788a3105ea1c7418382c50cfa113414585e914860acc223866f08a20e041bb466f89d21c62335c6c70e3d177e0a883068b17162c19f459d85c610742ef405580aa0e5433484e70b3919a604e827503d2126c11045df89b2177c17383fa8b8f13c42e386870cd615a41db81c5098a0a122e0c72d0d6a0edc2e085a08b3b13f412a82370936123427281e88a371cdc260c273069b09d40234301837a096416b851a80ab18fc02a83950d920e4425785bb05ea11fc1a686ed09de19cc37486eb089a0a7c149830105ee111c373866f058e0cfa1a6c05508fe1b241c882f5069a13bc3348683084e0a34367859c851b130412785a10e42295c2288589051a11ea2cec59d0d591a0e27782f50e4e113414982f7088e1b2c39146698d060e4436786690d630c9436985a0869b0e44394868509e21134155834f0b421ac40e6834c8d9f109c26586cd86ba07ba365c3b908420c2451c45278a4e27f2364c0550d920e4432c860d021a113c08c81df069e0aac038877a8d9313c402a8391067a13c41c8867d0b3b11341458a430b3a1b5a363c4f107220cf6225828b0b3a290c0ed848905960cf21a6c4f107221134155834d0516290c0ef81db090e0e1409d816b02ce02c4505808f049205ba362c4ad0b751a86254816e8d1f131c11b447f872211fa2e0c5c10add171e2d0866a83b307140ec45398586171a27fc1090b850546009800d02a1111e1db845306ed0dae249850e864714e4155430b8482073412e823882a30b1415b868e80ab13f4121801b071605440b9847d07e6123402a823682a3006c1c58243088e1a9400d838b09fe054427e824306a21bea0a8c151029a04ec18185b305ea1bf437c84b5008e0054371830b03d209bc19184a50d421b7c0e286f7076a0dac11446a58722006a23fc47f0db9182e16283ca8b870ee421082588b670ccc04f81e88afb12741c444838ae20d3c18082ab09060cf22bdc2710ad7133c11044e9884a15ea185c1e90952174200dc30b0035036e36382208037036c121801b09d203442b544e9848613a40a440db8486006c06d856b945213a624a83f281b713a406d80a28acb16cc1eb4527838a182a274c01b04860e54223c6cb013a13b42b2441989e20ed422585c2880b0e5c25883f389fa13a21bac01500de1b3a1b9c24506a10d9e0cb831780ba01ba144c309033909fe27d8397096213a2114c44b088d05de260824f06d902de008800d00e5)) (q (ReplayFast.packedGroup 6 0x11f2295c6fd04010de62e386a48337054c3594077833601dc1bc81ec889b152c344844d0e5d135e0c084a50a5512ee25d84d681430c443a3406980d229140504587849a18ba25cc0df0971015e03880eb0866037c47f404b8096015a219c4330dd107762c381dc89230c0c36840bb89fa02ea134c04504d106be24881ae8a9b13e41b94503872e153204bca91012d11f61c98502820f074c083426984d211f2324c2450c9119a61d386688527073c14943a5883e0e923a5c2b5057e065a38dc37f0e35192e0138a5280df01bc03880290a81121e025864a88070dfc18340c5818a145c20141af8932129c24f8486826f06bc09b4749960606222b6c39706b90d4e1a9856c854309141504551874e15423a3c1890306090c37a4745853603aa3a1c34b016d1d0622285548e77254c498808b112d1ce638a84a50d911cce04588668b8b1c741e58a410b890be618d82f8816f00a405b82da806700cc0b485b48e6300a410342fb86320bea396c03b08e20522312c6250e55133626684c708511ca618282968e4b0e5c1a8472388ce011a390c2d50d291c76008800d00dd1c3e38788df11aa059c46d471b81a60eaa38cc49b09520832150c1c105411c5e06380e48dc31b844af41e782a6079a38ac30503cd082e253849904151c460d98aaa8e1f1c3c4e0816b13011c3e0b6816912f90be615682f88e1b03d412946db81fe04ca35bc53f05d60b040c5469f877606ea318c1630ba205722f9c5d10d3e05ba2a8c2370932062a0ccc1990c610cd62b98162840321944658201119a2bc4461420185e20bcc4648ae5118d019e10084ab0422019c4fd83348a5301942f940b9817206441b24437886e0b92129c2110aa1089e29482268497094c36d824b0d6d1a4e129824f049a1a4a384c2430e11197e256865e8e1703440364709847a03440a4437981a60de4052470581f2046237fc0df0c691afe37f81ef0d7e0d72034c06901410ace15986368d7f1a6c1d783a901a61afa37fc69b0936288c1d780d30d911bf60b581691209102e24e84a7081512e60e384b88b03093c2c045978b2e23a21b8c32906e11af624e86bc8df7004c00881d68df30d842a040ef872e0b4c07746d180220cc422186d10395173616c85cc8def0efc089852a82e705cc327469b88ca1a6a377c4270d371a6c23d4377819a031c1bb42c385860dec1834545884a15120c0c39705a60672070c0d301c102ee283818101751afe19586c88d371a3c2038a4a83d300a40ce406180ba01840f4443f88c610fa129c6ef0d7e094c34d46f5835a058a379c60f04411bb646588f1015623fa371c901119a02ac4794327864e196a370c8a1011624da36fc89d011624d20fec137026607f407f46dd8b4601ba36bc57302b5028e1b180a28dab15cc51e46d390fa022c4934041809a0102368c0d301411ad606b808683531ad4436411d80560054168811c81fb03f40d481308d97037c37646c9860a110a363c1b1026d0476015811c8d83099c15346bb848a2d0a0afc0ff026904160af815b020a062a35ac08b11c11ace1dd82568d5f119423d46ad88ca095a354c3930d751a9e269836087e3277c4eb83f1134d089e0e38226850b13d40e382848ceb11942914123838211ea077c6750375016e077805b02450e0e22583828b7313dc2c8458d8896163200ec04b003915061c9854088df1334237823e820316e423481010842146a326c4f70a1d183e1358269008d12e625c860e8c171934458860b11791a960fc84aa8d470ef41688a388d2f129c24c820c81530cac19780a88d170efc08982588d0f1ccc0b14685830e06240df81628507032c1414683849a1bcc53f45ef8bde21ba04bc0c1012e02b2340c2d1065a065a33fc2d3045119f628b89828b6b26fc2da897a81c3036411c40bb8182001405d80e08cdf0ebc0f24225827a0892335c02b147111fe02281c2812f2a0c04b8169000503e625380f908fd161606880a8888b003c22242b7856e005222fc8ff10e2022c47242b188be0ac42c246498382062231ec1ab02c502ee27c8a81017518c621a814481ab083c06a820a8c4b0e6c3834615835e04ca238c1b308e1184602283ae8c1f0934147460b85da22da301c4d10b8e12aa2fbc6230c62092c31e45c18b822d2c30a45f380ce12aa2f4c1e708ce056a2e3c1cf03a200522e0c24f04a618922dfc1b1026516f61d7804508e10d66194839b06b116ae1cd86f480e700a403945a380be018425545a183a2082a140c0cb050107660ec817687af08741eb426184be09821a7c10d069d16764bd898f086a26222bec88b1252022c4a545458a8a04022bcc21702f91576139846d047d0e16139838502910f0e1e186a280f301e42f9454d859a065a2a5c44f08961a2a2a2c4690b72146e203847a89cb1324212817c89b30d7432444c5842e17e225fc10d0c2107662fb81d887070ed41c144b98a96076a259c41b0a89121e21b82ea890306c42e5447f947200ac08b447d835a16aa22ac067010911261ae84ea888f07d40a4428394520a0c11c41f1838a07c220cc4af07721532209c1d50291041e0838155008d0f5e041820887ab08e40eac1d303aa00521e2c3bf020d0dde2be8376871b0c1c18a41a1834205721c2c1ad047d0dde131822086eb126c1a181ee86cf0b94208428d81f6045a0a1c1cd04e2) (q (ReplayFast.packedGroup 6 0x1bc644f88a306de21da2b3c6f105da0bcc441402d8ace00b237bc0cb019a1cda378c96105e22202141c2830ba11b1e03e86188d2304dc3638a4a8b8b0d8407585e912bd16862d089848043008434845318b8a12aa0cac0f3032a14c230ac57f0c2a0522016c02d03751b96286817f0629150e3458015022a0c021dfc3bf0a85173625285cd13f51b5638e81a688bb13ec1ca837286f712bc267846508ba1ab411b852304f209c4293837b07551ae61db81b68d4f0eec3094513835e283c51c402d805a144a295c2cf05ae171a104c3af039502a650280a88403132c2568703041105b6100852b02da244a349c71d0e9514a62948a4101050cb638e832c8acb113c08685648d2300e42ea467188ca117457782368abf1a4c424438780260e1a2a8c9e907f226ca0a2c55f028909fe06983ae846b11942a88613094a126411a845c83cf0c140f3827f094a08d21f7c2cb0d2107460e88670866f12c41f74057866e015a034c04d00d101b6196806c82b313e40ac40c5833e03120eec39103b91a4e177883e83fb07f410945a191160bbc4c345398df614e2131c5a1160e0822048c24104c60242223c57f088d19c626786708c1711cc30545338dfe14ca326c3950c991a0613c87528ce309e403f82128a5b13dc2b98714804714b4011466592a224bc04588948c8b16ac15243e78d1e0f9c52540d1940e2a0411f40a5814a034406982208c4729a41c645f78a56240a2e0c5c10bed14ce442896705de258a127c6f1049e1ae2276c62310e50fbe1cb853287db0fb4276418b8a7e0bac009818a87db0fb445382f113c50fb617982ed11510f1e1f783ed135d062e1e3818a8bd3037c375418b8bd2062a0d1c1a30b95188e480808b11cd0fd623d81b307ea1c2c02346178c5a17f417782010c2e02ac476461791f60bbc47e4605919e1ccc46846038e520aa22f0c5ab054d17561cb83148127024c12b45bf92e222f4045893e8b570114072454f939e228417789d681df22242f08884804703bc16983970d020e34011874d0dee00e21e1c54f0786180a2c9c0ef05a61bdc08a874c8acf0b3c16b80148a87044c0dd45038cca1862248c3110375123e17788a48917037c37242bf857e0672208c26f09150e961d2841084ff090c13f43bd872a12421b3c3bd06cd0cb61968502836f13c42474033836e00ca05cc0510171149e54186d489eb13d42c9443381be10ca276c9e9115a0bbc4f2446f84e611ba25ac09d0912079425480e0891302740f1441f89da05c438443d584860044004841307aa053404d8046883b001c0f2424b8d26092a205c4950815031619080c485470e4431f40f981f2107403386650c3903e620b841f0ce2107c2e1810901f2019c2a140f9883e170c0848229058e040403380f90a4e188a07cc391096a0a8c07c85d9091218122a1c5270c2d146602283aa86cf0b3c51c433b8772175415a836686730e9c02342d984f2011a168c0d7042509de13b846d0b9d083e168820e85230b4c51c428b808a115a133c2910a1d083e1dc82d90ea9060603f820e81431a2c0de8461014104b609985bf0515045e2d5864481f3146419c40c9894e1d6a033c6a709a6019c10e833a80cf105c20f86a701f2019c067826700e203241888a1d0dd9032607c81bd14720efc0648117143a1aea064c071019e0024011808301921bb207cc2d30a860602033c0670d4e107c257841701f2099c038812d02420c3c287829b08bd04b60de8a39094e12641df8567042503e63ac841701f20b3c16b85c7025a126412c811701ea099c10440f9837a28e407c84990259099e1328266860306f416783008eb703e412c47598552105c394c1230e220a82096c20f025a08322b3c5bf0ace11ea0fec1a303f904b607a861480cf134c20f87590452170c01583b909a212bc20b82d3059e0d6c1b385c7025a1cbc090841900ce03ac39447598452170c01583b909a2105c16982cf06b60d9c0968121022e1c66122830f0b211b2623286c88e071c6436d46e98dd21c0a082c10503251d5e02c80968eab12c44fd86028ea709dc02347299442117a38dc26d04de011a29bc3af01a6078a20fc41f0c9d0cee07586ff12bd07a60f481ec864b033c109426784ce011a0eec32503ba0cea0b0c57302c1122e0e680d701a617cc1094383886e103a048c46508ba024424e84990a6e08e209ec13d070501b6036872100290a5e50f822082a711942458153094e126414b823d0e3608da2a8c465060a1ca43a98551029e011a3a9c465060a1ca43098105093206ac22e453b81be14ea38ac1630dea06ac11f46c98d5e133c2e78407880e08da0acc4af0d92126c0ac46c98d92027418280470e4614760ab8192846b1b2428e8305046a10040c9427f82a609fc0f3452f872a0fca0acc3bb149a14bc38a82d702b208bc397452d872614b2356c3bb0d5914de38d818a8a5314a4041453593ae269c25dc3f913c112161c98534838b071425d4481899205d2208c65b08361982205c4a7093a128c25484110902102a241c6b507621cda0edc48303b6121424485368b1f0e442c740f5877e03d412c416782ce234a3a7c24302911d364fd81968e5f13ec255833386660cc400a471f92ea25ac1fc89568dfb155403981ba828b03cc0ca81448dd30e6c38f46d189620f92352c2630d1309040a4454b800e) (ReplayFast.packedGroup 6 0xb5c01684430466027c1e28014805b0e5427d800d0b220c2416782d7005a032c24d84a506fa104408383af01ae09dc0ae402d8b6607940e580150466174a012c395001a13ec2e180cb0afe009406b809d013e03640e5847d094a1bf40dd8047062204ac01640d9872a10ec023827700b1035e1ca81e500aa03641368046804b15fc2578151000e100c161805504da0392006c4fb072a0094088800d0606001c20180e90b76035c0a2811f000e0b0c09b8ae3061a049209bc0e9028e1274264813702dd051e2e581a302be06c4212847a828b032c0b941318bfe043430d412f897e197206bc0250222003400383030806035c08fc71b00a9035e06b8395004a044400680070606100c07485bb008e047c2398479149e06d2092c2190b06252a08fc10302de12742ae83ae82070f4c28d40d7804a04440068395000e0c0c20180e901b2015406585bb019a035c10b806f82e615f2006c025072a0034022809d02062bbc0f2400d804a04440658395008e0034037846f0482142c23584fb0cde08c4116811f025e13440da84790705047e235811f06d2132421b411f8a06086419389830b3a093c395406f804a13ec1ca80cb06a2143c19e811f04be086428183270fc50036023802509f60e5406581250cde003424a82310a1d00361ca80cb004a13ec0238125026219bc0a3814508e611e421484ad06a208b40da800d026a057c005832b0072081c18a400d872a19bc27d8351045a11cc065802501ce027c10f800d041a138c037845e801b07ec1d7817303c2263c4c1859d001a262a0a2c0cb004a051c1ca8047024a04c433781450e360c94095812c828f09843444145804a0e540658047024a04c428181450af20e920a2c145042e26320a2c579064d04c624d8208824b09dc2ae849d099a131c3528219074a140c193898c823f143c24a814882230c1439c8193013a1c8a081c09d0d421222074c50b092a28a2012c103045e142c0128305000e03a4088830505860c241ca84fb033a121437c842509ba14c2088c103048208bc2858025060a001c16180e901960c0c27d811f008a035c066815d0ae6002c27d83ff05b6049421482930221049626e84df0dc1047e0128305000e03a402383af099a1572088c50304320c9c2d0410389f60e5401283050196040c28784950702055400380e1008d040e1bf800681d3032c012830501ba05540038339019600941828007058603740aa810309f6011c070850b0ae603a4079c4c909a203b6281865481d303740aa8103007611ec0708241038503760ae81a10e790096065839509f6037428785bb045e08ac11981e50886126c1958331004a0c54571873105b6002c0748473035a057435f835b0dd900961ca80cb01ba13ec287823303ca110c19882e5065608ac1178039001600940748473035a057435f835b0c1503a622184a509360e540f28613047e184431840dd89260e540e58489091a12542858047070a0eba065c0dd072a090c27d850f096a032c074814d008d03a624a874f09820eba072c2050db503760658243072a13ec1bf850f0486125407085d10aee28a2065c1e7000e0e5427d824306d6072a060c60f149502fe23f83f6817b12941ef8196817309dc16c85ce816b000c38c40ad8a4211c2055c3a10172158a02cc5370751013e1b183068093140c312401d934e225c02c895301ca243c06580eb0b56013c46b87f50fee0a841e4829d0b7626740248017003a05a44bb85591331012602c895301ca032c4d087f501d61fdc44b890f07920a744ce819100e20d2c4d18a11135202cc02788d7009214f41b282f3064226ac23989ac809f01644a980e5112e0c444d1805912a61fdc05980c7019a032c4a289a91342243c21c899d061a013c0c889a5055a0c6412d82fa80b3037439d80ab11ae033c02c40ab81ba243c218873a80b302ac4a24051898e1a3c13d823e8097138c4e440418dee03a201fc0d7075d00f626481ee803f110c002c5d30665000e24f800304b228e41888309000a1d5c54e80188007141427c84fd02ca000c568803f022605c41f081790c7a1bd418a81eb05ea051c0888041018202b401e831f003e02fc025403f89fa13e40018ad10a0e127c0dd831103120c2402c4003893e141c0018491030d000e28380f307c213ec27b816515c201441868a0d000a04440208003007e04943888203055a0bec08f80ed0b2a10d40a2405182ca2b8418680050082000c06080bd007e11cc05a8051007a080c21a831b032a03b2079c479030903161ca8590817724f42718938812f05b42fb4081801610b2029c36307510046038891a801b067c19085c90a2e0ac2000c011002613f427c84f709f6000409880ed001a001401f805904fa18f42c280c1050e000c0c780bb01e60e1c52f816500a606cc2008711085e04945508ad3063229ca029c165000600f423d819907c21584088808105f10036076850709f6127c24b84f709f213f4006801100260bd451882b7028e0444176830d013211e423980c1012e00f420a8ad700a60fe412580c5054a2834092413189f613dc09a8553151a04c41f58053000a030402281b115ae00f41d680c5024910fe1e0843f025213a2381c1150226005234bc217099608720fec499094e07f434b46fb848e1c140b7455b8ab611ea373c0df0dcd1a1601580250d09)))) (q (q (ReplayFast.packedGroup 6 0x134457285030212103c22886210c760764333403b8162004412c802700c605e401d406b84320d6c1f886608077090c00880cb04b200ec20940638142018c00880b101960964013817903aa0362031c011016228e401384fd014212bc0e6811300c61a8c15c821100ea07fc0fc835b0245018e13781cd0022032c12c84fd014212bc3818125047a01ac031805d06f2039a092c01100760962091c0eb0dc1044e0e6801101620964013815081fb0044121868b01fa04d40e6861481fb00440658a3904861a2c089855301fa052420982b50815044e0088259147213f434580a1095e073426881c50832083c129806b0be62a74272819081630ee40138243094e1cb400884af07e611ec20f830f0379009e0088195004e02c4253849902260d3411041138486048a058c011147212bc18783f2812f025c23d4027895e14ba008c0110162090c01384670b6d02c60088003095e11cc0924027804e00441ee8a3508e6095a04fc4cf02790046008809f00ce176452b80270212077a04fc0110006109c05081130486003405881cd03620d6c1d48625013e17a44b741138c52109c05086eb084e009c0848a7f0ad2071c210866100220f841ee8113022a12bc39383b7028a130c09c828506521c1a0a2c4bd02a904e61de86f90b8e06b4267872e81cf039c2f7412381c20eaa04fc243142e10f4073828304de08e2013c027084e1084050847908e6027c0c183610afe194410e8534804f108418881bb035e0c4421380a106c208742a74011884e009c050821908420ba44eb8503002104861d3856a817311cc05c40a18142063c1df8473028a05340e08245095e000c33c82bb0a4619240908184814305140a681230d16070412281390142051c090418f87c20c443244139848a07040c284af00060aea07cc35d007903d61e38550816b109c2fc8021016a085a010c1010192008428984d906b6086c4ef89d701f20042064c139019209e423985ce8193133c07a80c9027204f613c82d10ad504e613b804681eb03d4080812c826f11dc04bc407047d024617882ed116500be263865480430b4c0104023812e181a010c0210a82008c013c42706c1008e2578021090a0cac14881bd0932009c0174021803a177c01180210ba900be27b828c803b0074169801d0d5a0eec0dd8aff004e0b1409b872102ae126c338401d8cea04f43a0802f08ca1ab41dd801d012204e40dd85590d4e09a209cc3090ce900be23286ef06b500761bd84650dde086435681010272007433a853f005e063c330402f86f6134c01741378d5a04dc2ac8269048d071627f852500cf019c26d41c393a6123c4ed41b585aa27ea0d9c6df12b106c625783e4835b077438041a7807a155a025c04b1395068e45b84e3117506861bb85e2832b11b40ca419f8d161a1c37a8195837e11ea012c465004905ae2aa84b10c9500ce2da803302d625fa0c8c07101d617a447b418f8976275a0b8c07109621b720b1c475054d050e13285e0824305c431e864502c5046e155811a80fb07a418b81ec807b065401e824502421b4201ec19514aa050c0cf807d032200f430e818f0e2501f652a81950286067c03e88e4833f11541f4414394aa06542ed8081073a135c0a1807d02e624b20a1c14314aa06542ed8081073a135c09881df0ade0b742ff861b089e12cc2f8861d053613240f784170c4e0cdc30f419985360d420caca550c320a8c358863e83230464472890d00fa04c20c7c2eb141e069a0a1c14309020ba42a741438902283c0a182e313ad050e2408650824f1a4c17240b1899e090c0a18271016215ec0698127047d062654b8628830f037c339417986ce0e1a0b6c3b30ac905a60f7869709d5057e0068397065a008c1698622816b109c2fa80b481ef159c07b415d89320a420acc1f3088d05360e0825d0616151c2ee814d08790096012846082ab114c34141518e9e00ee0b8803b08f5036613e82430e5a03620a2c0b5084e051432a40b58246180c0e08245095e000c1b386d10a8602d410d807106e6102451c8313094a129c24c818507ea06b41ea8334828f13e438c8408828b134c10d860305421d642108249028a07143554145896e186426a85d70aea1b1c0f8413d86121a7a09bc4af09ee1194092c6790a45047e09e85a9044904461b38542820f0e5c2c9410390f20bb443d40f792d62594177888881d3003418340e588c610fa06ec4e7074e1bca01ec4230079036620f847a81af0bc449040cb8cd6096204fc2eb141e0b040dd402b8cfa262a012c55b0d6500461718660801b032c1ca84fb001a046422284af0b2205642dd802b000e152c20e81cb004a0274118822d09360f843868010805f086448d40118936004436783d680231b341ad8219002100ae00680cb09f60e5408c8591005e00941f084af0b7600ac57f809f0cd2139c02386ef04ee140c06b409f80b20df452886fa805f0e5427d800d019604642c884af0b76056452f8403058600bc1ee842701da073425584cf075e0a2c08f402f805e1bec5288271020500be07b80dc804b280c18a400d801a05641ca800d095e16ec0128503005e027c180842701af08642e2402f801a00942818655084e00bc0de84a50612110a016c6cf043900960128395001a12bc2dd802d037606f438d840d041500b60e6839509f600342c88309059e) (ReplayFast.packedGroup 6 0x1a1200ec49f02050046280834e801b0fe44bc400580220014006801d07ce042a008c0b9002100762398010802f257427189668023009c32980170022000c3274017876a112c01b8021003a11ec228801702760b240db4017802e001400885f50c5200dc0208021028e1bfc00f818306220ba407b401f82120b2427a401d802e0014267801d023e181a00ec0170c51004600b8005003e09242b58399006e11ec228802701420074008844b028e05140108647024218a41db81c701ae088c35c401f803a00440a38145003e0ba420d82e313d1007600b8005004e007201bc017000a133c09b4027802e1b240024021802e001413b8027003f005c3408004802f007c12184f70da2005c13a801f02a600b41ea8243008a051c030823f044211dc066804301c2074c189830f0e8e0ba42aa8616803f005c13a801f0e6e00dc35784c7082205f40d08216803f008400b803708f609d400f850d0d5e19a4090805f0a3e104405084f100a1017e0308220803f1abc05084f104ea011427b80c50476007c1c580d30882115c2bd825900a304e409e806a806f005c13a847704aa025c24e8045008605bc1c480be803f09d4022823b01a6036a00bc04708da09cc12a800d0755001600b810b000a11cc1f340178216131c0be8217000a042c263801f090600dc34d8017015609ac1d584c702fa014432380a5007a131c0a382e902fa030427b805f06920442060c4f7068e0442055c10b098e001400f803702fa014434d801714961aec5038137007a120c0a382e900061aec08c80690baa03dc1f68a6902e606a405582e1121501a608c83110e86008a028c295052d00de08584c7000a00dc13583ab0b5900de01e84e3098e292c14b8162803f03e408540058216001426380dd01810016002824702590016085839509ee0dcc00281bf08ee0142002c10b072a13dc1b984c7028e034411a80030d220454239868f074e046c0c18037061a0014034801e8237131c27b814b0656032408d414b842e0d7450c4115872a13dc1b984c481a308d408584c7022a0cac06887150296117402884730d99047e0868a7f0ade15a417b8ad9038e047a0a4c2270c51051e2a2810a8023004432d406b802201aa0a2c0110cc104f6008832682730044226412180220e3a085c0110ca90286008866280cf0cac32340278242011a008c0a10a06019c2ec859b0022163c31f40118216140c03385d70b4a19fc00680270ca2191c00883590cad042e327850300ce17642cd80a10216003432383ef0c7d042e05084050215028628180a100cd04d60e58646824b1aa4323410b8216181a081c4a50249035e279832906e2130c2d3409193a227341b7894680bf17bc27184ed00be0bcc06b405f80be02441b781028123024445c405f915e0bb445a4017802e017a096c0170c99049600b81fc8247005c2944117802e1b6a08ac0170a59044e00b83c28223005c1334107802e0582034c01700d1040600b843681ff005c29340fd802e1b5a07dc0170b45006e00b801a81db005c14940e7802e10aa06cc01701fd032e00b82108193005c07d40c5802e143a05ec017095502d60f986bc8163049c0e140ad872a191a050c5d914ae062204fc01705560f8a024c0170b7500ee1758a0f057d00b600b83f2804f009c0af4017813e00ec00b868d15ca20fa00bc03b05e61a3442d8473002e1a34284848d092604a40168058807700ec346855e807712b4258867709620bc433d80170a12124c42d830900b211cc246802d807602e432f40178a1212bc24684ad0926027c050868d0092157c16383090622072c42488510ee20c7417882af10b611cc11b802d0dd218940858067002e176429e85b106aa163417e40498d1a028404f8509095e1234258849315ca012423982e5046e0af40e5883f0dd20b2c08b40a18d1a216204fc4ad09620d7c3a8406b86461882024c83f05e6216a016c4ad009100ae015898e804b0e440ed401d819209dc01682d90ad50046232801d03360074008802480c3133c26380ec806716d4019816711b9017e27b8539060d00ee307823e805f22e449d808b12d1000e2138003007a05a2001c56d084e000c1b3802f09c217940de8a39088a129424f816b017a0d72017c42702fa05742244003800600bc00884990d9900be00880a102d20a441ae4003805e0eec0168002805f0044148400380221a8c001872505a6041c0de8397022205fc030838c805b00b402f84af0bda0ea2016c101005a0eac02f84af0c9900b600880270d1604b40cf805f005a027c28180ad030a00bc24c806a805f0044345812d09ee02842578a39141e00bc25585cd007502b618985b880bf009c008850d033e017c12c81bd094a12640318311030601ae23b809680c70c2402c405f802205ec23d805f077216f4008819500c60ce439a406380be0f7c372405f802205ec23d850d0a0e00b42578a390612017c255851f00b1017e008817b15ca028423d81150a0e00b434584af093617341998253075214641d5846902660744281803b816a01aa016c02d0022129c254850d14720c2402c80a1004e1a2c295805e805b00ec0808011093a025c056868b094e065409980270196028402f85c704c61a8c016405f842e075c05a805f06c2246a01dc3a909460312013c027002202840588259147203f401d833b0992)) (q (ReplayFast.packedGroup 6 0x2ac08c8011003a005c1f58601031618ac086800c801300fc0558119003a004400b845308b2116c1f58511043e062c004824d01b60036171899480130fac0c58017082e003400488ab07f2008c44c400d87d6062c0558119002e105c018805700460054065804b001a2652025c451009606ac060804f020a02cc0d9830d090e1812025c06907f2012c07889c480d3267c078899a80af005c1f589e7132211e41fc89c7136203c42bf89c28027004c039403f87d6116c22c801d05c6005c17480390062059400b84170a2211e40258a7100f60e8c026803f13e100e617188b6802300e4229801d082e13bc05580110cb100e600e8453002e01a4037803900ad01a600e8453002e01bc01c858680af14ec31740118022183201cc0ab0cb200b41c583970c860b2c02b81da803b114c329800f07d6114423d8069004615fc01c801d04ad01a606e845107d61adc23d800f013202c42f5851701ea06341ae80d70e3e00bc07b406583c2003a027c1ab01c1002607c80088097012c004404d8176002201ec159001100e60fd8008804707d40044019813a002200bcaf1001100560fb8008802700241a283970612284438b80ad073e1d14062400f807a0022005c071007602ac0b2811901ae05cc47a4009800a008c0048099009a0d7400c800b001e0d0c0098045022e0b3416a80150b8e0602009c039001e01341ae8019079a0d1c0628743010e17bc184800901da11cc04c81230326011c0a781570171003e02682e90076005a005c00901da11cc02682e900320d7404c800b001e004c0e780d501b215fc09583410686019c04980c500a60194075804f001208b40544065819e013e0278090807302ac327402b814a1b8a004c0d1143a022435a80ab000a176c1d8808500120194361806908e6195c01580ef0ba200e405f406981a2008c2ed806881df03bc48a40d180460134068803b01fa1c741a582eb002f035c00b40fd807617ba068c35d009b02bc026849b01a2195c174854f061e0c2402c89dd073604d205fc12f01b6160409840b78736195a039c0b707b601ca010c0af0041000600080be81f7000437340f98346042a025c04b02150396072810a817702ec08540ef80021702076c5e7021503ae100810a81cf000421940e38002122a070c0010501015e000805681bb1afc08540db80020aca06bc0010dfd034e00086ca81a3286408540cd800211fa065c001034903261ba810a80eb01d408540c18002145205cc001048d02c60f7810a813b137c08540998996042a04bc0010c6d021e00080e280df000431c406d800218d2026c175021501261e880b8807b000410b403b800203aa019c0050cad005e08580f7082e138c00b80ef05de256a010c3970075007e0d3810a8007042c00186408003042c07c800100420c4400f40218066042c0008699008a00f401084e309c20d1c1a1802f01320a7c1a8804901fa0a64387860680931114064811c8067042c0108215007a021c00084e3068e0d2c017809906a20a6c276402180020c44010801f821600f400083470a9a091400181c10e92012400f40218042008e272810a8043042c000803d00320d1c1a180030232008426e84790d8a008c15380ff0065008e085803d00020d1c362834b068616ac07e80228043042c01e8001069601a2000c10b004200f400084e30032000c1cb837300990086085803d004216ac00083490102138c00c829f06e611e4534815b073a00ce01986068043000401085db021600f42718003055204640374021821600f400084e308f2050c36080468003042c01e800109321324270860300420d2451c804d823205cc4834021812e02c2000c10b02fa000414d850d0bea01340938245000604640b980210cc9000608585f500021b42026c5db08aa065a010c06d05e60bb4447400189f213dc010804d0002014c027839e812f025c0854091813a024205fc243030d02e61e7873e80e703ec03940ad815a014205ac4250215027637882ef013902be0a0810a8157000c08540a7814e042c00584a50942126c01e80eb02e2117c067839703720c4437640a7836a028e085803d01d614ca04ac0950da602ba021c39700ce010c02c80430143019c050405b8392016a04ec9d912920dbc4ea407f81961b52036c94d111a022c495405d80ba028a008c3b3002205b2034c91d00d2245c507891905e221ba034c2ed05d22462017c10b000600bc0348343068e001403140698216050404e402f95ca105c085809d00d20494036802f072e03ac0cc85ae80db0c241cf402f872e01a4188810b013a1324017803d06e60d0c1a5809f02e6165a034c10b082e0274264804d005e00f42d785f506860d1c20580bd07820dcc02480e7020e01a2017c41702160274264800503de0dd41a38309005e014413f80a0805f042c20b809d099207bc57280eb06960014029806d019e1bfc017807f11060d5c43a407f85e223f2017c02f05e2221a036c10b013a105c264800500a607bc1848ae509ca0d2c1ba82d5073e029c10b8417016a03b4089807f00d9029e085809d15ca0da402340a58bfa0bc431640a1804e04d204ec09705a60e9204bc6510006106c327406b80ce009c0f640618086001a02fc363014d01460f1864680870c143234041813a191a01bc3030c8d009e1c98646804313ec323401f8016) (q (ReplayFast.packedGroup 5 0x37c12181cd007a1b642a48589011a01e414740098156025c00481770c6617ea003c001000a02ac0058608800700040018005800e000415180050cae019400484bd0766106c165833f0b3e166416e82e714020f641fd83fd021e0b7c2c5805b06d9003604b84b90c55001e31f80018002001c0068397005a0332000c0070002003c00a80f30026003427e80e5065a1c8434a801b03aa11ec04d80bd07ea00d2003c397002600040cb8311002a003c093800d000a0ebc0728007014200ec008802a8003003c00a80f301620d2c00c822900760d2409380f701c60034000810d09fa004c121809f0e3a001407280e901a60164050839b00450066007801501e602c41a48018802300ec009800f019e01740088196802b0ba400f803b001e033c00a802f003a16fa00fc2e9003e0014029803b001e00540108309005e25cc4b6836f1281008600f800500a602ac00780fb01c602dc171841b13e9005600280ab003e00ec007801501ee03ec20d80e2803f007c009802700420144002800d008600dc0744021801a010400283ae8033003427e80c4802700ec007849b01620d0403380c9000a049c0098014801f003c00b8020801f00c400b800f145e00a4051400f807200c40078345002e028a007c00f0102006400681cd09fa005c03f839700ea06741ed8309015e011c239851d079500e60188081001a003c0e68019002e01141378213015e04ca018c017006200e406380cf08bd00e601d8017072e06e4006800f039a00c413785d10d321bb2018c017072e07b41978083010e117a011c99311260bbc4cb401f801a0184050400d800a003200ec0170696004601784ec801b0034008805300760e5c093801301ae02dc4b9401580a602dc4fa89ef05de22fa009c02f002500460068017072e004400a81ed03d228bc31481890ae20bfc04a4015801e026425084a90202005c0534011801a0044197805e8023005c1cb807c801b009c0338011002e003400a807700a100560138067002e0a22008c657002201b4092808f0c5209340a44011802200ec033802700c6004e06b80f68023019c013812900220282006c02700ce005c0f4800d00d500460948058801b0c5c09240098012007400c8017003d0026228801d0022005c1f586b7007200c4004803f0156046400e801109f2006400b841700ca114c22c845b097a003402b8023002a012c1fc82ef126626d4045895500262442025c119132a26dc02680db0cda022c09f828f01860d4a006c01108a200fc0558119003a005c032845908b60fac28882490a2e0b8c4ca89f101b6094455c8ae70cda26dc2bf81930d3a0152004c009007e) (ReplayFast.packedGroup 2 0x2ac3278001000a18fc1658007002e00ec00082a3000618fc03880fb03b6012448040078002000c038803b01f623fa002c0010c7e000415180e5016a00ec165800500920092002c025000201c407389008007001c00283eb000600cc05580970012186c04c800d0722))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20472 : (runProg 6 (evenMask 217) (s20472,get4 s20472 0) p20472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u26 := (R (R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90) u112 112)
  have u36 := (R (R (R (R (R Z5131 u20 20) u48 48) u84 84) u100 100) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u10 := (R u26 (R u14 (R u12 Z452 12) 14) 26)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s20472 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6440,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1381,Z2645,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6785 u68 68),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1603,(R u57 Z2941 57),(R (R Z5294 u48 48) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z7080 u10 10),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1897 u5 5),(R u62 Z3191 62),Z5788⟩,⟨⟨(R Z1124 u118 118),Z7520,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2339,Z3609,(R Z6124 u10 10)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6532,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1459,(R u120 Z2693 120),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R (R Z6844 u28 28) u44 44) u68 68),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R Z1654 u128 128),(R u121 Z2959 121),(R (R Z5466 u48 48) u112 112)⟩,⟨⟨Z917,(R Z7145 u10 10),Z917,Z917⟩,(R u7 Z1997 7),Z3257,(R (R Z5843 u48 48) u112 112)⟩,⟨⟨(R u71 Z1158 71),(R Z7588 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2418 43),Z3713,Z6204⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6620,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u126 Z1530 126),Z2758,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6887 u10 10),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1701 65),(R u57 Z3031 57),Z5517⟩,⟨⟨Z1041,Z7305,Z1041,Z1041⟩,Z2163,Z3384,(R Z5980 u68 68)⟩,⟨⟨(R u120 Z1223 120),Z7641,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u121 Z2544 121),Z3806,Z6288⟩⟩,⟨⟨⟨(R u65 Z422 65),Z6708,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1582,(R Z2850 u56 56),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u12 Z775 12),(R Z7042 u10 10),(R u12 Z775 12),(R u12 Z775 12)⟩,(R u43 (R u36 Z1770 36) 43),Z3107,Z5628⟩,⟨⟨(R Z1074 u69 69),Z7461,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z3525,Z6048⟩,⟨⟨Z1341,(R (R Z7765 u28 28) u44 44),Z1341,Z1341⟩,Z2602,Z3863,Z6360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6460,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1388,Z2658,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6791 u68 68),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1614,(R u57 Z2947 57),Z5301⟩,⟨⟨Z864,(R Z7087 u10 10),Z864,Z864⟩,(R u104 (R u102 Z1951 102) 104),(R u126 Z3205 126),Z5823⟩,⟨⟨(R Z1128 u118 118),(R Z7525 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2346,Z3615,(R Z6148 u10 10)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6554 u28 28) u44 44),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1472 u30 30),(R (R Z2716 u84 84) u100 100),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z651 u69 69),(R Z6849 u68 68),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1658 u128 128),(R u121 Z2963 121),(R (R Z5488 u48 48) u112 112)⟩,⟨⟨(R Z943 u3 3),(R Z7205 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u57 (R u43 Z2095 43) 57),(R Z3261 u128 128),(R (R Z5849 u48 48) u112 112)⟩,⟨⟨(R u71 Z1167 71),(R Z7594 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2448 u103 103) u107 107) u112 112),Z3739,Z6228⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6638 u44 44),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1553,(R Z2770 u118 118),(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u71 Z736 71),(R Z6894 u10 10),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1715 36),(R u121 Z3046 121),Z5560⟩,⟨⟨(R Z1049 u5 5),(R Z7355 u28 28),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2175,Z3433,(R Z5996 u68 68)⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R Z7714 u44 44),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u121 Z2551 121),Z3825,Z6304⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z6732 u10 10) u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1588,(R u120 Z2856 120),(R (R Z5215 u48 48) u112 112)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z7054 u10 10),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z3120 u128 128),(R (R Z5634 u48 48) u112 112)⟩,⟨⟨Z1079,Z7471,Z1079,Z1079⟩,Z2304,Z3563,Z6068⟩,⟨⟨Z1358,Z7780,Z1358,Z1358⟩,(R Z2612 u118 118),Z3873,Z6376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6484,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,Z2663,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u14 Z605 14),(R (R Z6802 u44 44) u68 68),(R u14 Z605 14),(R u14 Z605 14)⟩,Z1633,(R u121 Z2951 121),Z5423⟩,⟨⟨(R Z887 u20 20),(R (R Z7103 u10 10) u44 44),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u104 (R u102 Z1963 102) 104),Z3211,Z5828⟩,⟨⟨(R u7 Z1137 7),(R Z7535 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 (R u14 Z2367 14) 62),Z3661,Z6172⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z6576,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1479,Z2731,(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R Z6859 u44 44) u68 68),(R (R u14 (R Z677 u10 10) 14) u30 30),(R (R u14 (R Z677 u10 10) 14) u30 30)⟩,(R u1 Z1677 1),(R u126 (R u121 Z2997 121) 126),(R (R Z5493 u48 48) u112 112)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7217 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3320,Z5864⟩,⟨⟨(R u71 Z1174 71),(R Z7601 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2453 u103 103) u107 107),Z3776,Z6248⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6658 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1563,Z2825,(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z6942 u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1746,(R u121 Z3059 121),(R (R Z5566 u48 48) u112 112)⟩,⟨⟨Z1054,Z7409,Z1054,Z1054⟩,Z2186,Z3488,(R (R Z6014 u44 44) u68 68)⟩,⟨⟨(R u121 Z1277 121),(R Z7745 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2573,Z3837,Z6320⟩⟩,⟨⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z6744 u10 10) u44 44) u68 68),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,Z1592,(R Z2877 u103 103),Z5234⟩,⟨⟨(R u1 Z817 1),(R (R Z7064 u10 10) u44 44),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1828 36),(R u62 (R u57 Z3129 57) 62),Z5648⟩,⟨⟨Z1103,(R Z7484 u44 44),Z1103,Z1103⟩,Z2313,Z3569,(R Z6086 u44 44)⟩,⟨⟨(R Z1364 u28 28),(R Z7827 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2623,Z3877,Z6404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6508,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1442 u84 84) u90 90),Z2668,(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R Z625 u5 5),(R (R Z6814 u44 44) u68 68),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1643,(R u121 Z2955 121),Z5435⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7130 u10 10) u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u7 Z1992 7),(R Z3233 u64 64),(R (R Z5838 u48 48) u112 112)⟩,⟨⟨(R u7 Z1145 7),(R Z7568 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2401,Z3707,Z6188⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z6600,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,Z1496,Z2740,(R (R Z5123 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z6866 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1694 65),(R u57 (R u43 Z3021 43) 57),Z5504⟩,⟨⟨(R Z969 u67 67),(R Z7274 u44 44),(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z2157 u44 44) u58 58),Z3326,(R Z5964 u68 68)⟩,⟨⟨(R Z1203 u20 20),Z7615,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2535 121),Z3789,Z6264⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z6690 u44 44),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1578,Z2842,(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6972 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1758,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5579⟩,⟨⟨Z1067,(R Z7440 u44 44),Z1067,Z1067⟩,(R (R u43 Z2210 43) u44 44),Z3517,(R Z6028 u68 68)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7751 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R Z2584 u58 58),Z3859,Z6344⟩⟩,⟨⟨⟨Z493,(R Z6771 u68 68),Z493,Z493⟩,Z1598,(R u120 (R u104 Z2923 104) 120),Z5287⟩,⟨⟨(R u65 Z845 65),(R Z7073 u10 10),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1888,(R u126 (R u121 Z3155 121) 126),(R (R Z5770 u48 48) u112 112)⟩,⟨⟨Z1108,(R Z7497 u44 44),Z1108,Z1108⟩,Z2325,Z3591,(R Z6112 u10 10)⟩,⟨⟨Z1374,Z7852,Z1374,Z1374⟩,Z2632,Z3881,Z6416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6448,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1384,Z2646,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6786 u68 68),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1604,(R u57 Z2943 57),(R (R Z5296 u48 48) u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z7083 u10 10),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z1902 102),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5817 u48 48) u112 112)⟩,⟨⟨(R Z1125 u118 118),(R Z7522 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2342,Z3610,(R Z6136 u10 10)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6536 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1461,Z2694,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z6845 u28 28) u68 68),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R Z1655 u128 128),(R u121 Z2960 121),(R (R Z5481 u48 48) u112 112)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z7148 u10 10) u44 44),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,Z2083,(R Z3258 u128 128),(R (R Z5845 u48 48) u112 112)⟩,⟨⟨(R u71 Z1161 71),(R Z7589 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2420 43),Z3715,Z6208⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6624,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u126 Z1535 126),(R Z2766 u118 118),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z6891 u10 10) u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1703 65),(R u57 (R u43 Z3032 43) 57),Z5520⟩,⟨⟨(R Z1044 u5 5),(R Z7310 u28 28),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2164,Z3385,(R Z5984 u68 68)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z7656 u44 44),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u121 Z2547 121),Z3820,Z6292⟩⟩,⟨⟨⟨(R u65 Z424 65),Z6712,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1583,(R u120 Z2852 120),(R (R Z5188 u20 20) u84 84)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R (R Z7043 u10 10) u28 28),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,(R u43 (R u36 Z1773 36) 43),Z3117,Z5631⟩,⟨⟨(R Z1075 u69 69),(R Z7464 u44 44),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2295,Z3545,Z6052⟩,⟨⟨Z1352,Z7769,Z1352,Z1352⟩,(R Z2607 u118 118),Z3864,(R Z6362 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6464,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1389,Z2660,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u12 Z551 12),(R (R Z6796 u28 28) u68 68),(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R Z1627 u28 28) u30 30),(R (R u57 Z2948 57) u58 58),Z5308⟩,⟨⟨(R u26 Z873 26),(R Z7088 u10 10),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u104 (R u102 Z1952 102) 104),(R u126 Z3206 126),Z5824⟩,⟨⟨Z1129,(R Z7528 u28 28),Z1129,Z1129⟩,Z2348,Z3616,(R Z6160 u10 10)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6560 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1475,Z2722,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u14 Z654 14),(R (R Z6852 u44 44) u68 68),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1659,(R u121 Z2964 121),(R (R Z5489 u48 48) u112 112)⟩,⟨⟨Z954,Z7207,Z954,Z954⟩,(R u121 Z2115 121),Z3317,(R (R Z5852 u48 48) u112 112)⟩,⟨⟨(R u71 Z1169 71),(R Z7595 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2449 u103 103) u107 107) u112 112),Z3754,Z6232⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6644,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1554,(R u62 Z2777 62),(R (R Z5168 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z6897 u10 10) u44 44),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1726 36),(R u121 Z3048 121),Z5561⟩,⟨⟨Z1050,(R Z7401 u28 28),Z1050,Z1050⟩,Z2177,Z3443,(R Z6000 u68 68)⟩,⟨⟨(R u57 Z1248 57),Z7716,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2556,Z3830,Z6308⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z6733 u10 10) u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1589,(R u120 Z2858 120),Z5216⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R Z7059 u10 10),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z3123 u128 128),(R (R Z5636 u48 48) u112 112)⟩,⟨⟨Z1082,Z7472,Z1082,Z1082⟩,Z2306,Z3564,Z6072⟩,⟨⟨Z1359,(R Z7799 u44 44),Z1359,Z1359⟩,Z2613,Z3874,Z6380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6488,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,Z2664,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u14 Z606 14),(R Z6803 u68 68),(R u14 Z606 14),(R u14 Z606 14)⟩,Z1637,(R u121 Z2952 121),Z5426⟩,⟨⟨Z897,(R Z7107 u10 10),Z897,Z897⟩,(R u104 (R u102 Z1965 102) 104),Z3229,Z5831⟩,⟨⟨(R u7 Z1139 7),Z7543,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2380 126),Z3663,Z6176⟩⟩,⟨⟨⟨Z247,Z6580,Z247,Z247⟩,Z1481,Z2732,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z705,(R Z6860 u68 68),Z705,Z705⟩,(R u1 Z1678 1),Z3018,Z5494⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7223 u44 44),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3321,(R Z5956 u68 68)⟩,⟨⟨(R u71 Z1175 71),Z7603,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2509 57),Z3778,Z6252⟩⟩,⟨⟨⟨Z387,Z6664,Z387,Z387⟩,Z1566,Z2836,(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z6949 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1755 102),Z3071,(R (R Z5568 u48 48) u112 112)⟩,⟨⟨Z1058,(R Z7413 u28 28),Z1058,Z1058⟩,Z2187,Z3498,(R (R Z6016 u44 44) u68 68)⟩,⟨⟨(R u121 Z1279 121),(R Z7746 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2576,Z3841,Z6324⟩⟩,⟨⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z6746 u10 10) u68 68),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1594,(R u120 (R u104 Z2910 104) 120),(R (R Z5240 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z7066 u10 10),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1834 36),(R u62 (R u57 Z3130 57) 62),Z5649⟩,⟨⟨Z1104,Z7486,Z1104,Z1104⟩,Z2318,Z3570,Z6092⟩,⟨⟨Z1369,(R Z7828 u44 44),Z1369,Z1369⟩,Z2626,Z3878,Z6408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6512,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u36 Z2669 36),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z637,(R Z6818 u68 68),Z637,Z637⟩,Z1644,(R u121 Z2956 121),Z5438⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z7133 u10 10) u28 28) u44 44),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u7 Z1993 7),(R Z3234 u64 64),(R (R Z5839 u48 48) u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z7574 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2413 43),Z3708,Z6192⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6604,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1497,Z2741,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z6867 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),(R u57 Z3022 57),Z5505⟩,⟨⟨Z1023,Z7275,Z1023,Z1023⟩,(R (R (R Z2159 u10 10) u44 44) u58 58),Z3333,(R Z5968 u68 68)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),Z7630,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u121 Z2538 121),Z3801,Z6268⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z6694 u44 44),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1579,Z2843,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨Z754,Z6980,Z754,Z754⟩,(R Z1762 u100 100),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5580⟩,⟨⟨(R Z1070 u69 69),(R Z7445 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R (R Z2289 u100 100) u107 107) u112 112),Z3519,Z6036⟩,⟨⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R Z7752 u28 28),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,Z2589,Z3860,Z6348⟩⟩,⟨⟨⟨(R u43 (R u12 Z500 12) 43),(R Z6772 u68 68),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,Z1600,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z5288⟩,⟨⟨(R u65 Z847 65),(R Z7074 u10 10),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1893 u5 5) u38 38),(R u126 (R u121 Z3156 121) 126),(R (R Z5772 u48 48) u112 112)⟩,⟨⟨Z1113,(R Z7502 u28 28),Z1113,Z1113⟩,Z2332,Z3593,(R Z6115 u10 10)⟩,⟨Z1375,Z2634,Z3882,Z6420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6452,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1385,Z2647,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z6789 u44 44) u68 68),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1605,(R u57 Z2944 57),(R (R Z5297 u48 48) u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z7084 u10 10),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u102 Z1905 102),(R u126 Z3198 126),(R (R Z5819 u48 48) u112 112)⟩,⟨⟨(R Z1126 u118 118),(R Z7523 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2344,Z3612,(R Z6138 u10 10)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6544 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1469 u30 30),(R u120 Z2697 120),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R Z6846 u28 28) u68 68),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R Z1656 u128 128),(R u121 Z2961 121),Z5484⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z7154 u10 10) u44 44),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u57 (R u43 Z2086 43) 57),(R Z3259 u128 128),(R (R Z5846 u48 48) u112 112)⟩,⟨⟨(R u71 Z1163 71),(R Z7591 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2425 u48 48),Z3716,Z6212⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6628,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u126 Z1541 126),(R Z2767 u118 118),(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z6892 u10 10),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1704 65),(R u57 Z3033 57),Z5547⟩,⟨⟨(R Z1046 u5 5),(R Z7322 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2171,Z3386,(R Z5988 u68 68)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z7669 u44 44),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u121 Z2548 121),Z3823,Z6296⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z6713 u10 10) u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1584,(R u120 Z2853 120),(R (R Z5189 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R Z7049 u10 10) u44 44),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z3118 u128 128),(R (R Z5632 u48 48) u112 112)⟩,⟨⟨Z1076,Z7466,Z1076,Z1076⟩,Z2297,Z3546,Z6056⟩,⟨⟨Z1353,Z7774,Z1353,Z1353⟩,(R Z2608 u118 118),Z3866,(R Z6364 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6468,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1390,Z2661,(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44),(R Z6798 u68 68),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z569 u10 10) 12) u28 28) u44 44)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2949 121),Z5309⟩,⟨⟨(R u26 Z882 26),(R (R Z7091 u10 10) u44 44),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u104 (R u102 Z1954 102) 104),(R u126 Z3209 126),Z5826⟩,⟨⟨(R u7 Z1132 7),(R Z7529 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2354 62),Z3619,(R Z6162 u10 10)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6568 u28 28),(R Z87 u68 68),(R Z87 u68 68)⟩,Z1476,Z2723,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u14 Z661 14),(R Z6854 u68 68),(R u14 Z661 14),(R u14 Z661 14)⟩,(R u1 Z1666 1),(R u126 (R u121 Z2992 121) 126),(R (R Z5490 u48 48) u112 112)⟩,⟨⟨Z958,(R Z7211 u44 44),Z958,Z958⟩,(R u121 Z2117 121),Z3318,Z5855⟩,⟨⟨(R u71 Z1171 71),(R Z7596 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2451 u103 103) u112 112),Z3756,Z6236⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6648,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1557,(R u62 Z2781 62),(R (R Z5171 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z6899 u10 10),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 Z1743 102),(R u121 Z3055 121),Z5562⟩,⟨⟨Z1051,Z7403,Z1051,Z1051⟩,Z2183,Z3456,(R Z6004 u68 68)⟩,⟨⟨(R u121 Z1274 121),(R Z7742 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2560,Z3833,(R Z6312 u28 28)⟩⟩,⟨⟨⟨Z436,(R (R Z6737 u10 10) u68 68),Z436,Z436⟩,Z1590,(R u120 Z2860 120),Z5222⟩,⟨⟨Z811,(R Z7060 u10 10),Z811,Z811⟩,(R u36 Z1821 36),Z3124,(R (R Z5637 u48 48) u112 112)⟩,⟨⟨Z1088,Z7477,Z1088,Z1088⟩,Z2308,Z3566,Z6076⟩,⟨⟨Z1360,(R Z7813 u44 44),Z1360,Z1360⟩,Z2619,Z3875,Z6392⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6492,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1427,Z2665,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u14 Z609 14),(R Z6804 u68 68),(R u14 Z609 14),(R u14 Z609 14)⟩,Z1638,(R u121 Z2953 121),Z5427⟩,⟨⟨Z909,(R (R Z7128 u10 10) u28 28),Z909,Z909⟩,(R (R u102 Z1975 102) u118 118),Z3230,Z5833⟩,⟨⟨(R u7 Z1141 7),(R Z7548 u44 44),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 (R u102 Z2382 102) 126),Z3668,Z6180⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6592,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1487,Z2735,(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z6863 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1689 65),(R u57 Z3019 57),Z5497⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7244 u44 44),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2131 u107 107),Z3322,(R (R Z5958 u10 10) u68 68)⟩,⟨⟨Z1177,(R Z7608 u44 44),Z1177,Z1177⟩,(R u57 Z2512 57),Z3780,(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6668,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1574,Z2837,(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z748 71),Z6957,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u102 Z1756 102),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5571 u48 48) u112 112)⟩,⟨⟨Z1060,(R Z7419 u44 44),Z1060,Z1060⟩,Z2188,Z3501,(R Z6020 u68 68)⟩,⟨⟨(R u121 Z1280 121),(R Z7748 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2581 u58 58),Z3854,Z6328⟩⟩,⟨⟨⟨(R (R Z491 u78 78) u90 90),(R Z6749 u68 68),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1595,(R u120 Z2911 120),Z5243⟩,⟨⟨(R u65 Z840 65),(R Z7068 u10 10),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,(R u62 (R u57 Z3131 57) 62),(R (R Z5761 u48 48) u112 112)⟩,⟨⟨Z1105,Z7488,Z1105,Z1105⟩,Z2320,Z3572,Z6100⟩,⟨⟨Z1372,Z7830,Z1372,Z1372⟩,Z2629,Z3879,(R Z6410 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6524,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u36 Z2674 36),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z641,(R (R Z6835 u44 44) u68 68),Z641,Z641⟩,Z1646,(R u121 Z2957 121),Z5439⟩,⟨⟨(R Z915 u90 90),(R (R Z7135 u10 10) u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u7 Z1995 7),(R Z3235 u64 64),(R (R Z5841 u48 48) u112 112)⟩,⟨⟨(R u7 Z1148 7),(R Z7578 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2415,Z3710,(R Z6196 u28 28)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6608,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1498,Z2744,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z6879 u44 44) u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1698 65),(R u57 Z3029 57),Z5513⟩,⟨⟨Z1032,Z7276,Z1032,Z1032⟩,(R (R Z2161 u10 10) u58 58),Z3372,(R Z5972 u68 68)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z7631,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,(R u121 Z2541 121),Z3803,Z6272⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6700 u44 44),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1580,(R Z2848 u56 56),(R (R Z5182 u20 20) u84 84)⟩,⟨⟨Z758,(R Z6982 u28 28),Z758,Z758⟩,Z1765,Z3105,Z5582⟩,⟨⟨(R Z1072 u69 69),(R Z7446 u28 28),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z3521,Z6040⟩,⟨⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R Z7763 u28 28) u44 44),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,Z2590,Z3861,Z6352⟩⟩,⟨⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z6775 u44 44) u68 68),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1601,(R u57 Z2939 57),(R (R Z5292 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z7075 u10 10),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1894 u5 5) u38 38),(R u126 (R u121 Z3157 121) 126),(R (R Z5773 u48 48) u112 112)⟩,⟨⟨Z1114,Z7510,Z1114,Z1114⟩,Z2334,Z3595,(R Z6116 u10 10)⟩,⟨Z1376,Z2635,Z3886,Z6424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6456 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1386,Z2649,(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z6790 u68 68),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1606,(R u57 Z2946 57),Z5298⟩,⟨⟨Z859,(R (R Z7085 u10 10) u28 28),Z859,Z859⟩,(R (R Z1923 u69 69) u103 103),(R u126 Z3199 126),(R (R Z5821 u48 48) u112 112)⟩,⟨⟨(R Z1127 u118 118),(R Z7524 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2345,Z3613,(R Z6144 u10 10)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6548 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1470 u30 30),(R u120 Z2703 120),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z6848 u68 68),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,(R Z1657 u128 128),(R u121 Z2962 121),Z5487⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7184 u44 44),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u57 Z2089 57),(R Z3260 u128 128),(R (R Z5848 u48 48) u112 112)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7593 u28 28) u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2443,Z3737,Z6224⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),Z6632,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,(R (R Z1547 u78 78) u90 90),(R Z2769 u118 118),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z733 71),(R Z6893 u10 10),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1712,(R u121 Z3045 121),(R (R Z5559 u48 48) u112 112)⟩,⟨⟨(R Z1047 u5 5),(R Z7354 u28 28),(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2173,Z3388,(R (R Z5992 u28 28) u68 68)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R Z7701 u44 44),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u121 Z2550 121),Z3824,Z6300⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z6727 u44 44) u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1585,(R u120 Z2855 120),(R (R Z5192 u20 20) u84 84)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z7051 u10 10),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z3119 u128 128),(R (R Z5633 u48 48) u112 112)⟩,⟨⟨Z1077,(R Z7470 u44 44),Z1077,Z1077⟩,Z2299,Z3547,Z6060⟩,⟨⟨Z1355,(R Z7778 u44 44),Z1355,Z1355⟩,(R Z2611 u118 118),Z3868,Z6368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6472,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1391,Z2662,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z599,(R Z6799 u68 68),Z599,Z599⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2950 121),Z5418⟩,⟨⟨(R u26 Z884 26),(R (R Z7097 u10 10) u28 28),(R u26 Z884 26),(R u26 Z884 26)⟩,(R u104 (R u102 Z1961 102) 104),(R (R u126 (R Z3210 u118 118) 126) u128 128),Z5827⟩,⟨⟨(R u7 Z1135 7),(R Z7530 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u14 Z2358 14) 62),Z3620,(R Z6168 u10 10)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z6572,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1478,Z2729,(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R Z6857 u68 68),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,(R u1 Z1672 1),(R u126 (R u121 Z2996 121) 126),(R (R Z5492 u48 48) u112 112)⟩,⟨⟨Z961,Z7213,Z961,Z961⟩,(R u121 Z2119 121),Z3319,Z5858⟩,⟨⟨(R u71 Z1172 71),Z7598,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2452 u103 103) u107 107) u112 112),Z3763,Z6244⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6652,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1560,(R u62 Z2790 62),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z6913 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u102 Z1744 102),(R u121 Z3057 121),Z5565⟩,⟨⟨Z1053,(R Z7407 u44 44),Z1053,Z1053⟩,Z2185,Z3458,(R Z6008 u68 68)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7744 u28 28) u44 44),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2572,Z3835,Z6316⟩⟩,⟨⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z6738 u10 10) u28 28) u68 68),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z1591,Z2869,Z5231⟩,⟨⟨(R u1 Z814 1),(R Z7061 u10 10),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1822 36),(R u62 (R u57 Z3125 57) 62),Z5646⟩,⟨⟨Z1089,(R Z7483 u44 44),Z1089,Z1089⟩,Z2310,Z3568,Z6080⟩,⟨⟨Z1361,Z7815,Z1361,Z1361⟩,Z2620,Z3876,Z6400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6500,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2666,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z615,(R (R Z6808 u28 28) u68 68),Z615,Z615⟩,Z1640,(R u121 Z2954 121),Z5430⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7129 u10 10) u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u7 Z1990 7),Z3231,Z5834⟩,⟨⟨(R u7 Z1143 7),Z7549,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 (R u102 Z2391 102) 126),Z3670,Z6184⟩⟩,⟨⟨⟨(R u102 Z292 102),Z6596,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1495,Z2738,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z6865 u44 44) u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1692 65),(R u57 Z3020 57),Z5502⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z7253 u28 28) u44 44),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2136,Z3325,(R (R Z5960 u10 10) u68 68)⟩,⟨⟨Z1182,(R Z7614 u44 44),Z1182,Z1182⟩,(R u57 Z2518 57),Z3787,Z6260⟩⟩,⟨⟨⟨(R u1 Z404 1),Z6672,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1577,Z2839,(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u71 Z749 71),(R Z6961 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u102 Z1757 102),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5573⟩,⟨⟨Z1064,Z7421,Z1064,Z1064⟩,(R u43 Z2207 43),Z3505,(R Z6024 u68 68)⟩,⟨⟨(R Z1282 u90 90),(R (R Z7750 u28 28) u44 44),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2582 u58 58),Z3858,Z6340⟩⟩,⟨⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z6769 u28 28) u68 68),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,Z1597,(R u120 (R u104 Z2914 104) 120),Z5246⟩,⟨⟨(R u65 Z843 65),(R (R Z7072 u10 10) u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1885,(R u126 (R u121 Z3151 121) 126),(R (R Z5768 u48 48) u112 112)⟩,⟨⟨Z1107,(R Z7491 u28 28),Z1107,Z1107⟩,Z2321,Z3589,(R Z6104 u10 10)⟩,⟨⟨Z1373,Z7831,Z1373,Z1373⟩,Z2631,Z3880,(R Z6412 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6528,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1447,(R u36 Z2680 36),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨Z644,(R (R Z6842 u28 28) u68 68),Z644,Z644⟩,Z1649,(R u121 Z2958 121),Z5442⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7137 u10 10),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u7 Z1996 7),Z3254,(R (R Z5842 u48 48) u112 112)⟩,⟨⟨(R u7 Z1149 7),(R Z7584 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2417,Z3712,Z6200⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6614 u44 44),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1499,Z2745,(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z6881 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1700 65),(R u57 (R u43 Z3030 43) 57),Z5516⟩,⟨⟨Z1038,(R Z7288 u44 44),Z1038,Z1038⟩,(R (R (R Z2162 u10 10) u44 44) u58 58),Z3382,(R Z5976 u68 68)⟩,⟨⟨(R u120 Z1212 120),(R Z7633 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 Z2542 121),Z3805,Z6284⟩⟩,⟨⟨⟨(R u65 Z421 65),Z6704,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1581,(R Z2849 u56 56),(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R u14 (R u12 Z770 12) 14),Z6990,(R u14 (R u12 Z770 12) 14),(R u14 (R u12 Z770 12) 14)⟩,(R u36 Z1768 36),Z3106,Z5583⟩,⟨⟨(R Z1073 u69 69),(R (R Z7449 u28 28) u44 44),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3524,Z6044⟩,⟨⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z7764 u28 28) u44 44),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,Z2596,Z3862,Z6356⟩⟩,⟨⟨⟨Z531,(R (R Z6783 u28 28) u68 68),Z531,Z531⟩,Z1602,(R u57 Z2940 57),(R (R Z5293 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R Z7078 u10 10) u44 44),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1895 u5 5) u38 38),(R u62 Z3182 62),Z5785⟩,⟨⟨Z1119,(R Z7512 u28 28),Z1119,Z1119⟩,Z2336,Z3596,(R Z6120 u10 10)⟩,⟨Z1379,Z2642,(R (R Z5058 u20 20) u84 84),Z6428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20472 ok20472)
