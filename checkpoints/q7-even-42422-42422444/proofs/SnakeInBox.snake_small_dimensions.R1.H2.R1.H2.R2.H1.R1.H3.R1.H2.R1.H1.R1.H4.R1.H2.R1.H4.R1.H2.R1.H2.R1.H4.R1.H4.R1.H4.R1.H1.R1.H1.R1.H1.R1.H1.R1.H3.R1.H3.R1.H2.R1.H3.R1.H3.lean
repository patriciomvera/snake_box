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
private def s12592 : Store4 := (node (node (node (node (node (lf 155653) (lf 128657491845314) (lf 3424597) (lf 972885284402790462)) (node (lf 981886983952621714) (lf 7181475939) (lf 128655343566906) (lf 981886983952621714)) (node (lf 846773498580123812) (lf 17114718443) (lf 137998641561608) (lf 846773498580123812)) (node (lf 9224227824150619963546) (lf 2056411) (lf 138001058660388) (lf 9224227824150619963546))) (node (node (lf 4630585349) (lf 6107603027) (lf 3285391) (lf 4630585349)) (node (lf 11476967587) (lf 1099005867797004484) (lf 8634031084182186917932) (lf 11476967587)) (node (lf 11879702695) (lf 811059) (lf 1130485979237498892) (lf 11879702695)) (node (lf 17114325175) (lf 3162371) (lf 1130511270018580522) (lf 17114325175))) (node (node (lf 1425566) (lf 16644776148) (lf 3416479) (lf 1425566)) (node (lf 125355869642884) (lf 8781695141208057757862) (lf 9150639002936354357302) (lf 125355869642884)) (node (lf 450611) (lf 1728691) (lf 1130494775867523092) (lf 450611)) (node (lf 13356277955) (lf 3293455) (lf 1130511271360757822) (lf 13356277955))) (node (node (lf 1237015) (lf 9224371956933029609626) (lf 1917034) (lf 1237015)) (node (lf 102816082649251) (lf 109412288167125515646877738) (lf 9371927890719907987540) (lf 102816082649251)) (node (lf 135802102669479) (lf 17114783927) (lf 1130525562327777302) (lf 135802102669479)) (node (lf 15436669122) (lf 3244337) (lf 1130534361910591562) (lf 15436669122)))) (node (node (node (lf 548899) (lf 14832722061) (lf 3440987) (lf 1044957173837004894)) (node (lf 10671579287) (lf 15369789635) (lf 128657491050586) (lf 10671579287)) (node (lf 1433647) (lf 17114718383) (lf 137999849668616) (lf 1433647)) (node (lf 1548461) (lf 2056381) (lf 1130525563267301412) (lf 1548461))) (node (node (lf 4630814725) (lf 14295916691) (lf 3391859) (lf 4630814725)) (node (lf 15235080355) (lf 1892455) (lf 8634058105779951190060) (lf 15235080355)) (node (lf 12819226795) (lf 2056437) (lf 1130500272888872972) (lf 12819226795)) (node (lf 140200551866543) (lf 3227907) (lf 1130531061228175402) (lf 140200551866543))) (node (node (lf 5570256915) (lf 52232909905947) (lf 3539325) (lf 5570256915)) (node (lf 127005875298467) (lf 1908841) (lf 9371900854828492554298) (lf 127005875298467)) (node (lf 12282388643) (lf 2007253) (lf 1130514567077117972) (lf 12282388643)) (node (lf 15235342531) (lf 3293463) (lf 1130534361105285182) (lf 15235342531))) (node (node (lf 10604437650) (lf 1810645) (lf 125356808634426) (lf 10604437650)) (node (lf 1053944578930204834) (lf 1126030764498763946) (lf 8486529214475047567450) (lf 1053944578930204834)) (node (lf 9076653869361651826838) (lf 206716307161192) (lf 1130494776270176282) (lf 9076653869361651826838)) (node (lf 7047012361) (lf 3473717) (lf 122060286967816) (lf 7047012361)))) (node (node (node (lf 1597573) (lf 120959836651660) (lf 3514795) (lf 1597573)) (node (lf 14966579351) (lf 15772442819) (lf 139653278580836) (lf 14966579351)) (node (lf 7449485359) (lf 1908913) (lf 138001460477960) (lf 7449485359)) (node (lf 1432213954964701230) (lf 69826438225983) (lf 1130507971215212582) (lf 1432213954964701230))) (node (node (lf 13221798021) (lf 186922681532436) (lf 3408249) (lf 13221798021)) (node (lf 1351717) (lf 56631493189671) (lf 8633913996089433210934) (lf 1351717)) (node (lf 16040583343) (lf 2056439) (lf 1130512367516958732) (lf 16040583343)) (node (lf 12685090993) (lf 3178761) (lf 1130514568956166192) (lf 12685090993))) (node (node (lf 14161240211) (lf 12765696389844703002650) (lf 3441023) (lf 14161240211)) (node (lf 1400875) (lf 15638257893) (lf 9371927876426256826426) (lf 1400875)) (node (lf 20669939748) (lf 8121147447) (lf 1130494776001740822) (lf 20669939748)) (node (lf 14295802051) (lf 3227943) (lf 1130531062973005892) (lf 14295802051))) (node (node (lf 6107389979) (lf 1040479) (lf 100067101294636) (lf 6107389979)) (node (lf 26941055131661) (lf 7315742765) (lf 8634112174264247173210) (lf 26941055131661)) (node (lf 34638576115739) (lf 1121531563521933496) (lf 1130507970409906202) (lf 34638576115739)) (node (lf 58829979607107) (lf 3440955) (lf 972862191839690772) (lf 58829979607107)))) (node (node (node (lf 106663500726404) (lf 6375989319) (lf 3359083) (lf 106663500726404)) (node (lf 2617548835) (lf 57731139018789) (lf 9371765739143089799212) (lf 2617548835)) (node (lf 4228243495) (lf 974931) (lf 16846094344) (lf 4228243495)) (node (lf 12819325087) (lf 1148555360443678942) (lf 1130534359494672422) (lf 12819325087))) (node (node (lf 11543879812) (lf 9003002018649834291348) (lf 3187075) (lf 11543879812)) (node (lf 94569074278532) (lf 131407277777063) (lf 8634058111277509328950) (lf 94569074278532)) (node (lf 20401496110) (lf 2056419) (lf 1130534357749841932) (lf 20401496110)) (node (lf 12617973936) (lf 3162383) (lf 138001998348358) (lf 12617973936))) (node (node (lf 10000416900) (lf 122610245066907) (lf 1736788) (lf 10000416900)) (node (lf 10994736881380318609451) (lf 61030211084331) (lf 8412697198885266473044) (lf 10994736881380318609451)) (node (lf 34638307680295) (lf 17114800375) (lf 1130507970141470742) (lf 34638307680295)) (node (lf 15369543813) (lf 3195179) (lf 1130531063107223622) (lf 15369543813))) (node (node (lf 102265185853586) (lf 17047478430) (lf 128654404042796) (lf 102265185853586)) (node (lf 103915460059301) (lf 69826438324303) (lf 9150621013826612281444) (lf 103915460059301)) (node (lf 11585104749883086422042) (lf 1007707) (lf 1130525562596212762) (lf 11585104749883086422042)) (node (lf 12175328519692063694914) (lf 3547567) (lf 999917876343980080) (lf 12175328519692063694914))))) (node (node (node (node (lf 286725) (lf 1663173) (lf 3539285) (lf 999917877686157380)) (node (lf 221205) (lf 7181492323) (lf 128657088397396) (lf 221205)) (node (lf 846773498580123788) (lf 16040943791) (lf 137998775795720) (lf 846773498580123788)) (node (lf 9224218816401005428890) (lf 2056379) (lf 1130507971080994852) (lf 9224218816401005428890))) (node (node (lf 1409392645) (lf 745555) (lf 3309935) (lf 1409392645)) (node (lf 12013838499) (lf 1099005867797004452) (lf 9371900847131911159852) (lf 12013838499)) (node (lf 12819243183) (lf 679987) (lf 1130493675819008012) (lf 12819243183)) (node (lf 17114325167) (lf 3187075) (lf 1130512369530224682) (lf 17114325167))) (node (node (lf 1204243) (lf 1777876) (lf 3441021) (lf 1204243)) (node (lf 1324087980348203042) (lf 9076843046387410583718) (lf 9371999931821271629878) (lf 1324087980348203042)) (node (lf 483379) (lf 9224480056518695862450) (lf 1130500273425743892) (lf 483379)) (node (lf 13624713411) (lf 3162391) (lf 1130512370872401982) (lf 13624713411))) (node (node (lf 3691175955) (lf 9224362949183415074970) (lf 2031736) (lf 3691175955)) (node (lf 837765199746654370) (lf 109412288176132714901618730) (lf 9150611997831264501844) (lf 837765199746654370)) (node (lf 7010591510958326464662) (lf 16577781943) (lf 1130531059885998102) (lf 7010591510958326464662)) (node (lf 1884359) (lf 3375413) (lf 1130531064717836382) (lf 1884359)))) (node (node (node (lf 1161964990027153412) (lf 1810629) (lf 3490139) (lf 1161964990027153412)) (node (lf 12819095707) (lf 15369789603) (lf 139652607492186) (lf 12819095707)) (node (lf 3288719403) (lf 1144045712696983726) (lf 138000118136840) (lf 3288719403)) (node (lf 1564735) (lf 2007229) (lf 1130534359360454692) (lf 1564735))) (node (node (lf 10000375941) (lf 186922681647172) (lf 3424627) (lf 10000375941)) (node (lf 12013887651) (lf 61029942616135) (lf 8486529189186280128556) (lf 12013887651)) (node (lf 16040452267) (lf 2007267) (lf 138001058463756) (lf 16040452267)) (node (lf 140200551866527) (lf 3252619) (lf 1130534359763107882) (lf 140200551866527))) (node (node (lf 10403094675) (lf 52232909840411) (lf 3359103) (lf 10403094675)) (node (lf 100067236438178) (lf 66527500755045) (lf 8412697184591615311930) (lf 100067236438178)) (node (lf 12282388627) (lf 2023543) (lf 1130525562193559572) (lf 12282388627)) (node (lf 15235375299) (lf 3195163) (lf 1130512371275055172) (lf 15235375299))) (node (node (lf 1269787) (lf 1826911) (lf 125358553464916) (lf 1269787)) (node (lf 1053944579064422562) (lf 1126030764498567338) (lf 8634103167064992415834) (lf 1053944579064422562)) (node (lf 9076653868811560468630) (lf 25233924214) (lf 1130496975293464602) (lf 9076653868811560468630)) (node (lf 7046995977) (lf 3522869) (lf 130856380121096) (lf 7046995977)))) (node (node (node (lf 1335443) (lf 5302214727) (lf 3391845) (lf 1335443)) (node (lf 14966841503) (lf 1876069) (lf 139653412798566) (lf 14966841503)) (node (lf 3154468903) (lf 15973810352) (lf 138001863180296) (lf 3154468903)) (node (lf 11732696719070832541742) (lf 14093884496544902529118) (lf 1130512369261789222) (lf 11732696719070832541742))) (node (node (lf 17716813828) (lf 9003002018649834406084) (lf 3424633) (lf 17716813828)) (node (lf 6778363941) (lf 65428391780391) (lf 8043735279319965663286) (lf 6778363941)) (node (lf 1450033) (lf 2023651) (lf 1130514566540247052) (lf 1450033)) (node (lf 104466222612656) (lf 3227913) (lf 1130525564072607792) (lf 104466222612656))) (node (node (lf 7748434236364146507923) (lf 12765696389844702937114) (lf 1409068) (lf 7748434236364146507923)) (node (lf 58827831877675) (lf 16712016103) (lf 8634103149472806371386) (lf 58827831877675)) (node (lf 20669939732) (lf 8523800679) (lf 1130496975025029142) (lf 20669939732)) (node (lf 15369543875) (lf 3260711) (lf 1130534361507938372) (lf 15369543875))) (node (node (lf 1270064576834265106) (lf 8523604059) (lf 102266124582956) (lf 1270064576834265106)) (node (lf 59926672416805) (lf 7315693613) (lf 9371981937213971415130) (lf 59926672416805)) (node (lf 34638576050203) (lf 2056315) (lf 1130511268944838682) (lf 34638576050203)) (node (lf 1486237360290619458) (lf 3506491) (lf 7231862348601457147924) (lf 1486237360290619458)))) (node (node (node (lf 872488965) (lf 7449731143) (lf 3441003) (lf 872488965)) (node (lf 2885984291) (lf 59930162274341) (lf 8633913990591875072044) (lf 2885984291)) (node (lf 7449468967) (lf 974899) (lf 138003608223752) (lf 7449468967)) (node (lf 17114325179) (lf 1148555360443678910) (lf 1130500274902138922) (lf 17114325179))) (node (node (lf 647215) (lf 6376022087) (lf 3219847) (lf 647215)) (node (lf 125355869642914) (lf 131407143297191) (lf 8486529194683838267446) (lf 125355869642914)) (node (lf 11879702701) (lf 2056371) (lf 1130485979774369812) (lf 11879702701)) (node (lf 1597507) (lf 3211535) (lf 138002266783818) (lf 1597507))) (node (node (lf 14228299922) (lf 122610245001371) (lf 1785946) (lf 14228299922)) (node (lf 10994736881380318601250) (lf 61030076801067) (lf 8486484175180238897236) (lf 10994736881380318601250)) (node (lf 34638307581975) (lf 16712130791) (lf 1130511268676403222) (lf 34638307581975)) (node (lf 1026937276495052932) (lf 3244331) (lf 1130534361642156102) (lf 1026937276495052932))) (node (node (lf 119857371898002) (lf 139652943790238) (lf 139649520484396) (lf 119857371898002)) (node (lf 95119232770189) (lf 13503516619794991923246) (lf 9150639028225121796196) (lf 95119232770189)) (node (lf 105015911211163) (lf 1007675) (lf 1130531060154433562) (lf 105015911211163)) (node (lf 14698504387) (lf 3195211) (lf 118760007991358) (lf 14698504387))))) (node (node (node (node (lf 286739) (lf 1810635) (lf 3359067) (lf 1071975471724216388)) (node (lf 221197) (lf 15504023779) (lf 139652204838996) (lf 221197)) (node (lf 846771849111306380) (lf 17114718439) (lf 137999044263944) (lf 846771849111306380)) (node (lf 1548475) (lf 25502367852) (lf 1130512369127571492) (lf 1548475))) (node (node (lf 2483134469) (lf 14698586323) (lf 3482023) (lf 2483134469)) (node (lf 11476983971) (lf 1099004218327990436) (lf 8412697176895033917484) (lf 11476983971)) (node (lf 16040468655) (lf 13651140118577370775602) (lf 1130494775330652172) (lf 16040468655)) (node (lf 17114325151) (lf 3195139) (lf 1130514568553513002) (lf 17114325151))) (node (node (lf 1812127763) (lf 2031833) (lf 3473789) (lf 1812127763)) (node (lf 1324114368627269666) (lf 9076870068535266164902) (lf 8412670162993851039802) (lf 1324114368627269666)) (node (lf 3959873587) (lf 2040053) (lf 1130507970007253012) (lf 3959873587)) (node (lf 13624729795) (lf 3227927) (lf 1130514569895690302) (lf 13624729795))) (node (node (lf 152835740327954) (lf 14832853205) (lf 2080894) (lf 152835740327954)) (node (lf 1053937981860438178) (lf 131407411962027) (lf 9371972926716181774420) (lf 1053937981860438178)) (node (lf 9076653869361651925142) (lf 2039929) (lf 1130534358420930582) (lf 9076653869361651925142)) (node (lf 15436669122) (lf 3391797) (lf 1130534363252768862) (lf 15436669122)))) (node (node (node (lf 1204357) (lf 1613965) (lf 3318163) (lf 1204357)) (node (lf 14966579355) (lf 15772475619) (lf 126459138850916) (lf 14966579355)) (node (lf 3288719399) (lf 1958121) (lf 138000520839176) (lf 3288719399)) (node (lf 69823216705591) (lf 137455329837244) (lf 1130496976098770982) (lf 69823216705591))) (node (node (lf 11074117765) (lf 186922681647124) (lf 3252619) (lf 11074117765)) (node (lf 15235113123) (lf 57731273252903) (lf 9150611975841031946284) (lf 15235113123)) (node (lf 12819226791) (lf 2007251) (lf 1130507969470382092) (lf 12819226791)) (node (lf 9371806279240076607646) (lf 3318163) (lf 1130507971886301232) (lf 9371806279240076607646))) (node (node (lf 10403111059) (lf 50033349713947) (lf 3383707) (lf 10403111059)) (node (lf 126455515504802) (lf 8121032807) (lf 8486484160886587736122) (lf 126455515504802)) (node (lf 12550824099) (lf 8523817079) (lf 1130534358286712852) (lf 12550824099)) (node (lf 1613893) (lf 3244315) (lf 1130514570298343492) (lf 1613893))) (node (node (lf 3959644179) (lf 778331) (lf 139652607492186) (lf 3959644179)) (node (lf 1417261) (lf 1126029114627145898) (lf 9150612001129799385178) (lf 1417261)) (node (lf 16711622839) (lf 25233924200) (lf 1130500273828397082) (lf 16711622839)) (node (lf 1663051) (lf 3359035) (lf 972858892767887372) (lf 1663051)))) (node (node (node (lf 1597587) (lf 6375989323) (lf 3424613) (lf 1597587)) (node (lf 999903581552459926) (lf 59930162520101) (lf 8412535047308448284716) (lf 999903581552459926)) (node (lf 4228243499) (lf 1007735) (lf 138001997414408) (lf 4228243499)) (node (lf 12819325111) (lf 14093884496544902529086) (lf 1130514568285077542) (lf 12819325111))) (node (node (lf 147337511018500) (lf 9003002018649834406036) (lf 3449251) (lf 147337511018500)) (node (lf 125905692565667) (lf 61029808136231) (lf 8634031089679745056822) (lf 125905692565667)) (node (lf 167129056133164) (lf 2023635) (lf 1130525561656688652) (lf 167129056133164)) (node (lf 12752224440) (lf 3293449) (lf 1130531061630828592) (lf 12752224440))) (node (node (lf 1220629) (lf 12765696388194831515674) (lf 1490998) (lf 1220629)) (node (lf 10994520702001000833058) (lf 16712016101) (lf 9371972912422530613306) (lf 10994520702001000833058)) (node (lf 20669825044) (lf 8523800631) (lf 1130500273559961622) (lf 20669825044)) (node (lf 15369674949) (lf 3309863) (lf 1130514570432561222) (lf 15369674949))) (node (node (lf 102815008776339) (lf 17047478490) (lf 116559775957036) (lf 102815008776339)) (node (lf 97318390292645) (lf 1957999) (lf 9150639022727563657306) (lf 97318390292645)) (node (lf 11585104751532957909034) (lf 1040507) (lf 1130512368456482842) (lf 11585104751532957909034)) (node (lf 1486246156383641666) (lf 3244351) (lf 999917875672891430) (lf 1486246156383641666)))) (node (node (node (lf 1409359877) (lf 7449862223) (lf 3457387) (lf 1409359877)) (node (lf 2886000675) (lf 13134568226422340206628) (lf 8412670155297269645356) (lf 2886000675)) (node (lf 7449600047) (lf 1007667) (lf 138004279394312) (lf 7449600047)) (node (lf 12819292335) (lf 1148555360443547838) (lf 138001058709546) (lf 12819292335))) (node (node (lf 18120032302) (lf 7986733127) (lf 3375485) (lf 18120032302)) (node (lf 125355399856260) (lf 9076870068535266394310) (lf 8634103147273783115830) (lf 125355399856260)) (node (lf 1450159) (lf 1859795) (lf 738671711003901972) (lf 1450159)) (node (lf 5033730115) (lf 3244303) (lf 138003608961118) (lf 5033730115))) (node (node (lf 116558232961156) (lf 9224371956933029675210) (lf 1867876) (lf 116558232961156)) (node (lf 102816082665643) (lf 61030076604459) (lf 8634058127770183745620) (lf 102816082665643)) (node (lf 65425170161703) (lf 16712130743) (lf 1130512368188047382) (lf 65425170161703)) (node (lf 1630279) (lf 3178801) (lf 1130525565817438282) (lf 1630279))) (node (node (lf 119859250970779) (lf 2883678) (lf 116560715481146) (lf 119859250970779)) (node (lf 97318390243469) (lf 13503584176538181550126) (lf 9150639029324633423974) (lf 97318390243469)) (node (lf 9224227824150620029098) (lf 2089211) (lf 1130534358689366042) (lf 9224227824150620029098)) (node (lf 15772246211) (lf 3375445) (lf 122060287705182) (lf 15772246211))))) (node (node (node (node (lf 548883) (lf 1663117) (lf 3391835) (lf 999917877820375110)) (node (lf 172045) (lf 15772459235) (lf 126458467762266) (lf 172045)) (node (lf 846773498580074636) (lf 16040911023) (lf 137999715434504) (lf 846773498580074636)) (node (lf 12685107373) (lf 2056413) (lf 1130514568150859812) (lf 12685107373))) (node (node (lf 4630618117) (lf 14295916739) (lf 3359091) (lf 4630618117)) (node (lf 12013854883) (lf 1099005867796758692) (lf 8486484153190006341676) (lf 12013854883)) (node (lf 11745452199) (lf 2023669) (lf 1130496974353940492) (lf 11745452199)) (node (lf 140200551866551) (lf 3219847) (lf 1130525563669954602) (lf 140200551866551))) (node (node (lf 3422773267) (lf 16644776148) (lf 3506557) (lf 3422773267)) (node (lf 1324114369164197927) (lf 9076870067985174806694) (lf 8634031091878768312378) (lf 1324114369164197927)) (node (lf 12550856883) (lf 2007269) (lf 1130512368053829652) (lf 12550856883)) (node (lf 14161600707) (lf 3277079) (lf 1130525565012131902) (lf 14161600707))) (node (node (lf 100066162565266) (lf 1810651) (lf 116559775957036) (lf 100066162565266)) (node (lf 1053944579064430763) (lf 1126030764498763978) (lf 9371999948313946046548) (lf 1053944579064430763)) (node (lf 9076626847213796245654) (lf 206716307161192) (lf 1130493676758532122) (lf 9076626847213796245654)) (node (lf 4765294601) (lf 3424565) (lf 118760006991880) (lf 4765294601)))) (node (node (node (lf 1335429) (lf 1810573) (lf 3440993) (lf 1335429)) (node (lf 12819095703) (lf 15504007331) (lf 128658162139236) (lf 12819095703)) (node (lf 4228259887) (lf 1958065) (lf 16845832200) (lf 4228259887)) (node (lf 1432179320012849198) (lf 69826975096895) (lf 1130500274633703462) (lf 1432179320012849198))) (node (node (lf 11074183301) (lf 1531270608053633044) (lf 3375481) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 61029808365607) (lf 9150638997438796218412) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 2007219) (lf 1130511268005314572) (lf 16040452263)) (node (lf 12819308721) (lf 3383707) (lf 1130512369932877872) (lf 12819308721))) (node (node (lf 12013756563) (lf 12765696389844703002698) (lf 3408255) (lf 12013756563)) (node (lf 126456052433063) (lf 8121032805) (lf 8634058113476532584506) (lf 126456052433063)) (node (lf 12550824083) (lf 991351) (lf 1130488178931875862) (lf 12550824083)) (node (lf 6778691653) (lf 3162407) (lf 1130525565414785092) (lf 6778691653))) (node (node (lf 6107127827) (lf 8523604059) (lf 139653681234026) (lf 6107127827)) (node (lf 26941055131685) (lf 7315742821) (lf 9371972930014716657754) (lf 26941055131685)) (node (lf 16644513974) (lf 1121531563521933528) (lf 138001058578458) (lf 16644513974)) (node (lf 58829979639883) (lf 3391803) (lf 972862191302819852) (lf 58829979639883)))) (node (node (node (lf 1597603) (lf 7449731147) (lf 3457381) (lf 1597603)) (node (lf 1335331) (lf 59930430971941) (lf 8633895976193365557292) (lf 1335331)) (node (lf 7449468971) (lf 974947) (lf 138002265882632) (lf 7449468971)) (node (lf 12819325103) (lf 14093884496544902398014) (lf 1130525563401519142) (lf 12819325103))) (node (node (lf 11610988677) (lf 9003002017000365523092) (lf 3539321) (lf 11610988677)) (node (lf 125905692565637) (lf 131407277777095) (lf 9371900852629469298742) (lf 125905692565637)) (node (lf 167129056133164) (lf 2023603) (lf 1130531059214909452) (lf 167129056133164)) (node (lf 12752224432) (lf 3178765) (lf 1130534360165761072) (lf 12752224432))) (node (node (lf 696341) (lf 121510733373595) (lf 1523770) (lf 696341)) (node (lf 10994736874783114616866) (lf 61030211084363) (lf 9371999934020294885434) (lf 10994736874783114616866)) (node (lf 1499191) (lf 7986798647) (lf 138001058545686) (lf 1499191)) (node (lf 14295801989) (lf 3162411) (lf 1130525565549002822) (lf 14295801989))) (node (node (lf 120409073901723) (lf 14967062686) (lf 119858310889516) (lf 120409073901723)) (node (lf 97318390292621) (lf 69826438324327) (lf 9371999951612480929882) (lf 97318390292621)) (node (lf 11585104751532957909018) (lf 1007723) (lf 1130514567479771162) (lf 11585104751532957909018)) (node (lf 1486246157188972619) (lf 3277119) (lf 999917875941326890) (lf 1486246157188972619)))) (node (node (node (lf 2483101701) (lf 696403) (lf 3211631) (lf 2483101701)) (node (lf 11208532131) (lf 128108474179749) (lf 8486457131592242069548) (lf 11208532131)) (node (lf 11879702699) (lf 811091) (lf 138004682096648) (lf 11879702699)) (node (lf 12819292319) (lf 1148555359906676926) (lf 1130507971483648042) (lf 12819292319))) (node (node (lf 1433759) (lf 6375923735) (lf 3391869) (lf 1433759)) (node (lf 1026915284114751620) (lf 9076870068535266394278) (lf 9150611981338590085174) (lf 1026915284114751620)) (node (lf 1450157) (lf 1859763) (lf 1130493676355878932) (lf 1450157)) (node (lf 5033746499) (lf 3260687) (lf 138004682702958) (lf 5033746499))) (node (node (lf 14228299908) (lf 9224371956933029675162) (lf 1884262) (lf 14228299908)) (node (lf 129205167038635) (lf 109412288176133265261609034) (lf 9150566961834990714964) (lf 129205167038635)) (node (lf 105015777091751) (lf 17114783975) (lf 1130514567211335702) (lf 105015777091751)) (node (lf 1630402) (lf 3211569) (lf 1130531063375659082) (lf 1630402))) (node (node (lf 119859250946194) (lf 6913040483) (lf 119859250413626) (lf 119859250946194)) (node (lf 103915460010125) (lf 16040943847) (lf 137998104625160) (lf 103915460010125)) (node (lf 9224227824150620029082) (lf 2056427) (lf 1130496975964553252) (lf 9224227824150620029082)) (node (lf 15772377291) (lf 3391829) (lf 130856380727406) (lf 15772377291))))))
set_option maxRecDepth 524288 in
private def p12592 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe041bf85928b0f04742d5456387020dfc2c381c5047e161229dc157007e0e041c1869f01950fbe01f864687a7055c01f86488793195c04685610d5e022c2ac80010aa2197c2a98115007a0f0420684230d2200fc1c0837f07a6159416e855f0402005c1e482a901990f4e01f837d06fe0c2c15d82b90aba07a42b143c987220bf21e1c201002a01fa15cc03f06fa0dfc15c830a8003000429d43b5807e0dfc1c186590186199c2a940c7871206da000c6ab011a00fc1bf8383078604640638001081a0f5432c80c30cce169a000c3b507920002063c3c302321aac01f837d06fe0fbc21083bf07a6031c154803d06161a0610e864c87df1aac35a40398072031a1e1c6ab01160e041c1868100660ec421c83c307dd1ad61e386b387020e0c1f7c3ef00c91aae355853a8d630c3c2b2453b8cae02342b086af0116156408c803d077210e41d8867f0a76007401946af87020dfc10a82190abe07142ae46ab811600fc1c0837f0706056c3408033076210e41dc86ab0226167c356c69f01d51aae045808d0b8e0e041bf823f0b8607142e2821500791aa62d6815b0aa903d605080f48d4f02ec05e80a102051a9608f858c81ef0dfc1c180f701cd19b6336803c8d47028405c46a18b3605cc2d6452b810a03f429540f586fe0e0c07a80e88d3f004c03f4525810a1492290c0850a411a7602280648cbf0dfc1c1869a87df010c03f41c188820fba02cc1c103bd00be017805881fb03f432f469b814a049c075469986d21a5e1c28431088210fa34ac34d06d1101e2208406886710d421946938ae2195c2ac469186fe1182347c6570add0ffe22083fe8d1b050c0a9468b84021712344c1af0add0f7e06d83d908760f7c09c468782860542342c5c5042e1722341c37f070603a40738013007e191232bc0890cad19fe1c083830cfd1a061c08383003a151433fc04b00fd18fe0a2818d02ed112e226844b0c7d19f62b582dd0aed186630c85048cf7042c086858c8cf3142c2d4867783d2168a2c9c219042a164a314c2c7038a18a233ac093008119ce1c0837f0b4a07142d1466182520e0c1bf80e701da1982338c38106fe145c0e285148cdf03b432a466582220e8e01e83b907460f7409c45938b2a07142c943ed889a0fb2309c38106fe07141038530875f055c32c43ab864a0e143098426872f0ebc1cb43a7807a0eec1de83a707560fec1e880c5001207ca01cc03907a118a62ca86290cc919b61dc8439076d19a610b821b0ba9199e04b80ea8ccb027406245d387020df413d45bf87020dfc10b821b0acf16c40e285ae826f0b740df824b03f103be0e285d680570f5c01580ef026d14fe2ba81c50aed0006019800100c903be32880c1025a0e0c1c0837f06fa057c0d680cb0126022c00b8097013e0804077856d0a4f021429440ef837a16fc33280ef01e2148a0dec527010a15aa015c12d0056027c3348137871206e201cc42d077900ae0968041071204b40de8101011604dc2b38083007200ac29f413787ae04b40de85d30cce045c04981370b660874286866b803e194e019803d0ca60ec209bc3d7025a06f42e98667012603bc3348117026e0f741d183b90b7a087401e4137822e04da334c15f0195199e09680cb02be1672332c117042e0b7432ec0d707b20e9c1dd803c8ba7003c1c4812d037a040401c45bf822e16c42c385dd01de087432a41bd87060dfc0de43d787120e0c1bf85bf07ae198c096865d020206f605280ea8053026c10682070ba6178401481bd0015198e331865d0b6d198e1eb85990b7e03b41c4813302021984094864d0082024c2f24661821a19521ebc6610b7e03b407d80fd0b5616dc08583d701261794326865487af19842df80fd07120e0c1be83d7025a06b40af81b887af19842df80fd0b6e147c07d85ab0b32027432d857d021603b409a83dd0746083410383a107ae174c2f080d5004206f4036800a8cc316fc32e865187120e0c1bf8103020e04a405080ea8b7f16fc32881af0b6d194606085ab0ca203bc078858b0a72197e01680388cbb06bc2df465187020df423d84770ca2024c13985e4875b0f5401e83ad0781195e1c183810cad03061c1837f0252039a05dc0bb001e030232dc383070201f232cc09d0185195e02680808cab04d401e83dd0ca710e41dc465187060e042a6807d0af9153604180850a9a14e4327c02b007119361c0837f04320854325c5db038a1782324c58b0c8f027c06543af88960ebc21ec43d070919161c18381010102a6182839a814f029c05483428c7f0d3431f464388620f9622083e48c830d541cb463f86ea0e5a30fc15307cf0e1430f83e68c7b099c1c6442b88560c92200c435080118ee1be8359073518e6205841107e50ff61fe8405889a101231bc38302fe06040a680e48c6b10d41f34633827a0102318c0ad02560392207c12701c909f613e8433086a103a317c347054108ae10f822a8c5b04a4072462b833605fa0e2c1c5040118a609b8627879e10e41ee41838706061c0c146258706060a311c37d0c4306241c64415870a105430fc435088518761bf82008c370d6413a46198a2e092c28d46178382078230ac385080a184e226843c8c2304ac07340e3814a038a209c369053a10c422084128c1f10bc306c44d08950146028807a8453089c11480188c170de41368223049d) (ReplayFast.packedGroup 6 0x176c10985e08217171c048855880c7042c09980f100060ae401f837d06fe0c2c15d81390bb2018c29b8213040e177a09cc1eb03d2172c10685308267000c01f837d06fe0c2c15d82b90265042e001803f06fa0dfc18582bb0272197c1c484530206081c08585a70b461694049821302e21952085c0030712197c2298103040e04e408582190126031a10cc003007e0df41bf830b0576175c2ee82130ca904e60018001007e0df41bf8139043a085410c80c50c9a0c2c15d82b78baa06fe04286128273000c32f813900560e8c0b8c657021e167a09cc003057200fc1be837f06160aec01080030267197c33c40638cbe16a4010c10b0745000e09980210006165c2c9803d077210e41ee80630272163a031c30f00c5000e01f837f00c604cc1c18003061e16cc1f08097013a03ac2d340c587020dfc10a82190a7d000e010803f06fa0dfc031830b05520e0419c8331070605c416482c303ba07140628097000602740758673042a194a062c3ad018a08541e78439061e0f7409c85b082e30084031830f037e0e8c0b841bf807e0df41bf830b0706085410c81bf07c2025c04e80eb0ce506fe2da82b70b5d05c6031830f061a16d20aec1c50b85008601f83b5011e00840ae8119021a044c349859f05ae16b20aec03f076a023c00085690b220454087858d037e163a031c3b5011e018c077c0ef023604742c840ef8b3204642e44063876a023c099803f06fe0e0c07785990b921794326803d077210e41d8815d0b5603ac05080630b150576000857d0c9a00f41dd843b07b205cc04e80d501da1532077c3b5011e04cc000838106fe05742cb85c70af205c42d3817305b6085c10d80ef0bb90b6e0b885a7013a0e041bf803d077610ec1ec80db05ba17740f0c1c50402175c0e181e70b9d05c601f838106fe0e0c0758017012e08042ee8217075a0aa415a81e10bad05761da808f071206dc10e800107020dfc0ae86910ad205c433e81c5040215d416cc1c30477079c2b94171800200fc1bf838301d6005c04b83ad05520ad40f0857482bb087401e815d077210e41d8817104750b5e07b80850a5908ee19c83310476168c11ec1e306220afa11dc03f01ee03d404280630a4506fe07b852482e3087401e815d05b20eec21d83fb076a023c1c0833906620dcc1be838303ba0b1c16d85910b2a0e4412581bf03f21344279828305ae05c411e823b07550b6e10e803d077a10b41e8803f06fe0e0c15a82db01d6025c06242db87020df42cf85a50722092c27942d9807e0e041bf838303da080400b81c301d616840f3867282bb087401e83bf08420fdc1dd843b07f60ed4047838106fe05740e282010386081c16c80850a610b660f38249810a14ba0aec21d02ba171412581f785ba07da0aec38106e60df41bf8383072205cc268819309ae092c12482db05b216540ae815907550ed60998021007e0dfc1c185510ac20f5435783b50aa603ac00b83db0aca046c1d682a9056a07942ae43db804204cc2b0837f007e154435783d506fa0c2c15483ad021a0f6a1dac02102661584357855107aa00fc1be837f02260ed42b2830b05520eb61d680c487b70c3c2aa43b58042154408981330ac21abc000854f076a157c12582dd007a0eec21d83fb03ed0ed61c0837f038a08042ae81c303ce156a099c021012215441ea80010a9e024c2ac8119007e0e041be837f076a03141548133061615542b282b50aba07142af8217007a0eec21d83d90852154c0b982dd01b504ce1c48133036d0f5601f837f0706025c04e80eb0aa50ed6010809101261564000854f0aa20ed408c83cf08720f741ea81390d510f5604880210002153c2a880930ab204641ea840d078200f41e8842d07ea0f6c2148553013a05cc0c880db05f21ac2214c0010122153c01f80f70a410ed608c803f07020dfc1c183b507aa0f3c1e8840d087210b41e083dd07ea00f40c781730aa603ac073801701da080409a855f0aaa085c35843e1821a00fc1be837f06160aa406283b38c4e04e21d0c44108520c92019c0ed01a900861e18093004214ac2cb40218742024c0008581010a14ec1f0852b085a14d41d98033004208342e745818a5615e229dc0930106021429585b30a6a152c086813501da193a295c38106fa09b4138848a8743024c00081af0ade16f4022852b0b02007c04c8063076210e41d0800b037608fc0ef85b88a570004295856e87931a242b643c7827e06da1e1c0610002025403fc38106fa09d2031c01f006500762d580f50b15000601f838106fe0e0c046800100c600742cb406381160e241e18063043a193418781b680c7197c045807f0b3e0f1c031803c878f197c08e810f0b560c3c2cd40638792018c29d407f8786018c1e4808b007e0e041c1807f0026010c03283c708420efc01e8115022e03342e482bb047e170a32bc115021616b21e1c65f00c60f24046808b0b8e169c08a83c3007a14ee1de842d078a1aca1e1c08d07020dfc1c1864907861772031c3c900020234045838106fe055c29d85970b8e197c2d3811507de162400f809b0cd600cc1d88439074219242ee82010376018c0054649807e0df41bf8213042e175c2f2864785760c2a2a0c2dd0bb914ee000803f07020dfc1c1853b003b0074356858c803b000400e85930116164408a8652803b007433f85408b27)) (q (ReplayFast.packedGroup 6 0x3cc2d3401d877610ec1ec83cb00160e041b9837d06fe0e0c2f2801d02e6027426784d100e60354266838f0092011c17882b10755001e00381f281ef0e041be83830bae176c1c884d102e6168c079c11f0081039e0fb859e81b70e0430e40d98222046c2c7409982b60b74258409587960f641fd809480cf04bc004400b80ca002a00ec3bd085a0f442d5865f0b32062c077800106fe0e0c00e811f013203ac061801302ae056c033856481af043c08c858e819704ac020406587020df4000827a801709b4005837f0702078200dc11f01ed002e005826d0bca177410b801b0b8e002c13685e500ca19942d9401b801609b42f28217023a00f41dd843b07960f641fd801b0cbe02542d3401b801609b42f28217023a00f41dd843b07b2165c00d85a705ba05cc04e80da803709b42cb800b0bca085c08e803d049a006c2d9811d007a0ef421683d106e60dfc1c1865501da03a404b80a1075a030c2c482b3055e056407983aa80370ee421c83b704da0dfc1c1811f01ee039c29a80ed003501be0008121008101b61eb85c880c703ac030c0170401006e00d803480670ebc0d6400b87020dfc00581e1001601c42ee800502120494097812b0b66165c2d3809d0066175c03081ef07bd01861d682a90c2e0c342e781eb0bc500ce10983ad055a0c342f1402987661962005c00504960e041bf800b038a080c18680290b9607ac2ec402983d2079c2e8400b860e0c342ef81e90baa185c0f585cc800b0004020400386720cc41be837f0cbe04ac185830d058500060018001007e0e041bf800b000a15d40e280090431001606b806f0122024c030800b00060e041be837f070601b40028033038a042c342804502e61344267807305f20f34216808507520f1429c869d00520f4a019c1bf0265001603680d7007e000c005806f01260364048806100c60e041bf803d077610ec1e583d907f6001401981c5078615642af800703e900ce2e18173006501b606b803f0006002c037809301b2197c04d806c80df000c32f806f01ae00fc00580d907ae045c03181af0b3901be06b800300c6002c03780610cbe00f408a81af07ae04e409b837f0702071401e83bb08760fec03080cb03ea16ea09cc00b0b7104de001865f0b3904561dd843b07f60f641e5838106fe045400281370b8607140fb85c4826f0e041be837f070605cc01984d1099e07141c88540800b17242a6817301da01cc00280d4822b0e041be859f0b4e16ac1c8846c8217159410b855e81b3036408a81170b8600242e440d98cbe167c2d1800903e1032e0dd81de813719cc10b85aa80ff07c4085406180fe018204ac007019500ce04180850a8e14c407e864f00661612036c0030cbe018c0de80fd0cd615fa030c0010006197c031800b00de01840368095026e0f5c08b803d077610ec1ec838106fe01c404d80d90bad026e03880010006197c031800b00de01840368095026e0f5c08b803d077610ec1ec838106fe092c09c81c50abe020c04285490a6603f432780ed013504e612582b6826f018c0018001012a06bc005803f001216e2036c00300c6002c036806f87020dfc18786810bae192400f406d8006197c0058061011e01b408a817307020dfc01e83bb077e10ec21083d907ee035c03785d70bca03660e28083010a17742a5853505ba193c07680d880df01b408a8173049601bc1c8819080df0e041bf864a80db0e041bf85c30b8e071412585c480c319cc12585a68017063c0b880d70006197c1c0837f070601b400584cf00c2024c2cf85c903260b742e24061870201b41bf83830016133c1be84d100c2035c0ee806300020ce4198809507ae0bdc10e84cc801701bc005410b8b3e045c2e4406182e204e406b80030cbe0184047810b0b3e172408b803d077610ec1fd8193026e17120c9c17107020dfc10081e703861702036c06d0017002c049800b011e018c0d78557047e16f2005c1710272035c03180030cbe167c2e481170106021401e85450a5a0eec07e864f0876160c07683a507b2002a04dc0d501b2026c2c5858905ba158a0c7c0d700020e041bf821905b20802019c09b006505c60b881bd0006197c106819282e3035c0b8821902e6000c32f813903e200f41df842107ee0774031803f06720cc40c7821d86220af20c7c0cf02ae063a10cc0030cbe00040fcc6910cfa15f20fac2dd03f106f6001865f000206f20f8c1150b0d05c6101820702e1064e0f385a082e300040f382490ae504e606b81dd0002086c099857d040e021429c40d7861e018a032c1af0b79018e001803f00c601942d6802b057200242da81e90b5d01960018063000215b401f80650b7e16dc00485af042616c4103852680cb000c32f80630b360454000856d007e0e041bf803d077610ec1e583d907f601942d781c50b62001c00485b701970b740fa400986fa0dfc3234007822a05cc003800900e607c406d40658006197c031859b022a00f403281e90b6901961df842107ee0ef421683c50002018c2b680030cbe00fc1c482b90b6e032c2d980910aaa01140328157010602142a1852907de040432740cb8cbe166c08a817307020df41bf8383072213440c9824b02ae16c410080170195007e0e285dc8017000c32f859f07020dfc00f809b0016035c0dd82dd0d15018e001838900c600ac0db41338cd2) (q (ReplayFast.packedGroup 6 0x8b20f7c34d06d504ee09d804083cf061c1c641e381be011a0f0c30101b504e60a1813883bb1a5c1b541c98442056a0e3c00d017106fe133809a837b0a34036405184b201420ddc1c9038e0d0a0d7c1b1071906b6143862e832706640204123824619d2003c093000d023e04780068323050c0ae40ff81fe0e320c7c345071905a6134838c82c7058c19b8168821b0dd41cb4029821a00a20c0c37b0c7d05fe1ba864082fb0e0c315417986ee0b8a0bbc37705c105d61bb82de82e70de4129417186f2093a0afc375072505761bd817482b70de412a415986f2094209cc37b02f104de1bd8176826b0dd41ca401b86fa006a099c4350855043e220810e824b0fe41f5411d8822102a08dc42508390466212841681eb113407a4117889a106208ac449070904462238384821f10fc1c2410b888a0e1207bc443070903d6213832481530df405440f3868e0a8a074c37f05d1039e1be839e81b70df41cd40d9870605fa06bc37d073103561be839c81a70d141b740cb869208d2063c38104bd03161bf82ec81870e04130409b8702098a04cc38104b9025e1a382a6812b0d1c1524091869208e2040c349046501fe1a4823680e70dfc175406d86fe0b9a033c34506e101961c18180808f0e0c0be4001800219c2022c0010a3d010e000851a807b000428c403b8002144a01cc0010a1100d600085008067000427f40258312040200dc301073d002e01281af000b0e240db800b0036048432f80050002145c285830f0a3e00cc28d839105ba0df41bf846e8067023402040258002143a00dc00b000a1a4400085090a2e0464187851f042e0b74285868301ea006c076850709fe009400f4005818e00cc002865f061e07e2019c389036e000428880010a2e0014187865f00fe0484000832906720dfc1c1851f0a16085c16e8173012a10ec20f80330a2a0c4417d851d0552033430b809f0a260a84283829909a500ce10b800106220bec155851c803b00042864005871206dc00085050002144400280098002145a002c005003600d2002c33b066200140b5830f0011001618780050122000428f86190a360074285801b006500d60008033810a13fa004c0010a1605cc004400581e6001200fc66d0069002e0008510801300041bf83830a12140c04c851e800b000c18781f900020e041bf83830a22145c28f817305ba133c2e986188007142c000c00b0002196c002800900020df41c1812d035a057c001856e80130004004865b000a000c2b4810d0791002600f8039000615b42bb85690012085403285788013000c002800106fa0e0c01e8661077a00242b5842d02620f440194039800a000c000833b06620df41c18123035a06bc3478166800b000c002801f0ae10016005800480430054100400b86fe0e040e280030002036c00a81c30c8a15cc0f38574800b0014010800501de002c00f80030afa00242b685770ad2085c001837f070600f41dc83bd087210b41ee83d10072153c0ad8043018500e61bf83830072004c0224039800201a2010c65f003e0022002c00300020084002800b003e035c000838106fa09ec001856d0af203141d140218002196c00181e9061a15ea005c00300020e041bf83830042002c0e282010aea00540404021800600041c0837f0016080400a81c30c8a08ea005c30f0002196c005401f8002196a005c00101e6002600181f8800b019c32d85748007002c0008005000600ec036801f07ae00ac004821b00de008404d401f807201b2004c5bf0b6d000e002800b000601b400483d70056011c00f802187020ce4198837d06fe0e0c23f848b09120bdc06982dd0c52121a00fc00500da0024015804707ae002c000838106720cc41be837f00de1634245848905ee121c16381dd074e19ca004c003004200040368131061a01bc2d4801f001219da00fc003000201b4098806f06fa0dfc18582a9070606b40ab858d0cf6007a036c005018d011607480ed0269010e04b866f01d1000e002800b00020e041bf8003008616dc036804500de166c16e848880df04a4020406d8056163c2db838106720cc40ee82b5058e121a024c2070205010e00180398002001e0988040800700142d680030b6e047401e83c1081a108c00385af0b5a16dc08e80650b660e4417e82a903c5001e00280030016001c03280428007001400180078cbe00e2001c0050b5a002c00080d7007a0eec21d83cb07b20fec00180450196001c2cd4003800a077400180398072166a022c38106fe159a021c1dd06620ce4163838106fa16b42c785b70b660e4415a84f28073001432b803d077610ec1e580d10016000435080730086011401c404781de0364331403980d2155200ec38106fa0e0c0b9839109a10016037801d0246001200fc03900790076005800107020dfc00e8047061e1a1400f815c808f0074005800107020dfc18780ef00da00f41dd843b07f6007c2e181c50b8a010408f80e6803f01b42c8838106720cc41bf838303ba0ad416384f1099a010408f859f0276034c253401d801600041c0837d003a09ec1c0837f061e1a042f2821b042e007c07b401d80ca002c000838106fa0e0c187801d0b2e16641c884d1008205cc352401d861e03bc01e801d061e0ce4198823c803b03bc005800107020ce4198837d07060b1c07b801d056a133427981730722) (ReplayFast.packedGroup 6 0x21c178803481cb061402080e50332011a063c2b901fd02fe24e84a3017e127a043c4d909c202fc26d4061868e08141008061010d02fe1a682ef059609840bc401182220474305400f8272031c00881dd0272004411f811f017e003c073815309fa130427a84af04fe0d5c1bc822105e60a82073c15309f5017609c800f00b902fe09c80bf018f003c0be40bf8022047c11f81ed001e02fc1ac80d705ea03e41bb8057018e0bc421e8115022e04940ba823d050612ea063c057043e03d205fc011001e047c11f81ed017e0bd407c805702a6069c17884ac817f06ac073405d830a066c073804906120174100405f85ee0d4c0af40118272003c0be801080bb005c0724011818e07b409c800f00ae080400b80150022070c05f805d091e017c05981cf0be5017e02b805f0951031e007813902fa054c0078139018e015c1bb810b05de03dc20081e682170ddc0e281ed032208040e581f305e203dc21e8635022e05e408582f5056605d2085c10b02e213a20f9c05f094906461bb84ad09da0bc416b40c780ae04e40c88377018d04260598108832307b402f84ee82fb021c1004139827205f207ac377032212ac24a83e3050605041ab80f4834f13e425f8283034e08f20eec2b5035706a40d5804082fb099c104817c8393025c07981d903e505f613381c9001e05f424284750906099c0f681dd09c602cc15780f9030a042406882f503ee0aaa0eec37503b905f6133817d04130d1c12441f7859201dc319831283bb0d340ee417d801e05f402b848f08f202cc17980bb02aa049408a805b0a7905f61bb800f02a605f4063c2ef01ee1004063417d86ee015c133817d05e203dc31a84010459079e0e7823083930d1412441b386b2035a0d3c24d07d1064611e84948273061409c4183816605460a0815082fb0e0c2568185031d021e00b8011010d05e614182f702e905ce196838c82b706140a3819501b1021e0e581c3010d054e02b823705b104ee14282d101e504e61c1819b0576035412b833702f9047e0d3836101a9046e158822e82170b4c162400f840a003a024c2a901a90086177810e801f00840c3800f0092022c0854049830e01240234021830e003c010810b8c4a0126197806080430124010807a81ff061c1c1813f0202040c10480ff04020cbc00a8183008e022c03d410986ee0a04177841505390126007818704ce0aac03b813b009103e61bb828105de042a050c2690406020411382250401018e166848c80c30e0c0f340438312063a011c0710271003e00782b901a207b4011806101420abc0218063098a054c27240638046018405081ed01a20abc02181ed01a20abc02b810900c207b40b884d48087010c34d81c501a207b426c84cb09de015c03184ed0d1a03e41f482c90236097c0bc84e880c7132c06881ed00c60b4c274817903ee106a050c061004603440f680a1023e131c273815380e204e41f9811d02e5047e0118061014203440f68481021301c40e486390271018e0218313023e018a050c0430d36071406884cf09ba13ac27b8057014213d407c82c90596097c27840f98d1a190c34a40a18286054c1f183ed0322062c0c684b9031204fc0b681b2808704ac0314035887a0284202815a80470d1c0768063021204ac10080150022072c0e1805d012a03ec07c8205071a00d402180330d02008c00f406180c203ac094812b01cd022615b8450809b0224026807a85b30dac153c43107ca0ffc116405f8c160ff402f417786ea05da130c2a7083507c608780f7086218d4130836882e307c40b842d78c2a05c2162c35b057905c61108170858308140c742bb81aa0c9c1c642b9830e037409f82b9040a0e0c020862103320cbc12842b982f606da0bcc28305ee05e2063c1cf0455003e0078267018e0cb413383810c410ade219869485670c840a94177821e10c434a40a186ee05da007c2b3040e099c1c0800f068e1882007c00f027e0624050400f801e0034075803f00f10ad61ac80d48143041c05080bc8567037403b8040855f0ddc17782ae845b08b4158c32302a50abe1408176855b1a5c1b64287811a0a1a034c04d00d105f60c2817c80a30234028412785ca18c2071c12701c5056e18f815a8557031c1a0862485530cdc02342a788660da2127c1a1049d0a9611280c68097023402540a5814a103a151c0df02010a860a083aa8533057c307836a850f096c03d408781720252041c087010617ba03fc62f067a01fa0eec2f103b909ee1a7836a84db0da43218152846b08d434a426386b2034a130c31b02a5097e1628333058109761a6815e84b307fc036425587ca05420dcc189027e06e2033c35d02da019a08cc11902a1094e1c0863c84a3061c06c4069811201a2127c36101b5042e085824d823605d2119c1850465092e02b846a84930e0c0c2838c847f0c141af80d6846f0c6418d823682e309bc0b840a986be02a208cc11907d108f60a0815284770f9c3434239868e0e3211bc22d02a604942014121824a10dc1b440ad824208da055c0ab015a0d0a11bc09f019908d6225842e846706540a3804680bf087c116404b809601e202dc05f001a016a10ec33d0c5d086616a80d2842b0dfc1c641778216046c0bb421383aa02520fcc3f103ef18d434641f584ce07fc04c41f3851600620b9c26f02e507c611084090802)))) (q (q (ReplayFast.packedGroup 6 0x53a01ec141010900a604680508023004402580a9005100c60ea8096805b074c3174029859a117a008c2c90096072c009801100d2028402d8029041a020a014c013012e18bc145802903ba02e2014c05b00d200b4041401383aa08740404011802203c40e5804b068e055c1648031014201640e981d9029200f4009809f02d60cd402681970d4608cc01e8203041601e40d7827504e200a204fc09f025e071405c4013868e0b240798013067a0ccc0b580a7025e04f41894059812e18bc19f8333051601640b5403183720b2405181d303b20524018833301e602e404f80a102c5028e04b862f01460ccc01840a1833a05ea031c09703a60722018c1670062059202cc12f015a0c4a018c09f025900461b2804b002204ec018828506c60b240ea81d30482039c064803d017201360c4820b0471012e031804d00b60174026805b06c6032c0cf804d0326073c16480af06ca0914050804b04ea0162025c22504ca012a026c19306ca02940e782470176032c0cf80e3028e056c0c28077033206dc026830f019e080c08f40e3817602940c981cf03de10c41f2817f0d1a1a1c12580b3034d016602c82f50202064202cc03d0592052c189811f0362016410582bd06560e32065c2c90c6606f402040bb8326073c16481c505ea04740c581dc815f058417f8151038a038a052c365014a02461228090814b0d94164805d04d2075c0e88203041a052406780a5017602bc11480ca815f0a3c05740a583120562026c147032a056c119804d014902be06481750c2202ba00ec00b0039040613881ce817b040405e8102839f0b3c248411f823e07ac0f341c3869a09bc08b417f859e11a20bdc19f0081053e0bc810a802f06340e1826f00e2005a074c26f02820d440e180e9046a113c14b8254821b09a40c4821481f3034401240d9831a18341f6817f04d603640f140e984de043206cc06b039d035e038843d07da060205fc1a303c1024e18081e100360cdc19981e901b101ee0c4816880a3014403d814f01f101b618080930c4608140d180bf00d9024e18083270656078406b80e9012601ba05fc33303c1001e05f81f503fe05ec0038072806b037c01a81de83d307a40364175819205d203fc1d504d201fa04fc28b013e03ca023c187008d02f601680bc83f3061c06f810282d30d240b441f781020cf4109407d811a01f209cc07102721a32027c187009d04ce1ba8132824f0cac093401d8ca20072012c13f0049018e167806283d3096c0f441db84b60802093c333067e0ce4093406785aa019a0c9c305049d056609f86a7032504660388118828b0d4434c413786f605141d040eb81d60cf405f4017889e07042038159026d004e00980170392076a0f9c301049d05760c4815c83670c0c02040a5814a06ca0f4c08d04ed079e2f485eb0722179a0f2c35d00d205920efc0df018903ae0ff80c4815702ac075414383f2050a0d3c05708cd022e02b845880a7022c029415185fe077a091c15101a6090c091827904ea02340d3415182460cd430d8279011a02fa042c0570c3d020e041808480f306fc03c809882430d440908150810f0bcc04341bd860e0c4a0d9c36302d5063e134818e82470c040918312809706fc0258098810f02cc043408184d207540404199811a0662063c34d05e6031a0d3c225017d05761a4838104ca0e32091c1b3024618ea032c18d028a0572027c0df00ca011c19f804f050e03120b0c28d034d033e17f81bc819b04ac075409184d20242042c5ed010a17c2053c0cf019a058405341e3828a04da03cc08d00f102fe0ff81be810f02fc18b8086817f02fc1b4418f86fe063a0efc28d057d07760c483c681d30c0407441cf84ca0a9206ac18b01a9072e1b282448197091406541c780ae08f20a1c143026d071609f83128353061c0f141a5830e0a8a0b8c375035102a611f830501520b440b841a3834a068c02041c384de05fa0ddc6090c0e07a42f440c1851602d4079401d803a030401941a986f60ddc26b41a785fe03a208fc11f0c01066604980d8823f180c1c8860481e30b3424940c18182114c078800281470cfc051811e832f004c0e34193827e041a094c12901d504b609680cc805317dc2fc80290be9052e2fd85fd072217fa0a4c14902960062097c12f019904761a6811c83230d3414c408984d602220bec68709910226044825c82f3065c0c940c78166031a0bac363057d046608c843c81b706a418480da81ff06a407f8046810f021c14e415986460562099c14106aa04ca0b8c1230625057e17982ef094104e608c83e2826b02cc23d41278376079208fc62f006202e207cc38301f104761b5860f02690466202815881ab09ac06a411784fa0daa085c10b008d044606c810b829a053c00c40ff8256036a07cc047024e0d0a07ac19b01a9039e0ef82c281cb0d341a884c2818f1a5405fc41308620c8412a408786360462030c6250c5a0362007c00f00bb0d241348248807f02cc23b4035867e011a008c28505a218ba007c00f090600441c181850581004609c806106ee003c09c81ed006a137c27182ef002100d609c80c7006a080400b8015007e0814072832f049100fe0c2803f032e04ac03d8064806b04e4063805d030a0ddc00781c503da08141008249002e072c197832701ca065c02380d901a2029403582c7017e) (ReplayFast.packedGroup 5 0x96c007400984ce0924196826701320054193832f0716010407f8278800f0024133818707020e3402c800700160374020400b865e011c0d582788013001c0c382670702096c1c68187065e0664128806f0c49001e003800f04ce0e040c381730131001616a826280070134000c339000218bc1068203003a0012000c38706fe0e0c07680030d36002405a829f01f604a4066821101de07b4000803b0066011410d8027003d00261c48339012a083408382030015000e19c83890006020c08240038712017407680fd040e00140018009061a011401582dd042e012401c405d8622040a028c3ff07ca028c087404b830a037c09f80bd029a01aa024c09d0226197200cc0c1003202dc031403f8702099c0214035824e185c31740258312027a011c0b308a500860a3819500f2056a00dc2cf00360bbc1bb82ac8037008400d802304d2009402e83490c46130c07284d702e20da40908431028a0a5409b815d044613da012c0230692043400d402386da10c400d802307ca021401a402380da04fc0128189007e008402483510045012604d84b6804700841b48431013607041f2817d004602c407c403f84ce07fc129832d065602640df8259011a06ca01bc19b0091009606f81f9011e00dc025401b8036021c23c401b804a02fc1a581a3003609ac08b40258042009409a8120804b021c24c402180420bbc0bb4021807e008434a843103820f9401a81c7024202c401280d100ca120c02e8480806b06240a984b50d2205a2010c03f0d2a10c41f2803501120a4c01080c702ee0bbc02884a9031a03a201ac03f0d2a10c41f28035011301740bb829300a2071c0af40358d2a10c41f2842f06ea0084087829300a2071c06c815e80431a542188375018e008424d400783fe077c01a833d000d01ae0bc81a8807f00fc0c4806b06fe05a409f8695086207041f28089024202c401281a501a201940e3847c8113070c0a984b280d7094c196832b00d500fe34a843106ea043c34a843103820f941798471024208f401f805700ba11d2035c25903ea0bd4044403f88e601940c080d100d601c4075803e8147015c0aa829b023502860f88315063a09b204bc349012d023e148808e809f0dec06b404981be013c02440238992008c270409f834206d204dc057046e0a9c1b3409784d20852047c1fd0189014e1898131011e014c0204085838e120a041c20d0129020612281f6806b061c01a402d851200b203cc16d03c901d61bd823a80d3088c139811880b301dc00a80c30682066200ac077013500360c38015001a042c08880dd00ea0102028c051092a0bbc24b405185e20bcc25e404b830a)) (q (ReplayFast.packedGroup 4 0x3c31b400d8002117405982f300e9000e1ba800508c6000422e800d08a600741798115024a000c0c1845480070084001400d86ea0014231800108ba062401f845b00221184177828101ee004c22a8021001a115a009c04f0266115c110838302d21162008c00508c600fc22d81890002063c22c808b044209bc0088455002e012c22b4011804204e422b40058002117400d8011000a11941ba869502ee031c21882ef08a601442308189012e1162002c00108ba006c0f9846105de0df400881090142114c03d808a800701d422b4001800a119400a827100320d6c22f800100260b5423080350005006600a80010431001600a80010009005600a80810162118c00a827b08620f940aa805503aa024200ac46302a61162009c2d50002098c06984650666017c317844f039a0ffc009822b08b1000616a8067048600c403f8001032e00ba007c02900f900361bc80688017015c1108071027203540a14003824606ea000c1c5037204fc0c48347000200b40b48019000605bc02d8043035a18bc107833d067e0ccc081805302560034055400982da0092003c267000e005400481fb001e076c0058248803b008c22e401583fe03ac03980770365002e1c5832f0c49001e0c2838104ce00240ff800700160e34197806101c2003c0cc80408017) (q (ReplayFast.packedGroup 1 0x2401f816908aa116c22c800d00160bbc22b803708c100361bc803c800f0014231800308ca0d640068457068a03b40cd863b030a03d406d80070126) (ReplayFast.packedGroup 0 0x845d000a118c001846506fa0d6400384530312)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12592 : (runProg 5 (evenMask 217) (s12592,get4 s12592 0) p12592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u14 Z762 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z771 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z773 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z774 14) 16) 48)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u26 := (R (R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84) u90 90)
  have u96 := (R (R (R (R (R Z4755 u12 12) u20 20) u32 32) u76 76) u84 84)
  have u36 := (R (R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84) u100 100)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have u44 := (R u48 (R u43 (R u36 Z2247 36) 43) 48)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s12592 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1923 u69 69) u103 103),Z3710,(R Z7772 u44 44)⟩,⟨(R Z651 u69 69),(R u57 Z2512 57),(R (R Z5111 u20 20) u84 84),(R Z651 u69 69)⟩,⟨(R Z1124 u118 118),(R u120 Z2853 120),(R Z5960 u68 68),(R Z1124 u118 118)⟩,⟨Z1497,(R u126 (R u121 Z3156 121) 126),(R Z6364 u28 28),Z1497⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z2089 57),Z3823,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z2607 u118 118),Z5273,(R u65 Z843 65)⟩,⟨(R u71 Z1161 71),(R u57 Z2946 57),Z6036,(R u71 Z1161 71)⟩,⟨(R u96 Z1586 96),Z3317,Z6464,(R u96 Z1586 96)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R Z2289 u100 100) u107 107) u112 112),Z3875,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,⟨(R (R Z916 u84 84) u90 90),Z2662,Z5504,(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z2963 121),Z6120,(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u65 Z1689 65),Z3388,Z6572,(R u65 Z1689 65)⟩⟩,⟨⟨Z493,Z2345,(R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84),Z493⟩,⟨Z1060,Z2744,Z5767,Z1060⟩,⟨Z1376,(R u121 Z3057 121),Z6224,Z1376⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z3547,Z6672,(R (R (R Z1814 u67 67) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u102 Z1959 102),Z3737,(R Z7849 u44 44)⟩,⟨(R u71 Z742 71),(R u121 Z2541 121),(R (R Z5168 u20 20) u84 84),(R u71 Z742 71)⟩,⟨Z1129,(R u120 Z2860 120),(R Z5980 u68 68),Z1129⟩,⟨(R u126 (R u96 Z1541 96) 126),(R u126 Z3199 126),Z6392,(R u126 (R u96 Z1541 96) 126)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z2119 121),Z3835,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z2613,Z5288,(R u65 Z853 65)⟩,⟨(R u71 Z1169 71),(R u121 Z2950 121),Z6060,(R u71 Z1169 71)⟩,⟨Z1594,Z3321,Z6488,Z1594⟩⟩,⟨⟨(R u1 Z405 1),Z2308,Z3879,(R u1 Z405 1)⟩,⟨Z958,Z2666,Z5550,Z958⟩,⟨(R u121 Z1276 121),(R u126 (R u121 Z2997 121) 126),Z6148,(R u121 Z1276 121)⟩,⟨(R u65 Z1701 65),Z3428,Z6600,(R u65 Z1701 65)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R u126 (R u102 Z2391 102) 126),(R (R Z4820 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1074 u69 69),(R Z2767 u118 118),Z5823,(R Z1074 u69 69)⟩,⟨Z1392,(R (R (R Z3093 u28 28) u58 58) u64 64),Z6244,Z1392⟩,⟨(R u36 Z1828 36),Z3568,(R (R Z6878 u44 44) u68 68),(R u36 Z1828 36)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u102 Z1975 102) u118 118),Z3763,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R u121 Z2550 121),(R (R Z5182 u20 20) u84 84),(R u71 Z749 71)⟩,⟨(R u7 Z1139 7),(R u120 (R u104 Z2923 104) 120),(R Z5996 u68 68),(R u7 Z1139 7)⟩,⟨(R (R Z1577 u15 15) u32 32),Z3231,Z6416,(R (R Z1577 u15 15) u32 32)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z2162 u44 44) u46 46) u58 58),Z3859,(R u65 Z71 65)⟩,⟨Z864,Z2629,Z5427,Z864⟩,⟨(R u71 Z1175 71),(R u121 Z2954 121),Z6076,(R u71 Z1175 71)⟩,⟨(R u96 Z1643 96),Z3351,Z6512,(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z431 65),(R Z2318 u46 46),Z3883,(R u65 Z431 65)⟩,⟨Z1023,(R u120 Z2693 120),Z5565,Z1023⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u57 Z3022 57),Z6184,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1743 102),Z3501,Z6624,(R u102 Z1743 102)⟩⟩,⟨⟨(R u14 Z609 14),(R u48 (R u43 Z2407 43) 48),(R (R Z5058 u20 20) u84 84),(R u14 Z609 14)⟩,⟨Z1079,(R u62 Z2781 62),Z5828,Z1079⟩,⟨Z1459,(R Z3119 u128 128),Z6260,Z1459⟩,⟨Z1888,Z3593,(R Z7064 u44 44),Z1888⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u7 Z1995 7),Z3801,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z814 1),Z2576,Z5221,(R u1 Z814 1)⟩,⟨(R u7 Z1146 7),(R u57 Z2940 57),(R (R Z6016 u44 44) u68 68),(R u7 Z1146 7)⟩,⟨(R u96 Z1582 96),(R Z3258 u128 128),Z6448,(R u96 Z1582 96)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z2188,Z3866,(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R (R Z911 u84 84) u90 90),Z2646,Z5484,(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),(R u121 Z2958 121),Z6100,(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3382,(R Z6544 u28 28),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z2334,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1047 u5 5),Z2723,Z5762,(R Z1047 u5 5)⟩,⟨Z1352,(R u121 Z3045 121),Z6200,Z1352⟩,⟨(R u102 Z1757 102),Z3519,Z6648,(R u102 Z1757 102)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R Z5069 u20 20) u84 84),(R (R Z646 u69 69) u78 78)⟩,⟨Z1107,Z2839,Z5855,Z1107⟩,⟨(R Z1472 u30 30),(R u62 (R u57 Z3130 57) 62),Z6284,(R Z1472 u30 30)⟩,⟨(R Z1897 u5 5),Z3620,(R Z7727 u44 44),(R Z1897 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u104 (R u102 Z1951 102) 104),Z3715,(R Z7812 u44 44)⟩,⟨(R u16 (R u14 Z653 14) 16),(R u57 Z2518 57),(R (R Z5153 u20 20) u84 84),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1126 u118 118),(R u120 Z2855 120),(R Z5964 u68 68),(R Z1126 u118 118)⟩,⟨Z1498,(R u126 (R u121 Z3157 121) 126),Z6368,Z1498⟩⟩,⟨⟨(R u1 Z40 1),(R u57 (R u43 Z2095 43) 57),Z3824,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z2608 u118 118),Z5276,(R u65 Z845 65)⟩,⟨(R u71 Z1163 71),(R u57 Z2947 57),Z6048,(R u71 Z1163 71)⟩,⟨(R u96 Z1588 96),Z3318,Z6468,(R u96 Z1588 96)⟩⟩,⟨⟨Z387,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z3876,Z387⟩,⟨(R (R Z938 u3 3) u20 20),Z2663,Z5505,(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z2964 121),Z6128,(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u65 Z1692 65),Z3422,Z6576,(R u65 Z1692 65)⟩⟩,⟨⟨(R u43 Z509 43),Z2346,(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R u43 Z509 43)⟩,⟨(R Z1070 u69 69),Z2745,Z5777,(R Z1070 u69 69)⟩,⟨Z1388,(R u121 Z3059 121),Z6228,Z1388⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z3563,Z6704,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u104 (R u102 Z1961 102) 104),Z3739,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z745 71),(R u121 Z2542 121),(R (R Z5171 u20 20) u84 84),(R u71 Z745 71)⟩,⟨(R u7 Z1132 7),(R Z2877 u103 103),(R Z5984 u68 68),(R u7 Z1132 7)⟩,⟨Z1553,(R u126 Z3206 126),Z6400,Z1553⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3837,(R u65 Z66 65)⟩,⟨(R u65 Z854 65),Z2619,Z5298,(R u65 Z854 65)⟩,⟨(R u71 Z1171 71),(R u121 Z2951 121),(R Z6064 u28 28),(R u71 Z1171 71)⟩,⟨Z1595,Z3322,Z6492,Z1595⟩⟩,⟨⟨(R u65 Z418 65),Z2310,Z3880,(R u65 Z418 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z2668,Z5560,(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z1277 121),Z3018,Z6160,(R u121 Z1277 121)⟩,⟨(R u65 Z1704 65),Z3443,Z6604,(R u65 Z1704 65)⟩⟩,⟨⟨Z599,Z2401,(R (R Z4862 u12 12) u76 76),Z599⟩,⟨(R Z1075 u69 69),(R Z2769 u118 118),Z5824,(R Z1075 u69 69)⟩,⟨Z1393,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6248,Z1393⟩,⟨(R u36 Z1834 36),Z3570,(R (R Z6880 u44 44) u68 68),(R u36 Z1834 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1990 7),Z3776,(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z2560,(R (R Z5186 u20 20) u84 84),(R u71 Z751 71)⟩,⟨(R u7 Z1141 7),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6000 u68 68),(R u7 Z1141 7)⟩,⟨(R Z1579 u15 15),(R Z3232 u64 64),Z6424,(R Z1579 u15 15)⟩⟩,⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z2183,Z3860,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u26 Z882 26),Z2631,Z5465,(R u26 Z882 26)⟩,⟨Z1182,(R u121 Z2955 121),Z6080,Z1182⟩,⟨(R (R u96 Z1654 96) u128 128),Z3353,Z6524,(R (R u96 Z1654 96) u128 128)⟩⟩,⟨⟨Z436,(R Z2319 u46 46),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),Z436⟩,⟨Z1032,(R u120 Z2697 120),Z5573,Z1032⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u57 Z3029 57),Z6188,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1744 102),Z3503,Z6628,(R u102 Z1744 102)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R u43 Z2413 43),(R (R Z5059 u20 20) u84 84),(R (R Z625 u5 5) u15 15)⟩,⟨Z1089,(R u62 Z2790 62),Z5831,Z1089⟩,⟨Z1461,Z3124,Z6264,Z1461⟩,⟨(R (R Z1893 u5 5) u38 38),Z3595,Z7087,(R (R Z1893 u5 5) u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1996 7),Z3805,(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z2579,Z5231,(R u1 Z817 1)⟩,⟨(R u7 Z1148 7),(R u57 Z2941 57),(R Z6020 u68 68),(R u7 Z1148 7)⟩,⟨(R u96 Z1583 96),(R Z3259 u128 128),Z6452,(R u96 Z1583 96)⟩⟩,⟨⟨(R u7 Z316 7),(R u43 Z2200 43),Z3868,(R u7 Z316 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z2658,Z5494,(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 Z1212 120),(R u121 Z2960 121),Z6104,(R u120 Z1212 120)⟩,⟨Z1659,Z3384,(R Z6548 u28 28),Z1659⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z2336,(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1049 u5 5),Z2732,Z5763,(R Z1049 u5 5)⟩,⟨Z1358,(R u121 Z3046 121),Z6204,Z1358⟩,⟨(R Z1762 u100 100),Z3521,Z6652,(R Z1762 u100 100)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R (R Z2453 u103 103) u107 107),(R (R Z5072 u20 20) u84 84),(R (R Z647 u69 69) u78 78)⟩,⟨Z1108,(R Z2848 u56 56),Z5858,Z1108⟩,⟨Z1487,(R u62 (R u57 Z3131 57) 62),Z6288,Z1487⟩,⟨(R u102 Z1902 102),Z3663,(R (R Z7737 u28 28) u44 44),(R u102 Z1902 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u104 (R u102 Z1952 102) 104),Z3733,(R Z7814 u44 44)⟩,⟨(R u16 (R u14 Z654 14) 16),(R u121 Z2535 121),(R (R Z5156 u20 20) u84 84),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1127 u118 118),(R u120 Z2856 120),(R Z5968 u68 68),(R Z1127 u118 118)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6376,(R u126 (R u96 Z1530 96) 126)⟩⟩,⟨⟨(R u1 Z41 1),(R u121 Z2115 121),Z3830,(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z2611 u118 118),Z5286,(R u65 Z849 65)⟩,⟨(R u71 Z1165 71),(R (R u57 Z2948 57) u58 58),Z6052,(R u71 Z1165 71)⟩,⟨(R u96 Z1589 96),Z3319,Z6472,(R u96 Z1589 96)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z3877,(R u1 Z398 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z2664,Z5545,(R (R Z940 u3 3) u20 20)⟩,⟨(R u57 Z1248 57),(R u126 (R u121 Z2992 121) 126),Z6136,(R u57 Z1248 57)⟩,⟨(R u65 Z1698 65),Z3425,Z6580,(R u65 Z1698 65)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R u126 Z2380 126),(R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1072 u69 69),Z2758,Z5778,(R Z1072 u69 69)⟩,⟨Z1390,Z3071,Z6232,Z1390⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z3564,Z6708,(R (R (R Z1817 u67 67) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u104 (R u102 Z1963 102) 104),Z3756,(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R u121 Z2544 121),(R (R Z5178 u20 20) u84 84),(R u71 Z746 71)⟩,⟨(R u7 Z1135 7),(R u120 (R u104 Z2910 104) 120),(R Z5988 u68 68),(R u7 Z1135 7)⟩,⟨Z1566,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6404,Z1566⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3854,(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z2623,Z5301,(R u65 Z856 65)⟩,⟨(R u71 Z1172 71),(R u121 Z2952 121),Z6068,(R u71 Z1172 71)⟩,⟨Z1605,Z3326,Z6500,Z1605⟩⟩,⟨⟨(R u65 Z424 65),Z2313,Z3881,(R u65 Z424 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R u36 Z2674 36),Z5561,(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1279 121),(R u57 Z3019 57),Z6168,(R u121 Z1279 121)⟩,⟨Z1712,Z3445,Z6608,Z1712⟩⟩,⟨⟨(R u14 Z605 14),(R u48 (R u43 Z2402 43) 48),(R (R Z4882 u12 12) u76 76),(R u14 Z605 14)⟩,⟨Z1076,(R Z2770 u118 118),Z5826,Z1076⟩,⟨(R u96 Z1427 96),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6252,(R u96 Z1427 96)⟩,⟨Z1871,Z3589,(R Z6897 u44 44),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1992 7),Z3778,(R u65 Z32 65)⟩,⟨(R Z754 u80 80),Z2567,Z5216,(R Z754 u80 80)⟩,⟨(R u7 Z1143 7),(R u57 Z2938 57),(R Z6004 u68 68),(R u7 Z1143 7)⟩,⟨(R u96 Z1580 96),(R Z3233 u64 64),Z6428,(R u96 Z1580 96)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z2185,Z3861,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z897,Z2632,Z5469,Z897⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R u121 Z2956 121),Z6092,(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z3357,Z6528,(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩⟩,⟨⟨Z440,(R Z2320 u46 46),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),Z440⟩,⟨(R Z1044 u5 5),(R u120 Z2703 120),Z5576,(R Z1044 u5 5)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 Z3031 57),Z6192,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u102 Z1755 102),Z3505,Z6632,(R u102 Z1755 102)⟩⟩,⟨⟨Z637,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R Z5063 u20 20) u84 84),Z637⟩,⟨Z1103,Z2825,Z5833,Z1103⟩,⟨(R Z1469 u30 30),(R u62 (R u57 Z3125 57) 62),Z6268,(R Z1469 u30 30)⟩,⟨(R (R Z1894 u5 5) u38 38),Z3609,(R Z7627 u44 44),(R (R Z1894 u5 5) u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1997 7),Z3806,(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z2582 u58 58),Z5271,(R u1 Z823 1)⟩,⟨(R u7 Z1149 7),(R u57 Z2944 57),(R Z6024 u68 68),(R u7 Z1149 7)⟩,⟨(R u96 Z1584 96),(R Z3260 u128 128),(R Z6456 u28 28),(R u96 Z1584 96)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15),(R u43 Z2206 43),Z3873,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨(R (R Z914 u84 84) u90 90),Z2660,Z5495,(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u121 Z2961 121),Z6115,(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u1 Z1666 1),Z3385,(R Z6560 u28 28),(R u1 Z1666 1)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z2342,(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R (R Z491 u78 78) u90 90)⟩,⟨Z1051,Z2735,Z5764,Z1051⟩,⟨Z1359,(R u121 Z3048 121),Z6208,Z1359⟩,⟨Z1765,Z3545,Z6664,Z1765⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R u48 (R (R (R Z2475 u40 40) u44 44) u46 46) 48) u64 64),(R (R Z5105 u20 20) u84 84),(R (R Z649 u69 69) u78 78)⟩,⟨Z1114,(R Z2850 u56 56),Z5864,Z1114⟩,⟨Z1495,(R u126 (R u121 Z3151 121) 126),Z6292,Z1495⟩,⟨(R u102 Z1903 102),Z3707,(R (R Z7763 u28 28) u44 44),(R u102 Z1903 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u104 (R u102 Z1954 102) 104),Z3735,(R Z7827 u44 44)⟩,⟨(R u16 (R u14 Z663 14) 16),(R u121 Z2538 121),(R (R Z5167 u20 20) u84 84),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1128 u118 118),(R u120 Z2858 120),(R Z5976 u68 68),(R Z1128 u118 118)⟩,⟨(R u126 Z1535 126),(R u126 Z3198 126),Z6380,(R u126 Z1535 126)⟩⟩,⟨⟨(R u1 Z42 1),(R u121 Z2117 121),Z3833,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z2612 u118 118),Z5287,(R u65 Z851 65)⟩,⟨(R u71 Z1167 71),(R u121 Z2949 121),Z6056,(R u71 Z1167 71)⟩,⟨Z1592,Z3320,Z6484,Z1592⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z2294 u76 76) u100 100) u112 112),Z3878,(R u1 Z404 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z2665,Z5547,(R (R Z942 u3 3) u20 20)⟩,⟨(R u121 Z1274 121),(R u126 (R u121 Z2996 121) 126),Z6144,(R u121 Z1274 121)⟩,⟨(R u65 Z1700 65),Z3427,Z6592,(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R u126 (R u102 Z2382 102) 126),(R (R Z4774 u12 12) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1073 u69 69),(R Z2766 u118 118),Z5785,(R Z1073 u69 69)⟩,⟨Z1391,(R (R (R Z3092 u44 44) u58 58) u64 64),Z6240,Z1391⟩,⟨(R u36 Z1822 36),Z3566,(R (R Z6852 u44 44) u68 68),(R u36 Z1822 36)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u104 (R u102 Z1965 102) 104),Z3760,(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R u121 Z2548 121),(R (R Z5179 u20 20) u84 84),(R u71 Z748 71)⟩,⟨(R u7 Z1137 7),(R u120 (R u104 Z2914 104) 120),(R (R Z5992 u28 28) u68 68),(R u7 Z1137 7)⟩,⟨(R (R Z1574 u15 15) u32 32),Z3230,Z6408,(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2161 u46 46) u58 58),Z3858,(R u65 Z69 65)⟩,⟨Z859,Z2626,Z5308,Z859⟩,⟨(R u71 Z1174 71),(R u121 Z2953 121),Z6072,(R u71 Z1174 71)⟩,⟨(R u96 Z1637 96),Z3341,Z6508,(R u96 Z1637 96)⟩⟩,⟨⟨(R u65 Z430 65),(R Z2316 u46 46),Z3882,(R u65 Z430 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R u36 Z2680 36),Z5562,(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z1280 121),(R u57 (R u43 Z3021 43) 57),Z6172,(R u121 Z1280 121)⟩,⟨(R u36 Z1726 36),Z3498,Z6620,(R u36 Z1726 36)⟩⟩,⟨⟨(R u14 Z606 14),(R u48 Z2404 48),(R (R Z4900 u12 12) u76 76),(R u14 Z606 14)⟩,⟨Z1077,(R u62 Z2777 62),Z5827,Z1077⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z3118 u128 128),(R Z6256 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z1885,Z3591,(R Z6928 u44 44),Z1885⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1993 7),Z3780,(R u65 Z33 65)⟩,⟨Z811,Z2573,Z5218,Z811⟩,⟨(R u7 Z1145 7),(R u57 Z2939 57),(R Z6008 u68 68),(R u7 Z1145 7)⟩,⟨(R u96 Z1581 96),(R Z3234 u64 64),Z6440,(R u96 Z1581 96)⟩⟩,⟨⟨(R u102 Z292 102),Z2187,Z3864,(R u102 Z292 102)⟩,⟨Z909,Z2645,Z5472,Z909⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R u121 Z2957 121),Z6096,(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z3372,Z6532,(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z2330,(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1046 u5 5),Z2722,Z5583,(R Z1046 u5 5)⟩,⟨Z1341,(R u57 Z3033 57),(R Z6196 u28 28),Z1341⟩,⟨(R u102 Z1756 102),Z3517,Z6644,(R u102 Z1756 102)⟩⟩,⟨⟨Z641,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R Z5065 u20 20) u84 84),Z641⟩,⟨Z1105,Z2836,Z5834,Z1105⟩,⟨(R Z1470 u30 30),(R u62 (R u57 Z3129 57) 62),Z6272,(R Z1470 u30 30)⟩,⟨(R (R Z1895 u5 5) u38 38),Z3610,(R Z7682 u44 44),(R (R Z1895 u5 5) u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u43 Z2086 43) 57),Z3820,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z2602,Z5272,(R u65 Z840 65)⟩,⟨(R u71 Z1158 71),(R u57 Z2945 57),(R Z6028 u68 68),(R u71 Z1158 71)⟩,⟨(R u96 Z1585 96),(R Z3261 u128 128),Z6460,(R u96 Z1585 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u43 Z2207 43),Z3874,(R u71 Z330 71)⟩,⟨(R Z915 u90 90),Z2661,Z5497,(R Z915 u90 90)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R u121 Z2962 121),Z6116,(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u1 Z1672 1),Z3386,(R Z6568 u28 28),(R u1 Z1672 1)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z2344,(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1058,Z2740,Z5766,Z1058⟩,⟨Z1372,(R u121 Z3055 121),Z6212,Z1372⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z3546,Z6668,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R u57 Z2509 57),(R (R Z5107 u20 20) u84 84),(R (R Z650 u69 69) u78 78)⟩,⟨Z1119,(R u120 Z2852 120),(R Z5956 u68 68),Z1119⟩,⟨Z1496,(R u126 (R u121 Z3155 121) 126),Z6356,Z1496⟩,⟨(R u102 Z1905 102),Z3708,(R (R Z7765 u28 28) u44 44),(R u102 Z1905 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12592 ok12592)
