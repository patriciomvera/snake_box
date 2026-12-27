import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s28063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885426228) (lf 155653) (lf 155653)) (node (lf 26941055131685) (lf 981901275053113428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 6124994649384040972300) (lf 14027432081) (lf 14027432081)) (lf 3522863)) (node (node (lf 1207006484530044932) (lf 139652607492186) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11437512784544503578662) (lf 1130507970141470742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 7305604289999667413014) (lf 69825498701915) (lf 69825498701915)) (lf 3408231)) (node (node (lf 1252030384833749010) (lf 918828890037256236) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015911309471) (lf 138004682702958) (lf 105015911309471) (lf 105015911309471)) (node (lf 8523735147) (lf 7674728328156437577760) (lf 8523735147) (lf 8523735147)) (lf 1138790)) (node (node (lf 123708011454623) (lf 918834387595395126) (lf 123708011454623) (lf 123708011454623)) (node (lf 179227241021511) (lf 6272631650169745866760) (lf 179227241021511) (lf 179227241021511)) (node (lf 17181917372) (lf 1071964475802632260) (lf 17181917372) (lf 17181917372)) (lf 10200973336))) (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 119854821359706) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 6494001588452941152268) (lf 51132995624981) (lf 51132995624981)) (lf 3506491)) (node (node (lf 1695883) (lf 116553870114856) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 1130493677161185312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587295) (lf 7305658333195195957270) (lf 17114587295) (lf 17114587295)) (lf 3424633)) (node (node (lf 84122774184073) (lf 94566053888044) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421857) (lf 6051162634893771505672) (lf 106115691421857) (lf 106115691421857)) (node (lf 974931) (lf 1071957877390688292) (lf 974931) (lf 974931)) (lf 94567328989228)) (node (node (lf 11476967587) (lf 918836586618650682) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 8781397851398063046664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105537) (lf 7084369463003828371480))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (node (lf 909351) (lf 1130488177992351752) (lf 909351) (lf 909351)) (node (lf 2023575) (lf 7674521155976508391444) (lf 2023575) (lf 2023575)) (lf 3342663)) (node (node (lf 1204243) (lf 981896874993221672) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 1130525563267301412) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564843680) (lf 7674737329858134196246) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408255)) (node (node (lf 12416393353) (lf 7114129460) (lf 12416393353) (lf 12416393353)) (node (lf 9445602264933595480224) (lf 7453151213295266594824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1126035161941164210) (lf 882806693175001126) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 102263910498362)) (node (node (lf 94569074278532) (lf 1144019866925072448) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344237589254090412032012) (lf 999900281473581064) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3227913) (lf 1143997876692369432))) (node (node (node (lf 1188972293469052932) (lf 119860458373196) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3557187619) (lf 1130491476795719692) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066955) (lf 7305703368091958116372) (lf 122610245066955) (lf 122610245066955)) (lf 3490133)) (node (node (lf 46732801155093) (lf 94564845518892) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559213) (lf 1130517867088445482) (lf 12953559213) (lf 12953559213)) (node (lf 61030211084331) (lf 6494001599448057430048) (lf 61030211084331) (lf 61030211084331)) (lf 1138728)) (node (node (lf 14966595743) (lf 123152416636980) (lf 14966595743) (lf 14966595743)) (node (lf 42336097181763) (lf 8781325793804024987656) (lf 42336097181763) (lf 42336097181763)) (node (lf 206716307161204) (lf 936849888971980842) (lf 206716307161204) (lf 206716307161204)) (lf 116557561512020)) (node (node (lf 26940786647049) (lf 8265123241897275113548) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 8781587002582412951560) (lf 14966972619) (lf 14966972619)) (lf 3490073) (lf 17046683688)))) (node (node (node (node (lf 1161964990027153412) (lf 14630469684) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26941055082509) (lf 9371954912317672259668) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7453160222693544607756) (lf 6107603027) (lf 6107603027)) (lf 3424565)) (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 1130534358420930582) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195727) (lf 7305631311597431685142) (lf 123710025195727) (lf 123710025195727)) (lf 3441003)) (node (node (lf 10671562903) (lf 954857685848326188) (lf 10671562903) (lf 10671562903)) (node (lf 864796144299327646) (lf 1130517868430622782) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2105583) (lf 7305658340891777351716) (lf 2105583) (lf 2105583)) (lf 17046790270)) (node (node (lf 123708011454609) (lf 981884782378696758) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 7453223270889304653832) (lf 40136939708425) (lf 40136939708425)) (node (lf 14093884496544365527102) (lf 1071965575314260038) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 10201137176))) (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 1144037459110969440) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308438262509764628) (lf 828755799320117260) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3408193)) (node (node (lf 927828394321723526) (lf 139646432870440) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 106115288719513) (lf 101165808181280) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332689952801) (lf 828759098526138390) (lf 53332689952801) (lf 53332689952801)) (lf 3539321)) (node (node (lf 101715631349911) (lf 1144008871808794668) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691323553) (lf 7231754255613330292744) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 8191246171619522560036) (lf 679987) (lf 679987)) (lf 9060286516)) (node (node (lf 12013854883) (lf 9371927876426256826426) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 7674611221371986198536) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195139) (lf 837753100688637976))) (node (node (node (lf 13221601413) (lf 12885770304) (lf 13221601413) (lf 13221601413)) (node (lf 3288703017) (lf 1130496974085505032) (lf 3288703017) (lf 3288703017)) (node (lf 1843413) (lf 7305631310497920057364) (lf 1843413) (lf 1843413)) (lf 3195211)) (node (node (lf 5570256915) (lf 116555078336552) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 138001058676774) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 6272631660065350516762) (lf 1859747) (lf 1859747)) (lf 3539327)) (node (node (lf 155037179535378) (lf 1008918473160097844) (lf 155037179535378) (lf 155037179535378)) (node (lf 4765294659) (lf 5682272789415183171592) (lf 4765294659) (lf 4765294659)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543)) (lf 105562445234240)) (node (node (lf 6912548903) (lf 1144026463994478664) (lf 6912548903) (lf 6912548903)) (node (lf 112713566560397) (lf 7674701293364533772296) (lf 112713566560397) (lf 112713566560397)) (lf 3195149) (lf 426024))) (node (node (node (lf 684626317392527492) (lf 13691191372) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388643) (lf 1130514566540247052) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868874) (lf 891813891221798932) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3440987)) (node (node (lf 83418980840614172431630340) (lf 7822239236948668891180) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362592315) (lf 1130507971886301232) (lf 4362592315) (lf 4362592315)) (node (lf 109412288176133265261609034) (lf 7674593220167616217120) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 12214951990)) (node (node (lf 12819095703) (lf 139646433280052) (lf 12819095703) (lf 12819095703)) (node (lf 11953832472922519257092) (lf 7231817306008113594376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1007723) (lf 891813893100847152) (lf 1007723) (lf 1007723)) (lf 119855827959898)) (node (node (lf 1333091880732491784) (lf 9371927886321861476428) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040845519) (lf 6051198665889813790732) (lf 16040845519) (lf 16040845519)) (lf 3277083) (lf 105564659515436)))) (node (node (node (node (lf 1335429) (lf 983092) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 1144030862041350228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 6051252709085342334988) (lf 14295916739) (lf 14295916739)) (lf 3359031)) (node (node (lf 7527046280383705464964) (lf 983146) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 1130496975293464602) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 6493992586751244533782) (lf 15101321375) (lf 15101321375)) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 8265123224305089069100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019321196298398) (lf 1130517868967493702) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16040730801) (lf 828759099465662500) (lf 16040730801) (lf 16040730801)) (lf 116557292929064)) (node (node (lf 1008911880453079184) (lf 1144014369366786102) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 9445881521099734106302) (lf 7305793463174249873470) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 123155503644696))) (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (node (lf 401451) (lf 139646433312870) (lf 401451) (lf 401451)) (node (lf 1827027) (lf 891813890684928012) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 14026940557) (lf 954865381221548072) (lf 14026940557) (lf 14026940557)) (node (lf 12416630936) (lf 1130517866417356832) (lf 12416630936) (lf 12416630936)) (node (lf 1585320401323032608) (lf 855785094336987158) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3391869)) (node (node (lf 12416393367) (lf 102261426962484) (lf 12416393367) (lf 12416393367)) (node (lf 106115557171361) (lf 8781280757807751200776) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635)) (lf 9060679732)) (node (node (lf 8338730055520019054755) (lf 105561169920064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 7305703361494888349704) (lf 42336231399437) (lf 42336231399437)) (lf 3260675) (lf 9371810764144247308312))) (node (node (node (lf 7231862348606289805445) (lf 14227767368) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474381414440) (lf 1130512367248523272) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15034122392) (lf 7305649324896429572116) (lf 15034122392) (lf 15034122392)) (lf 3211601)) (node (node (lf 14161191059) (lf 119853613269032) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 1130517866820010022) (lf 102816351084699) (lf 102816351084699)) (node (lf 1613989) (lf 936849887898239002) (lf 1613989) (lf 1613989)) (lf 918817895927611416)) (node (node (lf 837756402512576650) (lf 1144026463994478644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 6272568599774962565128) (lf 13624713411) (lf 13624713411)) (node (lf 8523800679) (lf 7305793449980110340134) (lf 8523800679) (lf 8523800679)) (lf 9060565064)) (node (node (lf 6912663591) (lf 8053932104) (lf 6912663591) (lf 6912663591)) (node (lf 114362968260748) (lf 7674728314962298044424) (lf 114362968260748) (lf 114362968260748)) (lf 3178773) (lf 589864))) (node (node (node (lf 83572548509830) (lf 14227914836) (lf 83572548509830) (lf 83572548509830)) (node (lf 837769598262853778) (lf 1130507970007253012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 7305793440084505690132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277151)) (node (node (lf 954846693886673028) (lf 837764095804915756) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228341815) (lf 1130517867491098672) (lf 4228341815) (lf 4228341815)) (node (lf 109412288176132714901618730) (lf 7305703374689027883040) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 13691314252)) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 14295867589) (lf 6493974564656153624584) (lf 14295867589) (lf 14295867589)) (node (lf 2056411) (lf 7674737344151785357360) (lf 2056411) (lf 2056411)) (lf 123154631426144)) (node (node (lf 3959775267) (lf 9371954907919625748556) (lf 3959775267) (lf 3959775267)) (node (lf 184723389907016) (lf 828743704692031500) (lf 184723389907016) (lf 184723389907016)) (lf 3277089) (lf 119858310889516)))) (node (node (node (node (lf 1597575) (lf 12214403126) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 9371954915616207143002) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 7453205258689818394636) (lf 1728659) (lf 1728659)) (lf 3522871)) (node (node (lf 1187975) (lf 94566053412904) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 1130514567479771162) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587355) (lf 8781388851895389683734) (lf 17114587355) (lf 17114587355)) (lf 3424627)) (node (node (lf 18143619768329) (lf 9371927868729675431980) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 1130534363252768862) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248690353) (lf 7674638258362913259556) (lf 17248690353) (lf 17248690353)) (lf 9329115176)) (node (node (lf 2885984291) (lf 8043645209526441345082) (lf 2885984291) (lf 2885984291)) (node (lf 1486246157188956235) (lf 7305658325498614562824) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2105599) (lf 8781587035567761784900) (lf 2105599) (lf 2105599)) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 12483117114) (lf 2483200005) (lf 2483200005)) (node (lf 352295) (lf 138000521404464) (lf 352295) (lf 352295)) (node (lf 2023647) (lf 7674728317161321299980) (lf 2023647) (lf 2023647)) (lf 3162439)) (node (node (lf 11879587985) (lf 1144016568389681192) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1130496975964553252) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821457) (lf 7305766419586253045782) (lf 17248821457) (lf 17248821457)) (lf 3506557)) (node (node (lf 12416393365) (lf 981890277923356724) (lf 12416393365) (lf 12416393365)) (node (lf 141300197630113) (lf 828743704423596040) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056371) (lf 7231916401692590342182) (lf 2056371) (lf 2056371)) (lf 864793392365174842)) (node (node (lf 29140078338053) (lf 981890279936835648) (lf 29140078338053) (lf 29140078338053)) (node (lf 59928820162629) (lf 855785093397463048) (lf 59928820162629) (lf 59928820162629)) (lf 3547567) (lf 918817894920978456))) (node (node (node (lf 1630343) (lf 868424) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 1130534357481406472) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 7674593213570546450452) (lf 52232909840411) (lf 52232909840411)) (lf 3375445)) (node (node (lf 14161240211) (lf 819749693805723692) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 138001058709546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012121219142) (lf 828752502127362080) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83571944243224)) (node (node (lf 8043618172539877081226) (lf 119853613269044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (node (lf 17114783927) (lf 7674737338654227218470) (lf 17114783927) (lf 17114783927)) (lf 112159515000908)) (node (node (lf 12215181446) (lf 954875278034370636) (lf 12215181446) (lf 12215181446)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (lf 3211543) (lf 15033172008))) (node (node (node (lf 1663115) (lf 123159932829786) (lf 1663115) (lf 1663115)) (node (lf 11363716796102272647188) (lf 1130493676490096662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 7674737328758622568468) (lf 6510321749) (lf 6510321749)) (lf 3490145)) (node (node (lf 116558434312324) (lf 94566053642284) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117051) (lf 138001998348358) (lf 140200686117051) (lf 140200686117051)) (node (lf 1639370194860736556) (lf 909828290536620064) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 14630871130)) (node (node (lf 158336117375009) (lf 864791191127326774) (lf 158336117375009) (lf 158336117375009)) (node (lf 954875284410613892) (lf 7305631303900850290696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1711434936395595868) (lf 936853188446388286) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 9329115242)) (node (node (lf 102266125508746) (lf 1144026463994724428) (lf 102266125508746) (lf 102266125508746)) (node (lf 14027448525) (lf 7453151215494289850380) (lf 14027448525) (lf 14027448525)) (lf 3522857) (lf 11543707692))))) (node (node (node (node (node (lf 548869) (lf 589876) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 9371927890719907987540) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 6272568601973985820684) (lf 15101206673) (lf 15101206673)) (lf 3244337)) (node (node (lf 147339658756109) (lf 15033221216) (lf 147339658756109) (lf 147339658756109)) (node (lf 11437512784544503578646) (lf 1130514567211335702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 192420978090074) (lf 6125039690877872898070) (lf 192420978090074) (lf 192420978090074)) (lf 3457383)) (node (node (lf 152835740336151) (lf 9371864818334892130348) (lf 152835740336151) (lf 152835740336151)) (node (lf 140200551866551) (lf 1130511271360757822) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523735143) (lf 7674737335355692335136) (lf 8523735143) (lf 8523735143)) (lf 1138794)) (node (node (lf 106113677861009) (lf 9371864823832450269238) (lf 106113677861009) (lf 106113677861009)) (node (lf 179227241013314) (lf 6493992579054663139336) (lf 179227241013314) (lf 179227241013314)) (node (lf 14093884496544902529118) (lf 909835988728627270) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 100065759117336))) (node (node (node (lf 1597587) (lf 12214648886) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 1144034160576118874) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308438262509879364) (lf 828753600296828940) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3522875)) (node (node (lf 1302663) (lf 119852807651368) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 1130494776672829472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161129118) (lf 7674593214670058078230) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3449251)) (node (node (lf 101715094462613) (lf 1144008871808647212) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691389105) (lf 6124949611188743929864) (lf 106115691389105) (lf 106115691389105)) (node (lf 974899) (lf 7305766427282834440228) (lf 974899) (lf 974899)) (lf 94567329103916)) (node (node (lf 12013838499) (lf 981886980193992762) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 6494019600652427411464) (lf 927853687049044106) (lf 927853687049044106)) (lf 17248821441) (lf 819738702179123224))) (node (node (node (lf 13221568645) (lf 119859653066816) (lf 13221568645) (lf 13221568645)) (node (lf 909375) (lf 1130491476527284232) (lf 909375) (lf 909375)) (node (lf 14967005335) (lf 8191029990041315360788) (lf 14967005335) (lf 14967005335)) (lf 3457353)) (node (node (lf 1543675923) (lf 112157300195368) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 1130534359360454692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 8191246163922941165590) (lf 1859683) (lf 1859683)) (lf 3441023)) (node (node (lf 6789122479188201341064) (lf 8053653556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445602264933327044768) (lf 7674512142180183867400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 991349) (lf 891813892429758502) (lf 991349) (lf 991349)) (lf 105562176553024)) (node (node (lf 1368103) (lf 954875276826345544) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 1071957875511640072) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3260681) (lf 83570937643032))) (node (node (node (lf 1188989885655097348) (lf 123158993305676) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3557187603) (lf 1130494775330652172) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 7674638249566820237332) (lf 122610245066907) (lf 122610245066907)) (lf 3539285)) (node (node (lf 46732801122309) (lf 94565113954348) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565801365676) (lf 1130525563669954602) (lf 105565801365676) (lf 105565801365676)) (node (lf 59930565173291) (lf 828753601639006240) (lf 59930565173291) (lf 59930565173291)) (lf 11543863340)) (node (node (lf 10671579287) (lf 123153356161076) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 5903651732698609958920) (lf 46734143692867) (lf 46734143692867)) (node (lf 25233924212) (lf 7674728333653995716650) (lf 25233924212) (lf 25233924212)) (lf 116557293224020)) (node (node (lf 1333091880732508196) (lf 981896875798642764) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714443) (lf 5534689831825006821388) (lf 16040714443) (lf 16040714443)) (lf 3162395) (lf 11543150636)))) (node (node (node (node (lf 1106053) (lf 15033172020) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 116556286443604) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704933443) (lf 7674521151578461880332) (lf 5704933443) (lf 5704933443)) (lf 3473717)) (node (node (lf 112711552835717) (lf 868454) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957911) (lf 1130491477735243802) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862875) (lf 7674566193072293806102) (lf 140202833862875) (lf 140202833862875)) (lf 3457387)) (node (node (lf 12282175639) (lf 954857686116761644) (lf 12282175639) (lf 12282175639)) (node (lf 1144019871287689398) (lf 1130525565012131902) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1958097) (lf 7674593222366639472676) (lf 1958097) (lf 1958097)) (lf 9060122664)) (node (node (lf 864779649745617040) (lf 9371927874227233570870) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120453641) (lf 7674584199774221926408) (lf 44535120453641) (lf 44535120453641)) (node (lf 140204310388927) (lf 936859785516154954) (lf 140204310388927) (lf 140204310388927)) (lf 112160387203096))) (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 123153356243040) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916741) (lf 7231916387398939181068) (lf 14295916741) (lf 14295916741)) (lf 3440961)) (node (node (lf 9731940489) (lf 918834384642424872) (lf 9731940489) (lf 9731940489)) (node (lf 105565532897432) (lf 138001058627616) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332555735073) (lf 7231916392896497319958) (lf 53332555735073) (lf 53332555735073)) (lf 3187075)) (node (node (lf 10805780631) (lf 100062672109620) (lf 10805780631) (lf 10805780631)) (node (lf 141300197744817) (lf 7305541231908302716936) (lf 141300197744817) (lf 141300197744817)) (node (lf 111830139851395718072385586) (lf 8781541981979301953572) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123154631229492)) (node (node (lf 15235080355) (lf 102262635315258) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 828759097586614280) (lf 1679437) (lf 1679437)) (lf 3219847) (lf 9371783742546483036184))) (node (node (node (lf 11074183301) (lf 12885884992) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 1130500272620437512) (lf 4362477613) (lf 4362477613)) (node (lf 1745049) (lf 6125057704176870785044) (lf 1745049) (lf 1745049)) (lf 3391821)) (node (node (lf 10134659219) (lf 116556286296104) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 1130507971215212582) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859781) (lf 6493992588950267789338) (lf 1859781) (lf 1859781)) (lf 10201653272)) (node (node (lf 1270064576834265106) (lf 112157031759924) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5033730115) (lf 5903633718300100444168) (lf 5033730115) (lf 5033730115)) (node (lf 8523817079) (lf 1071957877524906022) (lf 8523817079) (lf 8523817079)) (lf 105562445381696)) (node (node (lf 56628540153895) (lf 119854821228616) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724033677) (lf 8191210127429340741640) (lf 114912724033677) (lf 114912724033677)) (lf 3244301) (lf 12214255656))) (node (node (node (lf 684626317392527492) (lf 139651667968076) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12282388627) (lf 1130525561656688652) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868826) (lf 936849887495585812) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490139)) (node (node (lf 117108257235091) (lf 8043600165833586163756) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956091) (lf 1130511270421233712) (lf 69823350956091) (lf 69823350956091)) (node (lf 109412288176133265261609002) (lf 7305676353091263610912) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 12483387450)) (node (node (lf 14966579351) (lf 8053932084) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 7453178234893030866952) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007707) (lf 7305793455477668479024) (lf 1007707) (lf 1007707)) (lf 119856096395354)) (node (node (lf 1400875) (lf 1008918473562914892) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 6124985642184786214924) (lf 1712209) (lf 1712209)) (lf 3178785) (lf 11543314476)))) (node (node (node (node (lf 1597573) (lf 17046683700) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1008926170144309338) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 6125039685380314759180) (lf 14295916691) (lf 14295916691)) (lf 3408183)) (node (node (lf 918828891648401546) (lf 17046683754) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669479) (lf 1130500273828397082) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 828752501456273430) (lf 140202833862863) (lf 140202833862863)) (lf 3482023)) (node (node (lf 1253401) (lf 981879283612598316) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1130525565817438282) (lf 1581121) (lf 1581121)) (node (lf 2105553) (lf 7010555471708161441828) (lf 2105553) (lf 2105553)) (lf 116557561364520)) (node (node (lf 8265006124671624741008) (lf 100063612059702) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 58829979623499) (lf 828753600028393480) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445881521099733975230) (lf 7674728344649111994430) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 10201382936))) (node (node (node (lf 1409392645) (lf 119859250413626) (lf 1409392645) (lf 1409392645)) (node (lf 401447) (lf 139646433427562) (lf 401447) (lf 401447)) (node (lf 1728711) (lf 909828289194442764) (lf 1728711) (lf 1728711)) (lf 3195205)) (node (node (lf 10805715081) (lf 981886979388424232) (lf 10805715081) (lf 10805715081)) (node (lf 105565532897432) (lf 1130525562998865952) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321425) (lf 891813891356016662) (lf 15101321425) (lf 15101321425)) (lf 3416479)) (node (node (lf 10805780629) (lf 102262634922036) (lf 10805780629) (lf 10805780629)) (node (lf 106115557105825) (lf 6051198663690790535176) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023603) (lf 7674611237864660615206) (lf 2023603) (lf 2023603)) (lf 9329115188)) (node (node (lf 1351717) (lf 918839884214009920) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 7674638242969750470664) (lf 51132458688525) (lf 51132458688525)) (lf 3416479) (lf 83570937364504))) (node (node (node (lf 1122439) (lf 14630469704) (lf 1122439) (lf 1122439)) (node (lf 12953460909) (lf 1130514566271811592) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 6494001592850987663380) (lf 1794139) (lf 1794139)) (lf 3244369)) (node (node (lf 10403111059) (lf 119853881704488) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 1130525563401519142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15168209060) (lf 7674737332057157451802) (lf 15168209060) (lf 15168209060)) (lf 954846692946640920)) (node (node (lf 981871590588432522) (lf 116555078336564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (node (lf 8523800631) (lf 7453367402570055188518) (lf 8523800631) (lf 8523800631)) (lf 9329115208)) (node (node (lf 100066766635142) (lf 139646433427528) (lf 100066766635142) (lf 100066766635142)) (node (lf 112713499443340) (lf 8191237149027105013768) (lf 112713499443340) (lf 112713499443340)) (lf 3195157) (lf 13690830888))) (node (node (node (lf 1155211) (lf 14227947604) (lf 1155211) (lf 1155211)) (node (lf 29140480991253) (lf 1130534358286712852) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321755) (lf 7453367392674450538516) (lf 6510321755) (lf 6510321755)) (lf 3342687)) (node (node (lf 116558434312338) (lf 837764096744439852) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823216705591) (lf 1130525564072607792) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315742797) (lf 855785095008075808) (lf 7315742797) (lf 7315742797)) (lf 13691347020)) (node (node (lf 53330676293657) (lf 8264979114614571089974) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747289221) (lf 828750301493461000) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056379) (lf 7674755358550294872112) (lf 2056379) (lf 2056379)) (lf 9060679782)) (node (node (lf 7181131819) (lf 112158239932492) (lf 7181131819) (lf 7181131819)) (node (lf 184724396580940) (lf 7010429357724455305228) (lf 184724396580940) (lf 184724396580940)) (lf 3326241) (lf 123156845821996)))) (node (node (node (node (lf 1204363) (lf 112162400469046) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 119853881802842) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6493992581253686394892) (lf 14698569923) (lf 14698569923)) (lf 3359035)) (node (node (lf 1302673) (lf 100059182432296) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 1130517866014703642) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070879) (lf 6494001593950499291158) (lf 14967070879) (lf 14967070879)) (lf 3252619)) (node (node (lf 18143619751945) (lf 1008900881376870444) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 5460866824533992112136) (lf 175926222913568) (lf 175926222913568)) (node (lf 140753461969072) (lf 855785095276511268) (lf 140753461969072) (lf 140753461969072)) (lf 94567328710700)) (node (node (lf 6644080675) (lf 864793391090106426) (lf 6644080675) (lf 6644080675)) (node (lf 113813212455107) (lf 7453232278088559411208) (lf 113813212455107) (lf 113813212455107)) (node (lf 17249067233) (lf 8781650085962545086532) (lf 17249067233) (lf 17249067233)) (lf 83567715975192))) (node (node (node (lf 4630683653) (lf 12483231802) (lf 4630683653) (lf 4630683653)) (node (lf 516139) (lf 138001460928574) (lf 516139) (lf 516139)) (node (lf 1826967) (lf 7674737324360576057356) (lf 1826967) (lf 1826967)) (lf 3211591)) (node (node (lf 14027071633) (lf 954868679756480552) (lf 14027071633) (lf 14027071633)) (node (lf 32439015923739) (lf 1130500274499485732) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101206689) (lf 7305793441184017317910) (lf 15101206689) (lf 15101206689)) (lf 3539325)) (node (node (lf 101715631349897) (lf 105559961894964) (lf 101715631349897) (lf 101715631349897)) (node (lf 7121298999747529801888) (lf 7010429355525432049672) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795)) (lf 981886982677020730)) (node (node (lf 10773096719422698307588) (lf 9371927879724791709760) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388872717) (lf 882806691161735176) (lf 44535388872717) (lf 44535388872717)) (lf 3383707) (lf 9371864807339775852568))) (node (node (node (lf 1122313) (lf 983112) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1130484879725854732) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 8781397857995132813332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 918828887084269612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1130507971483648042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13208400242012121219110) (lf 7305649331493499338784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571944390680)) (node (node (lf 10805829787) (lf 119853881704500) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 7453160220494521352200) (lf 15235375299) (lf 15235375299)) (node (lf 2023607) (lf 8191246172719034187814) (lf 2023607) (lf 2023607)) (lf 112159515033676)) (node (node (lf 26940786663461) (lf 954875278302806092) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966989007) (lf 8781541966586139164680) (lf 14966989007) (lf 14966989007)) (lf 3227927) (lf 835624))) (node (node (node (lf 1155085) (lf 14630568026) (lf 1155085) (lf 1155085)) (node (lf 1387172460461588500) (lf 1130494776001740822) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 8781541973183208931348) (lf 6510321741) (lf 6510321741)) (lf 3514795)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 138002266783818) (lf 106115691372703) (lf 106115691372703)) (node (lf 1957999) (lf 936849888300892192) (lf 1957999) (lf 1957999)) (lf 15033491552)) (node (node (lf 1297089473536073752) (lf 864791192066850870) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1630279) (lf 7674566185375712411656) (lf 1630279) (lf 1630279)) (node (lf 2105595) (lf 891820490707484740) (lf 2105595) (lf 2105595)) (lf 139647305891960)) (node (node (lf 837764100167843978) (lf 1144026463994839116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101206735) (lf 7674512144379207122956) (lf 15101206735) (lf 15101206735)) (lf 3391789) (lf 139649520484396))))) (node (node (node (node (node (lf 286739) (lf 13690830900) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 1008922871609426004) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 6493929530858903093260) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375413)) (node (node (lf 95117487743109) (lf 15033253984) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512780695877238806) (lf 1130517865746268182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 192422991364191) (lf 6493974572352735019030) (lf 192422991364191) (lf 192422991364191)) (lf 3359083)) (node (node (lf 100615582834835) (lf 8043735273822407524396) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200551866527) (lf 1130512370872401982) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114718415) (lf 6272640672762163413028) (lf 17114718415) (lf 17114718415)) (lf 1106040)) (node (node (lf 123705863905425) (lf 954863183406465078) (lf 123705863905425) (lf 123705863905425)) (node (lf 113263053914246) (lf 828752500516749320) (lf 113263053914246) (lf 113263053914246)) (node (lf 14093884496544902529086) (lf 936857586492899398) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 102264782405656))) (node (node (node (lf 1597603) (lf 12214681654) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 1144034160576233562) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308438262509879316) (lf 7305658327697637818380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935)) (node (node (lf 1695879) (lf 123151745187880) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 1130496975696117792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3473785)) (node (node (lf 10268893333) (lf 94566053920812) (lf 10268893333) (lf 10268893333)) (node (lf 106115691389089) (lf 6272523563778688778248) (lf 106115691389089) (lf 106115691389089)) (node (lf 1007699) (lf 7305793448880598712356) (lf 1007699) (lf 1007699)) (lf 100064886702132)) (node (node (lf 15235063971) (lf 981886980462428218) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 7305676339897124077576) (lf 981897982156300426) (lf 981897982156300426)) (lf 3162371) (lf 9371765728147973521432))) (node (node (node (lf 10000375941) (lf 123158187999296) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567661961254) (lf 1130493675550572552) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14966907031) (lf 7305604288900155785236) (lf 14966907031) (lf 14966907031)) (lf 3490121)) (node (node (lf 1812111379) (lf 112158239719464) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 1130496976098770982) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181492323) (lf 7674755344256643710998) (lf 7181492323) (lf 7181492323)) (lf 3473791)) (node (node (lf 1269787) (lf 954875276826345524) (lf 1269787) (lf 1269787)) (node (lf 9445602263833815416992) (lf 8191020976244990836744) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 958549) (lf 909828290939273254) (lf 958549) (lf 958549)) (lf 105562444988480)) (node (node (lf 2751782947) (lf 1008918473160097864) (lf 2751782947) (lf 2751782947)) (node (lf 114912724082885) (lf 7231979435594699227144) (lf 114912724082885) (lf 114912724082885)) (lf 3326217) (lf 1143997876692402200))) (node (node (node (lf 1188989886728839172) (lf 13691043916) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3959873587) (lf 1130500272888872972) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 8781442893991406600212) (lf 122610245001371) (lf 122610245001371)) (lf 3359067)) (node (node (lf 10182836929063844724740) (lf 94566053478444) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 1130534359763107882) (lf 1564735) (lf 1564735)) (node (lf 59930564976683) (lf 7231871362397781671968) (lf 59930564976683) (lf 59930564976683)) (lf 1105972)) (node (node (lf 12819095707) (lf 1144037459110920244) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 6125012661583527231496) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056315) (lf 7674737340853250474026) (lf 2056315) (lf 2056315)) (lf 116557561659476)) (node (node (lf 1333088032240467976) (lf 981896876067078220) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972615) (lf 5682263784414951669772) (lf 14966972615) (lf 14966972615)) (lf 3195163) (lf 100067101294636)))) (node (node (node (node (lf 1138821) (lf 835636) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1144030862041202772) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 8781325796003048243212) (lf 1745107) (lf 1745107)) (lf 3506485)) (node (node (lf 774698310208405636) (lf 983142) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091751) (lf 1130493676758532122) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 6125057705276382412822) (lf 15101321423) (lf 15101321423)) (lf 3506539)) (node (node (lf 12282159251) (lf 954857687056285740) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287689374) (lf 1130534361105285182) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1958065) (lf 828755800930730020) (lf 1958065) (lf 1958065)) (lf 100064618266664)) (node (node (lf 1008894837821472912) (lf 1008906379203444790) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 8781388844198808289288) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773386943) (lf 999913478834339920) (lf 140203773386943) (lf 140203773386943)) (lf 116558433779736))) (node (node (node (lf 1409359877) (lf 12482838586) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 1144037459111002208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295802005) (lf 7305703363693911605260) (lf 14295802005) (lf 14295802005)) (lf 3506497)) (node (node (lf 10805715085) (lf 100062403674152) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 1130507970812559392) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457348688) (lf 7305703369191469744150) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3219847)) (node (node (lf 101715094462601) (lf 100063611633716) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744801) (lf 7453115184498247565320) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056439) (lf 7674755351953225105444) (lf 2056439) (lf 2056439)) (lf 9060532276)) (node (node (lf 12013887651) (lf 1144016568390074426) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 7010555456314998652936) (lf 44535388921925) (lf 44535388921925)) (lf 3227907) (lf 7822284261949826400280))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 4362477609) (lf 138001058430984) (lf 4362477609) (lf 4362477609)) (node (lf 1843353) (lf 6493992585651732906004) (lf 1843353) (lf 1843353)) (lf 3457357)) (node (node (lf 10403094675) (lf 1144030862041055272) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 1130512369261789222) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859749) (lf 828753601236353050) (lf 1859749) (lf 1859749)) (lf 10201686040)) (node (node (lf 120409073901723) (lf 112157300195380) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 6051207670890045292552) (lf 5033746499) (lf 5033746499)) (node (lf 8121147495) (lf 7305766428382346068006) (lf 8121147495) (lf 8121147495)) (lf 112159514787912)) (node (node (lf 3691307043) (lf 8053899336) (lf 3691307043) (lf 3691307043)) (node (lf 114362968260804) (lf 7305793433487435923464) (lf 114362968260804) (lf 114362968260804)) (lf 3260685) (lf 12482723880))) (node (node (node (lf 79174032212100) (lf 119860995244116) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550824099) (lf 1130534357749841932) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 1071957876316946452) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162463)) (node (node (lf 117108257235077) (lf 819749698234925100) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956087) (lf 1130512369932877872) (lf 69823350956087) (lf 69823350956087)) (node (lf 109412288176133265261412394) (lf 828759099197227040) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 12886040640)) (node (node (lf 14966841503) (lf 139646433312820) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 8191047997842755108872) (lf 13758931139) (lf 13758931139)) (node (lf 1007675) (lf 7674728336952530599984) (lf 1007675) (lf 1007675)) (lf 119856096542810)) (node (node (lf 3959791659) (lf 1008918473831350348) (lf 3959791659) (lf 3959791659)) (node (lf 53331750395977) (lf 6272559594774731063308) (lf 53331750395977) (lf 53331750395977)) (lf 3211553) (lf 112161729380396)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 1008926170412744794) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 828750301761896460) (lf 1794259) (lf 1794259)) (lf 3424567)) (node (node (lf 918828891447050372) (lf 17046683768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841239) (lf 138001058578458) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 7305649325995941199894) (lf 140202833862815) (lf 140202833862815)) (lf 3359091)) (node (node (lf 18143619768341) (lf 981879283881033772) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356162593) (lf 1130534361910591562) (lf 35738356162593) (lf 35738356162593)) (node (lf 2105521) (lf 7231916400593078714404) (lf 2105521) (lf 2105521)) (lf 123154362794024)) (node (node (lf 1008911880453030032) (lf 1144014369366818870) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1486237360156401730) (lf 7010510420318724866056) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 9445881521099197104318) (lf 7674737351848366751806) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 10201415704))) (node (node (node (lf 2483134469) (lf 123157785346106) (lf 2483134469) (lf 2483134469)) (node (lf 516145) (lf 137998776573974) (lf 516145) (lf 516145)) (node (lf 1728663) (lf 936849886958714892) (lf 1728663) (lf 1728663)) (lf 3227973)) (node (node (lf 11879456905) (lf 1008908577555300392) (lf 11879456905) (lf 11879456905)) (node (lf 12886417560) (lf 1130534359092019232) (lf 12886417560) (lf 12886417560)) (node (lf 15101321377) (lf 936849887629803542) (lf 15101321377) (lf 15101321377)) (lf 3441021)) (node (node (lf 101715094446217) (lf 918839882200645684) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288670369) (lf 6124985639985762959368) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056419) (lf 8781415882289246978086) (lf 2056419) (lf 2056419)) (lf 100064618692662)) (node (node (lf 29139809902627) (lf 918839885153534016) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928551710733) (lf 8191147077034557440008) (lf 59928551710733) (lf 59928551710733)) (lf 3449251) (lf 918817893713018904))) (node (node (node (lf 1237127) (lf 15033172040) (lf 1237127) (lf 1237127)) (node (lf 11879686289) (lf 1130517864806744072) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189259) (lf 828753600833699860) (lf 52233044189259) (lf 52233044189259)) (lf 3260753)) (node (node (lf 12013723795) (lf 119854821228584) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1130534359494672422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 6125057710773940551712) (lf 61029808136231) (lf 61029808136231)) (lf 981868290710913048)) (node (node (lf 981886983952621706) (lf 116556286296116) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (node (lf 7986798647) (lf 7674728331454972461094) (lf 7986798647) (lf 7986798647)) (lf 981896878281670732)) (node (node (lf 11208507526) (lf 8043735291414593568844) (lf 11208507526) (lf 11208507526)) (node (lf 114362968211596) (lf 8781532959386884407304) (lf 114362968211596) (lf 114362968211596)) (lf 3227925) (lf 14227767336))) (node (node (node (lf 1269899) (lf 14228062292) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703204) (lf 1130488178931875862) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869909) (lf 7674728321559367811092) (lf 6241869909) (lf 6241869909)) (lf 3408225)) (node (node (lf 954846693886673028) (lf 8043645201829859950636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341883) (lf 1130534360165761072) (lf 8523341883) (lf 8523341883)) (node (lf 7315742765) (lf 882806692772347936) (lf 7315742765) (lf 7315742765)) (lf 14228185172)) (node (node (lf 158333969637400) (lf 837769594302578742) (lf 158333969637400) (lf 158333969637400)) (node (lf 13758931077) (lf 7010483398720960593928) (lf 13758931077) (lf 13758931077)) (node (lf 1007725) (lf 882809992917844030) (lf 1007725) (lf 1007725)) (lf 9329115238)) (node (node (lf 102815948431523) (lf 1144026463994691660) (lf 102815948431523) (lf 102815948431523)) (node (lf 184724396580936) (lf 7231790286609372577804) (lf 184724396580936) (lf 184724396580936)) (lf 3195173) (lf 11543560236)))) (node (node (node (node (lf 1335435) (lf 116560447045686) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 119854821326938) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 7010501415318493364236) (lf 14698569875) (lf 14698569875)) (lf 3391803)) (node (node (lf 1695889) (lf 4832264232) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 1130525562596212762) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612367) (lf 828753600967917590) (lf 140202699612367) (lf 140202699612367)) (lf 3375481)) (node (node (lf 1261025489527685140) (lf 1008900881645305900) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691421881) (lf 5534653800828964536328) (lf 106115691421881) (lf 106115691421881)) (node (lf 1007735) (lf 891813892295540772) (lf 1007735) (lf 1007735)) (lf 918828891312324652)) (node (node (lf 2886000675) (lf 102262635036730) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 7674593206973476683784) (lf 120410416455883) (lf 120410416455883)) (node (lf 17249067201) (lf 8781560015069509140550) (lf 17249067201) (lf 17249067201)) (lf 83569997676568))) (node (node (node (lf 9463472261) (lf 139650460008506) (lf 9463472261) (lf 9463472261)) (node (lf 909355) (lf 1130480481410842632) (lf 909355) (lf 909355)) (node (lf 2023623) (lf 828744804740546580) (lf 2023623) (lf 2023623)) (lf 3227975)) (node (node (lf 14027202705) (lf 105560230330408) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 138001058660388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821409) (lf 7453367393773962166294) (lf 17248821409) (lf 17248821409)) (lf 3359103)) (node (node (lf 10805780617) (lf 105560230330420) (lf 10805780617) (lf 10805780617)) (node (lf 9445602264933595545776) (lf 7231790284410349322248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859763) (lf 7674638259462424887334) (lf 1859763) (lf 1859763)) (lf 102263910350906)) (node (node (lf 11611185315) (lf 1144019866924924992) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162573) (lf 891813890416492552) (lf 59928820162573) (lf 59928820162573)) (lf 3178761) (lf 9371900836136794882072))) (node (node (node (lf 40134925950981) (lf 17046683720) (lf 40134925950981) (lf 40134925950981)) (node (lf 3691421747) (lf 1130485979237498892) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 7305676346494193844244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424597)) (node (node (lf 1220629) (lf 981879282806980652) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1130512369530224682) (lf 12953559227) (lf 12953559227)) (node (lf 13208400242012120989734) (lf 7674584212968361459744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 83572212826136)) (node (node (lf 10805829783) (lf 119854821228596) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 7674521149379438624776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 206716307161204) (lf 7674755353052736733222) (lf 206716307161204) (lf 206716307161204)) (lf 112159515148364)) (node (node (lf 22542605918217) (lf 954875279242330188) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040730831) (lf 7674755336560062316552) (lf 16040730831) (lf 16040730831)) (lf 3277079) (lf 868392))) (node (node (node (lf 147337511018500) (lf 14630600794) (lf 147337511018500) (lf 147337511018500)) (node (lf 1499191) (lf 1130496975025029142) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 7674755343157132083220) (lf 6241820749) (lf 6241820749)) (lf 3539297)) (node (node (lf 1252030384833749010) (lf 8043699245025388494892) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 140200686117047) (lf 138002669437008) (lf 140200686117047) (lf 140200686117047)) (node (lf 69826438324327) (lf 999900283084193824) (lf 69826438324327) (lf 69826438324327)) (lf 15033524320)) (node (node (lf 106113677910169) (lf 100063611781174) (lf 106113677910169) (lf 106113677910169)) (node (lf 56629748359235) (lf 8781370829800298774536) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056381) (lf 909834889216999492) (lf 2056381) (lf 2056381)) (lf 10200875032)) (node (node (lf 102266058326154) (lf 8265123246295321624660) (lf 102266058326154) (lf 102266058326154)) (node (lf 15101206733) (lf 8781316788803793485836) (lf 15101206733) (lf 15101206733)) (lf 3440941) (lf 12214255668))))) (node (node (node (node (node (lf 548883) (lf 14227767348) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 1008922872817385556) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 7231799293808627335180) (lf 1728595) (lf 1728595)) (lf 3391797)) (node (node (lf 112709673787525) (lf 15033368672) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015777091763) (lf 1130525562327777302) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101321435) (lf 828750302432985110) (lf 15101321435) (lf 15101321435)) (lf 3391851)) (node (node (lf 10268893331) (lf 8265096202707324796972) (lf 10268893331) (lf 10268893331)) (node (lf 140200551833759) (lf 1130514569895690302) (lf 140200551833759) (lf 140200551833759)) (node (lf 17047609550) (lf 828753601907441700) (lf 17047609550) (lf 17047609550)) (lf 1138808)) (node (node (lf 123708011454617) (lf 981884781439172662) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 7010501413119470108680) (lf 44535120453701) (lf 44535120453701)) (node (lf 14093884496544902398014) (lf 999907981276201030) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 105563317338136))) (node (node (node (lf 7158066364012550996100) (lf 12214796342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123812) (lf 123153356210272) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726246480931749908) (lf 7674593209172499939340) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3375425)) (node (node (lf 1695903) (lf 8053489704) (lf 1695903) (lf 1695903)) (node (lf 9076653868811560468630) (lf 1130500274231050272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690051105) (lf 7674611229068567592982) (lf 53332690051105) (lf 53332690051105)) (lf 3506553)) (node (node (lf 88520954929289) (lf 1144008871808679980) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197744825) (lf 6493884492663606050824) (lf 141300197744825) (lf 141300197744825)) (node (lf 1007667) (lf 7674737337554715590692) (lf 1007667) (lf 1007667)) (lf 105562444922932)) (node (node (lf 11476983971) (lf 981886981401952314) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 7453250292487068925960) (lf 981896882577490058) (lf 981896882577490058)) (lf 3187075) (lf 7084387477402337886232))) (node (node (node (lf 11074117765) (lf 12885737536) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1130494775062216712) (lf 1450033) (lf 1450033)) (node (lf 1108007568218308758) (lf 828750302298767380) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3162443)) (node (node (lf 1812127763) (lf 1008922871206674472) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 1130500274633703462) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 828750302701420570) (lf 1859779) (lf 1859779)) (lf 3506559)) (node (node (lf 155035032051730) (lf 981896874993221684) (lf 155035032051730) (lf 155035032051730)) (node (lf 1597507) (lf 8781316786604770230280) (lf 1597507) (lf 1597507)) (node (lf 958517) (lf 936849888703545382) (lf 958517) (lf 958517)) (lf 954868683447631936)) (node (node (lf 3691323431) (lf 112158239719496) (lf 3691323431) (lf 3691323431)) (node (lf 114912724082829) (lf 7305766411889671651336) (lf 114912724082829) (lf 114912724082829)) (lf 3178765) (lf 11543085096))) (node (node (node (lf 1188989886728962057) (lf 13691076684) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12550856883) (lf 1130507969470382092) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 855785094202769428) (lf 120410684874907) (lf 120410684874907)) (lf 3391835)) (node (node (lf 10182981044251920580612) (lf 1144008871808237612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 138001058758704) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076604459) (lf 7305658338692754096160) (lf 61030076604459) (lf 61030076604459)) (lf 1138740)) (node (node (lf 14966579355) (lf 8053899316) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 6493947543058389352456) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040507) (lf 882806693846089776) (lf 1040507) (lf 1040507)) (lf 1008926172627337306)) (node (node (lf 1333091880732508168) (lf 981896877006602316) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040714439) (lf 5903624713299868942348) (lf 16040714439) (lf 16040714439)) (lf 3244315) (lf 102266124582956)))) (node (node (node (node (lf 1204357) (lf 868404) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292772) (lf 1144030862041235540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698586323) (lf 6051225687487578062860) (lf 14698586323) (lf 14698586323)) (lf 3522869)) (node (node (lf 918813498284261508) (lf 17046683750) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091735) (lf 1130494776270176282) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603743) (lf 6272631657866327261206) (lf 17114603743) (lf 17114603743)) (lf 3244397)) (node (node (lf 12282224791) (lf 9371900847131911159852) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 1130514570432561222) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17248936113) (lf 7010528450110397169700) (lf 17248936113) (lf 17248936113)) (lf 9328721960)) (node (node (lf 1008911880453079192) (lf 1008906380142968886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1477224663142137864) (lf 6272640657369000624136) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9445881521099734106334) (lf 1071971072872398928) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 119856968712216))) (node (node (node (lf 2483101701) (lf 112162668904506) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 1144037459111116896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112082825364) (lf 882806691430170636) (lf 117112082825364) (lf 117112082825364)) (lf 3522881)) (node (node (lf 11879456909) (lf 918836583665713192) (lf 11879456909) (lf 11879456909)) (node (lf 105565532897432) (lf 1130514567882424352) (lf 105565532897432) (lf 105565532897432)) (node (lf 1585320401457348640) (lf 7674638250666331865110) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375485)) (node (node (lf 10268893321) (lf 981886979388424244) (lf 10268893321) (lf 10268893321)) (node (lf 106115557171377) (lf 7674476113383164837896) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023651) (lf 8781587017975575740452) (lf 2023651) (lf 2023651)) (lf 9328967732)) (node (node (lf 15235113123) (lf 1144016568390189114) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 7231916385199915925512) (lf 44535388921869) (lf 44535388921869)) (lf 3252619) (lf 864774698452910104))) (node (node (node (lf 13221798021) (lf 13690830920) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1130511267736879112) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 828752501322055700) (lf 15101239449) (lf 15101239449)) (lf 3178833)) (node (node (lf 12013707411) (lf 1008926169741606952) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 1130514568285077542) (lf 105015911211163) (lf 105015911211163)) (node (lf 15235326117) (lf 891813891624452122) (lf 15235326117) (lf 15235326117)) (lf 83571943735320)) (node (node (lf 120409073868947) (lf 112158239719476) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 6124994647185017716744) (lf 13356277955) (lf 13356277955)) (node (lf 8121147447) (lf 8781505954281794551846) (lf 8121147447) (lf 8121147447)) (lf 116557292929096)) (node (node (lf 6912532515) (lf 139646433280072) (lf 6912532515) (lf 6912532515)) (node (lf 936861435992506508) (lf 7453367386077380771848) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326221) (lf 12885426216))) (node (node (node (lf 83572078723204) (lf 123159530176596) (lf 83572078723204) (lf 83572078723204)) (node (lf 12550824083) (lf 1130488178797658132) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 7305766418486741418004) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244383)) (node (node (lf 83572884127876) (lf 7527109346167288709164) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523358271) (lf 1130514568956166192) (lf 8523358271) (lf 8523358271)) (node (lf 109412288167125515646877738) (lf 7231916398394055458848) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1105992)) (node (node (lf 8191210140627843104918) (lf 139646433427508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295802051) (lf 6125039683181291503624) (lf 14295802051) (lf 14295802051)) (node (lf 2089211) (lf 8781532981377116962864) (lf 2089211) (lf 2089211)) (lf 123154362990688)) (node (node (lf 58827831877675) (lf 1008918474770874444) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513262256791060552) (lf 6493920523659648335884) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 3244321) (lf 116559775957036)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1008926171352268890) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 7305631306099873546252) (lf 1728707) (lf 1728707)) (lf 3506487)) (node (node (lf 1187979) (lf 94561490010152) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 1130507970409906202) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070927) (lf 7674584207470803320854) (lf 14967070927) (lf 14967070927)) (lf 3391859)) (node (node (lf 13745439023113) (lf 981879284820557868) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 1130525566220091472) (lf 175926223028272) (lf 175926223028272)) (node (lf 1712305) (lf 7305703376888051138596) (lf 1712305) (lf 1712305)) (lf 9060679720)) (node (node (lf 2617548835) (lf 1144014369366933558) (lf 2617548835) (lf 2617548835)) (node (lf 1486246156249423938) (lf 7231871349203642138632) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 9408965512754617893054) (lf 8191291225207982391364) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 10201530392))) (node (node (node (lf 4630618117) (lf 12483084346) (lf 4630618117) (lf 4630618117)) (node (lf 909361) (lf 137999045009434) (lf 909361) (lf 909361)) (node (lf 1827015) (lf 7305793435686459179020) (lf 1827015) (lf 1827015)) (lf 3342661)) (node (node (lf 14026940553) (lf 102262634922024) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 1130494776941264932) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 1071957876451164182) (lf 123710025113761) (lf 123710025113761)) (lf 3473789)) (node (node (lf 10268876937) (lf 954868679756480564) (lf 10268876937) (lf 10268876937)) (node (lf 141300197695665) (lf 6493920521460625080328) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056403) (lf 828759099599880230) (lf 2056403) (lf 2056403)) (lf 100064887242806)) (node (node (lf 29140078370853) (lf 954868680964603968) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140421) (lf 8781442887394336833544) (lf 51132727140421) (lf 51132727140421)) (lf 3514795) (lf 918817893981454360))) (node (node (node (lf 1368199) (lf 835656) (lf 1368199) (lf 1368199)) (node (lf 12953460881) (lf 1130525561388253192) (lf 12953460881) (lf 12953460881)) (node (lf 51133398212635) (lf 7305658332095684329492) (lf 51133398212635) (lf 51133398212635)) (lf 3342673)) (node (node (lf 12013756563) (lf 123153356161064) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 1130500274902138922) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65427854647335) (lf 6493992592248802672672) (lf 65427854647335) (lf 65427854647335)) (lf 1008889888475185176)) (node (node (lf 981886983751221386) (lf 1008926169741606964) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (node (lf 2089207) (lf 8781532975879558823974) (lf 2089207) (lf 2089207)) (lf 1008918476045942860)) (node (node (lf 100066766635142) (lf 8265096220299510841420) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (lf 3162391) (lf 14630469672))) (node (node (node (lf 1400971) (lf 139652204838996) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703188) (lf 1130491477466808342) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869901) (lf 7453376399873705295892) (lf 6241869901) (lf 6241869901)) (lf 3440993)) (node (node (lf 116558232961156) (lf 864785693569187884) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 138001461477438) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315497005) (lf 891813892027105312) (lf 7315497005) (lf 7315497005)) (lf 14228217940)) (node (node (lf 158336117121048) (lf 8043645207327418089526) (lf 158336117121048) (lf 158336117121048)) (node (lf 14295801989) (lf 7231844327605877866504) (lf 14295801989) (lf 14295801989)) (node (lf 893021) (lf 891817192172601406) (lf 893021) (lf 893021)) (lf 9060679786)) (node (node (lf 94569476931722) (lf 112158239965260) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573325) (lf 7305577262904345001996) (lf 123709085573325) (lf 123709085573325)) (lf 3457321) (lf 11543593004)))) (node (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1144034160576086106) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 7674584201973245181964) (lf 1744981) (lf 1744981)) (lf 3440955)) (node (node (lf 1302667) (lf 112155286732840) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 1130534358689366042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587343) (lf 7231871356900223533078) (lf 17114587343) (lf 17114587343)) (lf 3408249)) (node (node (lf 88520954929301) (lf 1008900882584829996) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691421873) (lf 5903588682303826657288) (lf 106115691421873) (lf 106115691421873)) (node (lf 974947) (lf 936849888569327652) (lf 974947) (lf 974947)) (lf 954857688331354156)) (node (node (lf 11208532131) (lf 918836585679126586) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 8191102041038283653128) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105569) (lf 8191291226307494019142) (lf 2105569) (lf 2105569)) (lf 6863008534118911098904))) (node (node (node (lf 10000343173) (lf 112163071557696) (lf 10000343173) (lf 10000343173)) (node (lf 516135) (lf 1130485978969063432) (lf 516135) (lf 516135)) (node (lf 1630359) (lf 7305586274501646270484) (lf 1630359) (lf 1630359)) (lf 3260743)) (node (node (lf 7674638256168252833928) (lf 8053653544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751532957909018) (lf 1130507971080994852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345375905) (lf 7674728322658879438870) (lf 141302345375905) (lf 141302345375905)) (lf 3383707)) (node (node (lf 12416458905) (lf 1144019866924613684) (lf 12416458905) (lf 12416458905)) (node (lf 9445602264933595545760) (lf 7305577260705321746440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691)) (lf 102263910383674)) (node (node (lf 11611185285) (lf 105561170198592) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 936849886690279432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3211529) (lf 981868289704280088))) (node (node (node (lf 40134926082057) (lf 116561923440716) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959857203) (lf 1130488178260787212) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 828759098391920660) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3473749)) (node (node (lf 46732801122323) (lf 1008900880973856812) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685107373) (lf 1130514568553513002) (lf 12685107373) (lf 12685107373)) (node (lf 61030211084363) (lf 8781388857392947822624) (lf 61030211084363) (lf 61030211084363)) (lf 1105960)) (node (node (lf 12819112095) (lf 123152148201524) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 8191029983444245594120) (lf 1613893) (lf 1613893)) (node (lf 206716307161204) (lf 828759099868315690) (lf 206716307161204) (lf 206716307161204)) (lf 116557293076564)) (node (node (lf 26940786663433) (lf 9371900864724097204300) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 8191291192222633558024) (lf 13893198023) (lf 13893198023)) (lf 3326231) (lf 983080))) (node (node (node (lf 147339658502148) (lf 14630715482) (lf 147339658502148) (lf 147339658502148)) (node (lf 34638307581975) (lf 1130500273559961622) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 8781587009179482718228) (lf 1826911) (lf 1826911)) (lf 3359079)) (node (node (lf 152833727062034) (lf 8265060173910305767468) (lf 152833727062034) (lf 152833727062034)) (node (lf 140200686117023) (lf 138003608961118) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449960551) (lf 7305793446681575456800) (lf 7449960551) (lf 7449960551)) (lf 1106022)) (node (node (lf 123705863954585) (lf 918834386655871030) (lf 123705863954585) (lf 123705863954585)) (node (lf 179225227747394) (lf 6125057697579801018376) (lf 179225227747394) (lf 179225227747394)) (node (lf 2105533) (lf 936856486981271620) (lf 2105533) (lf 2105533)) (lf 94568200896536)) (node (node (lf 1417261) (lf 981901273845153876) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 6051207673089068548108) (lf 123709085556881) (lf 123709085556881)) (lf 3457325) (lf 12482723892))))))
set_option maxRecDepth 524288 in
private def p28063 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc18b86270c353ade08c8a409d6b097c13a4eb380ea15cc0fc4eb182ca0c422d9c5b30af105660b181589d5b15c42b98eac9d5f01d42b88573005a29c4756c0cd02ad3aae13282f3057d3aa60568e6e8d7b1afc35e8e1895332a442738a989b8337045204ea784623a961198ac49d4700fc0374ea1814e141a736c0ab1cd936c674682e509f636c2722c09b013e391274fc56f0ae63a7a745c5471d1536c62b2856f0fc61fec3fc85471b613a7e18882a906193a7602a8169051e0442096c053025a0a3c72080689d17097c7454e9b81fa031c0618a6e9c2b15ec70a4e99808201ba74bc053016e01c274ac02b00fd3a4e2b9856f02d20a3c1884e918bde3a3e34d85c09d07077c7414e8d846e16aa713c0c1018e389a745c2751c120afa744c6bf0c353a1e1a883d49c4f389c5474e858a8e09d470b855e9d0700b40304e818ae615bc29c852d02be39741518310961f2b3c26a8b0e8b931ab42e445bb8b76161a73fc5430b763862736c0731cd939361eb8e4c9cfb1a6c31e4e4d80e615c47264e7b95de378c576415980ea05620e9c5ab046e074a73cc23d0b552c060208dc495cf391c54a41d38b562c040e98ae69ceb00fc0344e5b80f20f5c05441d39cd2394402b85730ae215bc146831103a6027c053816d02ca00940cf83a9046e2a4c5328abb15ae2bcc5778459040a1fc2580c0571602067c72d8e749cef1a6c2ed4e758b5608dc5734e73847a2b62738c4fd11c139be0398e449c731aac2eb4b01960201cc53685ab047a38e2736c03d0119399602b8e5b851a074a71cc05703a60a3456c4b018afa01cc536822700222c0404d808c8bd31a442f44b018afa01cc53682270ae615bc188828d011a15f42bd85730ade026c0568e3894db15cc73245ab8afa15cc72d85ab00e629b45398b01044e39960d381fc960329cc5808e538ae615bc191828d061529ce56a85ab1cb6399457a821704722b92536c5ab1cb6086c1108ae504622bd22d3c5a70bae03fa2f2c05300d116ae2d5809f1ca516ae72d8e691cc22ad42be8a6d15ca08b47368e53014605b40b4816516322a2454f85ab0226046408a8a728b57031c2b7823915aa074c13e80fd0bae17642d385ab0bd617940bb8149028e12040f988929ca7396c73485730ade394a539ca7314b2012c6f34e539ca60c32736ce5b14da2b942be822d033e08e456a4e6b8d5a1792536ca6d1cb639a40ff85730ae215bc10981fd1586008401280351c4e2a7c03e85c70b4e178c735830d014e05b40b483a916322a2458a80c708b20522735ce5b1ca639a62be8573045608bc733c077034207f2732c23315a9398e35586389cc3057c2b9856f06520c3272dce5b1601397e2f581769c8714e4296805500ae0a8c7214e5b8ae615bc72d8af506460c3404d82589cbb15cc2b7815f064a0c3272dce5104622b922d7c5af0bb603fa713c1651c4d3966023808c9caf032c0884e558bae1aac2de45d38d5a174a729c323160139462b98e4f80ee07e2726c3c70749373e03c8dce9c97378c2234e498d821a1e359868682b315cc2b881589c8f15cc2b8815580ea05520acc0d302b13916022808c9c8715cc2b780a3062139062b9856f01360c4271fc057033e074a71ec42d01e938ee02b819f03a938e61a2830c9c6f14d4020804309a538d62a585851c6736bc2ae4e31802600940e04e2f808636ea716c5850b771af42dd86af8d5e15e2715c0b300d138a61f583cc9c4f15cc2b88e2580ea05626d8c54b1b61388e2b9856f0a0e1866053830c8b7316e430c4e21857e186c2dd869d0abd3826704861a9c3f06a40d585408b6f109433085610b6e1a9a70ec10b0545386e2a6855c9c33152c7064e039c06186a70bc69f0c0f1acc30345b58d4216d431583169c2b0fac28d4e13834a009a313c5bb0c4d38462a985869c1f05cc18c46118d7e1842706c5670b0d382e35e8e098d7e18126e9c2770c1315e46e986089c0f09740e582808d331a642954e058802146a32ec6a30cb917862db85e08ccb1afc3324e038d7e1a72700c0b904b137fe2da8615050537f62b982d505ae09b40fb4dfb8d4618226fcc257015137de0d781f69beb0dc41e64df3895a19de35086a30ced37c62a982ed050137be007802306f137b60d181a11bc137ae03b81a103ed37a617c82d49bcf014c6f2c0b500d101be029806e9b870d4c6e14de380f20f7c1a983a885b315cc16f82d89bc315cc16c4ddf8ade16746eec2e10b01376e04e80a70319376631f85dd8d2217726ebc05907be0e126eac0a1014a009a6e9c6a30d6906960d181a50a81374603c8a571b9f0f841d44dcd827e11426e5c3e901513726059815d024e063209dc0b300a604ec034406b8166014c09e806a8cdb04cc22841958d5619b20c7c1950136063a6e3c053016a01b26e2c05300d9370e03c83df074112fe25f85809b83294c22c8a569b6f01e41a88db69b7f0f646dec059069e0e126ddc053016e01b26dcc053016e01aa6dbc3c507ae0e826d1c579062e1ac435986288b671ad42da86090d6216cc34f8da29b6b11dc2b5839309e6116c2bc86650d7e1aba276c56b09e60e4c2764db388e611726d8c55f0b0a36be34e8dad8d7e1af26d5c0d902a5158e2a185629b53150c6d3c54f0ac136962088413004d368e2b0852304e936862b6826505ce0af22aec5430ab9) (q (ReplayFast.packedGroup 6 0x9f41858a7104fe05be0b78b03005600bc5338abf0f5e3b0e1198ec29607261c54b80c70232018c561c5a70b7905be0b880fb130e05bc76a8b0915862c0c1c48e8a9dab0e2c745c43716092b0e4c38a97018e0464053809b01fe175c35585c70bd605dc252840507560f2c74a8a6695730f2c0474a71862615cc2b7898b04fa0c2c56582e705da29c2548c1470b5e179a538c56f0ae620f24c5c3130232261c04d8627151e28dc2eb86ab0b8e16f44c58ab7005e01840f08ac704b23a2c0ff807d14c5262e04d809f13160184014802b14c61ebc0468ac704363a9a4c5c3130136093456387af04b2298c0ff802b00f9189e3138987014e15bc1208507153d189e1198627023228dc2eb86ab0b7a262c5328a7100560774030498b823228dc2eb86ab0b7a029c2b7823915220184120802f0a0e262a548c1dd048214344c5cae51c822b0a313c119131628dc2eb86ab0b7a2a440ef81dd14e23a6c313823915712a4608c80a70ade01841198239048200bc55d8e9b1dad262e4c3823304722a4c74d8a90930f027c2b8857313163b544c34ed78a0e2b9276ac0a3013e15c42b9815700420752769c23b04622ba2768c23b15c5261e768898715893b464c581651d9f08ec5654ecd84862b92764c4a907e93abe05389958ade141a4c5c16502b23ab44ca898b03be0774538c23915752656764898b847e29c40b2815b1d5e2ab408c899500c125c62b8856f0ae6262c17589709d9704640814ec983ba08fc7644aa1954a39045504ec982ca3b1e55f8e4104722b6a538cec7038e29c2763c16502b23ab611f8a8094e3056c0b2827f1d5e2ab408c80610b7a1aac2eb8a70930f261c0fe4a7182ca056c55681191d5a29c4762c0c301fd3ab604f8eac9d872ba413f8a7e9d6315bc2b98eb09d83031c15c827f028e28dc733ce770bcd2aee2b98abb1cce2b5a147c28f0ac139060d08e408c6b1a6c31a4ebf834208aa75bc50d158d3a760658e9c8c8318943204e8b9d362b1411e8e8a9d3701cc2b9821703f13a2e2868ad49ceb011c10d81a10381399619a82b48f3b15c42b98e9b01fa01d43ce4e5980ee29b2720c57300ee084c0fd4e379d2205d2715c19f1cc938860638de582320aaa6d3ce8f0b9528de06380fc932715bc2b981650619261e01081568ccf150c33347c5849e0c6a3d4c2eb062d1e7606081568e6b1b0430ec6b30c390aae0ba80fd027739dc2f7412d85561f742be857b0e6a2a4c3ce87a9151604b452081df152a2a3c1468291152e0d0453a8119027504b63ce812d1d4629ba3d4c79d025a29bc3d48a4100a600fc71547a98fba0aac39a8a93152a261c11a8a968f3b04b4537813915291cd60968a6f0e6a014c01f80b5026e01a239aca4113263ae44c9812d146e0aac29c852d0ade15cc39a8a7505420aa419a8a8b02321f143d487c30f3a097c13b8ae78c1e18c43548666931b094c0e04735932604b4537873501961f745738a8f03ba2632573c2ab05222a5251dc6570c4a173a4cac5bd0d56175c0814993825a29bc54a8139056904ee2b7857302752636546804b01dd189e057822104b104b60968a95027e189a4c3c28d1cc22632313c987152a0aac09682a90aca15bc2b9880f1092224c41c825f05d6189a4c3ca8b055604b454a82a90fba15942b9880f109220e418a8e8b152e076c1468a8e8f5f01cc05782211cb10bd675e862a82771f143d482eb0f5d04b609682b5152904b615587dd152a264c520805302761e740968a8d05ea02d403842f580a615f42bd89868277264c5208053152a0aac3ee857d0af60bd40968a8d0276261e54981db151e0a341a080b300e104ee0298986825b264c5208a9501ba04b409d42f59326290454a85650ae61ea417a8a8f132a2a3474582e50275265602987dd03b62a4c4c3ce371bc90bd62b987a90ade1f1454a82ab051a0bd454b413b8afa15ec4c3813b1bce0d024c9c2ab152a28dc3ee856f0ae6264c3e287a90f3a1f0c4ca86b30d3e199a4cac25f0aca187417a82be9327045c08d8a7515160a4419a898d951e077c549498781ba14dc027842f12f3203c495c79501c221ca2afc55f0f4715e434f86b30d61186e30585f78d2617da155c8250556186c179856f11251dde04d80a31ce91cd62be857b0246047c19f45b78a86102423a85b68d4319dc25742ab8556186e2b988388ac315bc2b9832306150aae30d856f0ae60aac2b086a11d6225e41928a8b1c8215c44c3856f132a1cd42b98e93062229d40b68a9d0902263422687a300e23ada350c61b152a0594573461b8ac224ac51d85610ade26542b2825f057e186c35f869d1326199e2a5855e8b0f1acc33345618ac2154c13287dd0aca369c7108547057e186c30f86230d7e1a8c31886050c2a1b2413a828103ba1ddc2c386a105622bdc5268e411c6e01a2710c56112d6369e2a985650a86157c34f86b30c3a3aaa2b0c2650aca15bc51985430a9e3882096ca6f064a2a2c08a811b14ea2904020812c855715942b7857306260c2c51d856104ca0afc30d86230d7e18c434e86c90556369c2b2856f14663844350c56f146615c45108481089a28aa155c5730ade0c4c18582ab15ed15862b789950fba15cc189830b1476264c2a58ebf0c561a8c35085609d7f093418b4ebd8d461a8232dc6b30cb53aee2a3825f04ed3ae61918a948c4f) (ReplayFast.packedGroup 6 0x18f42518a8114ca29ac542899503a629da542ca6515022a145318aa0950b29ac532850b15a208cc5784a7789662c22535ca650c7a265470a4a6592ee00a431e8a8114d629dc5428aa1047a39642b8856f14ca128a542c511154529de53580290c7a2a6472c8a81132a2a8453b8a8494d718f454080290a1a2a845358a9e875301e41d44a9f8ade15cc11e82410c4e0c345628ad1064601dc05e8e43015129ae540863d0a1a2a8453b8a6b047a2a7a535c63d12ee15c42b78029094612941c58a6a953f0dec2b88573161e135403c83a9158a00940fe4a6b94d60e0253bc38b0c7a15c44bb856f0052128c252834d06fe29ae31c86ab0c9e0fd231ec9770af60f6c1f4851b005215bc2b98a8112ee0f94553897707d20f6c2bd851b005215bc2b98a8112ee0f6c31e8b09061a0c8c57e463d950225dc1f48aa1047a25dc1f483db0af618f428d4a63846e0904563463d950218f472c8a7715b518f654080290ade15cc535863d14c63a6c56d830d06462b62531ca8112ee0fa4550824114c529ae540897707d22a841f08a6a8c7b00ac1a683af00fe172c34d863d153d2ac602b80a8955f0e341f74a9980f215c41d4835100320e9454c80a9015e0f52540c23b04862a0254fc38b06fd2a064bb8a8115ca01dc5368a9e950315bc1f4850694ff08d411f8ac694cb12cc570497794fe2994585897714fe2c64540823715e52a06014856f0ae62a041864aa39612394c57e4a7f94fe25dc5518aad847a2a82553cb05061a0c8c57c4a9980f215c454c4aa3847629fa54cc3d7017a2a641d44a7f8ae229fc6f180290a5a15bc2b9853714ca2a8c72c8adb154b0c4414b8446954725dc5328aa1005215bc2b98627046e09041868ac706462b22550c5ab161929964bb8a6512ee2a7e1728626950f00ac0404a7f88b225dc58a8a8500ee29fa542c23d15bd29fe5368a6b84822b3a4bbca850a1626544bb8b13014229fc5858a6b15c615cc014856f061a25dc1188af315030c8c57f4a6b8ae629b40fe8ad303422b040ee8a6a94ff25dc0508a871da125de2b7850712ee1164296853707ce0f8c5408446931715cc03b81fd002e29fa4bbc23b08b215c44bb898b00f20f8c00c83a894ff15f42b9807703f207f405481a114fd2a6600c80a8951b08046d84a6b94d62a2611c8ae294d72c5c1c8823315e63a6c53583d1075e1f4a543ca6d047e2b4a542c3e313292a0e20080a895032c1c7498afa94ff02c41174a798ae601dc0fe80250ae20f8c1d4498b8a161164014857112ee01e41f183a5075200941a883d50ae608d405481fd015e2b5a4bbcadf00ee29b411f8ace805300a472c8eaf014e262c2d5823d12ee29de7298ad894df396456c4a69950e1164541498b931608ec11e89951619262e72c8adb132a262a533c98b161a08f456d4a659cb2262a530c11901fd26ee053809b013e15c41d2808f14d21164535499995322a7a4c5c23b1d99261e747865292ef00a44bb898715d23abc0e94987805239644bb823b15ad25de0148e591d5e074c4b8ced3115708d456d4029915600a40b48971047e08cc2868ae892e322ac0148169159608d475b48ab805205a4313c6270482090c565462795aa08fc586416f88b226ea014c02914f605bc1208a8882df00a44c38a7502de2a1c04f80a70ae215cc3138a7d03fa00941d48a8308b229ec0d08a7903ba15ec11f8233150229fc740851114ee2a1426084a9119d189e014823914f505be014816b14f605b4756402982de08fc0b780290c4e077c0ee89768c4f00a40b780fb0a7214b415388ab04822c342868ec2805303ec01489990c4e05bc4c38e811516262c4b849a984a639424c5c1df03ba262a4ccc16102da2ab24c5caa704722a824bbcec715d11a5e35986970a5522ae053809f0ae215cc119823904822ba456d8b0d03fa3a6c0128a670a220ea458483d1160e0ebc455497182de00a407d85711d0225c45578459046608e41208aa7154a2ad474d8a610a222ac41e883af118125c6053809f0ae215cc1d4802503fa08e4552462796163a0455942f185d620a20b7c02901f6261c2b885390a5a14dc5478aa31d0205841538acb15a60bc40b785710ade15cc4b882e705da26a2178c0291546058456980fb1d022b2c29c852d054e261c54780a7013e15c42b982f1158a07f40fc802507522b3c22c862704a608d456346278ae215bc2b9897713760bcc4cc42f181f600a45518e811d9d05be22c8e4b159d00a64c5816f00520bc4313827d0ac22b22313c98b02de00a47138de485e305bc4c58029014e15bc56385071d1900a608c82f1005217bc34d85c10bb6189c0e380608c4f046400080fe8053189c178816d023205ec53785d70d5616f40e38061005200ac018823315e612a404d809f14ca2bac55c8af094df0464561857b0ae615bc178827d061615f40b88627068a261c55e8a8d01fe03040618a6f00962c0e09c80ee9587189c08c8987055616f435585d7157a08cc5494abd818e03fa313c2f104fa04644c38561152a031c3138abd157f2b0c15546279c8208e456c42f1930e08cc7108a93152a0c8c31342ab83ba00bc030416f931604644c3816f05e20aac54b42f1847e05bc4c3898b02322a3c155c0c7055505be0b78acb130e2a3c08c82f114e3031c548416f84fe03ec0b7498b81f615bc2b983131316))) (q (q (ReplayFast.packedGroup 6 0x7ee03b81fa8b2f15bc2cb45958ade16522c8c56f0b210b562b982d48b1f15bc2c745938ade164a235c57108d511b62b8846c88df15c423744698ae211a21c2c0590709044602a811080e3014c038408f80e6023a046c0730119024e039809285b715cc16d42d78ae60b5a169c57305a528d603a8daa82a701d40a9415180ea05420abc07502ad11c62b8847080d30e44034499380ee264a50dc1231d3926ee0208dc6935302dc58049a3808601aa4ccc02914b122ae0148a568f3b00a452a463d8052294a2ffc02914a1176e0148a4e8baf00a452545c1805229222d5c029148d15960148a448ac300a4521452d805228fa22bc029147911162cd8580876738dc030434383fe070208fc15d00aa047c72b433b818a051a147c60b0d2617fa128c2e1044d04ee128813b02e9094613f8a3683a716f435585d714c1056632783f2826b058425a818c825b128c20a846e80db0d0c2bf833a80d30a5c29c852d00d205642e04069852e15bc2b98069061626a4036812d052e01a42b0857110fa0a5c2b78573062205b40e9406d852e01a42b08a9500d20a5c03685610ade15cc185857115b2094c41981ef0fe101b614b856f0ae60c440b6856103a501a614b85390a5a04d472182a3051e02d4036807713260044085806880db0a3c2b982970ade14b429c8135054605a41868e4305ca01b412883b30e0618f41e8847f025a15c42b2856f10fa224c433845704a61fdc27b8e7f11210ece096857103a621f2036c2971c8602d40364251852e14b429c8135054605a4721857104a2111428685ab09ce2b1456e84d50e0221ec31e839307a22192128c2971cc215ec1d98a8b153a094452f851107a22a6c26084a9075e218a1d9c3b3026a15c42b98ad903e620ca1dac0411bcd0ece22c8a8915a50a3e4c5813584fa0a5c17285710aca15bc2b98323061a027c0b6828f026a04b41d98e411d3639444c981ff0022268c4cc887d11262244433845908ae26ec1da8e7e876715cc14b856f06460c3404d80a30766176c036c03d00d9176e2b982970ade0c8c186809b04b215f411680410282379a1d9c27d026a0a5c2b9856f06460c340b680291b8215c443e4135851e0a5c2b9856f06460c340b6809b0146027c1d98e411d3639444c981ff0022268c4cc8069022604d43ce85d70bb61aac34d85c70bce07fc50d8a5f1156020a50dc0c7029226ec1c98082934700a45208dc1148a28f4063803500fa05242e385e38d56178a1d9c29713460a5c56282410765268e27383b38a1a29ca147c297051e29ec4d18029052e0a3c51f85730ade0c8c186816d14ea29a451a809f048e0b942b885651d36264c52e80111332210c43083b50766368a4d1c23914f926666dd83d0932b030c08a80fc932715cc0fe498b805229320eac05703a9234608280da852f234414b8a6711a125de0218db891a323444bb8aa092e30f6c28d48d192ee29fa455c02914820ebc6dd8a9a8c7b02f41ed80a885772054176882a84a3266409641d388b22bfa014c0291c8e094415d80290ade15cc188828d03a62a522e0c9931d620c8c15142bb8052391c2b98251005215bc18681d3151e08cc75c8a9284a3074c15d8251152d0aee54282bb052f396414b42bb950a29fa14bced3115509460148e4683f3398c2de41d3852e17040fc81d304a107e615d8231057607e42858ae100ee29b41198ad08b830aec14b897115310aee0fc82970c7a00a42b8856f0ae62bc451c8a63132a2bd40e98ac711a22bb42e083d913162b5c27389a51446234c15d81dd12b62884573827491a3074c5638af50afa15c42b984d51436268c46881dd157607ac27381ef15de244c726822a94c70a5c574899504862bd24cac29703f2142c5784603809a38f22e0c5711cf507e61f582970af6146c0fc80290ade15cc2e083110c0626541468a9e8c070a5c301899507ce29da2e0c1f9052e298c2e089719cb225c22e0c1f914c617040fc823514c70a5c301caed07ce26520fcc3eb052e15ec28d81f9132917061198aca83f30fac14b857b0a360fa40fc837b005214b42b785730a6e2a9414b8ed303f2396453741f987d60a5c2bd81f90a3509463138a6314e507e614b81f903d63a9c11c8ac683f315cc014856f15320c3418983e301420e2c14b8aa303fa07e40d081ff154e08cc55b802f03c201942e0869b0c060942553c297158e2bbc55d834d005e077403286398b7a1aac31c837e95473a9456b4a99852e2a64550cacb04662ba254cc29714fd29be14b88ab91562b5a14bca85052e29bc4ca8e78950b2a14533ce590a1a299a14bca851cb22a647298297153e39cc2d54a9f87ce2be214bca99052e16ac11e8a6f950a394c53742978a6e2a6454280290ade15cc18882970a5a0dec1f4844695332a1472c8a6715322a7c11d8af6953f2a1472c8ad915330f9c1f48a8500ae14b429b81d90522111a542c50d12ee16ac2b980290ade0c34191824115911926356864894d701dc05443a580f20e92532c255015125de28686268c7b29ac532857112ee15bc014863d094612cc21b8b109503175c3558e5e94d72a0431e897714ca29ac4ca8aa11cb210dc11e8adc94d70fac4bb80290af62a14535851b0ade14e42968573061a0c44191843b05452a1631e899494ef08cc5664a6b94ca25dc5408e8a94cb25dc2b8856f0052) (ReplayFast.packedGroup 6 0x8aa687c25d04ed1b8637086ea9a0b37ec51e4c1d8c1228f2370c7251a1e1b845874c0f8d3e181c51e46e1863a0cbc0ff800d003a07040eb807300ee1ba437086e7036e303c68282b9183a080c6894ec780f201cc1fe83d09d8701e403a848b08d9343e04f856f06220a5a586c4790a861a542d8866116191d6e27a875a9a0b343c647827f1a093ae62048424999701e403a8eb89993109413b86638c1e198a607c07300ee01d46078cc90406332a75cc40f08dd3ade006801d03813aae2ce85928e4b1c943834af795ee13aa238c07900ea105424c84709d2715b474947258dd21bac04f801b02221c94755844b1d6d1c9621d84410dd603ec2d087250dd23ac417282f30b261c22392c26504be1c92755ceab0df13ac62a78eb09d6f03ec2a782650a8615b437b86ed081211d417382830c26187434b864b1b42138c3814dff9bfe1b0a75ac54f04ca3ac61418eaf8aba16e43544ead89021172755c07900ea3a9e20a846e9d4b09dc74ec60f1d390d1617082530689375e6eb84229d3b1aa42ae4e9b834e0752749c4f503de1abc74482bc9d2315ec746c1ad035e1502745c541035e3782743c1970b493a0658283a89cff059416781509cf715442c24e798172057c0544e738172399e0b080a89cbf084c0d081fa9cb333dc6b48d7702be0ca418446bd8d7a1a725fac3af075a2fd272bc7a31b512b86570837e9ca70f9c2c74c5b846608dc62d4e4d86ae0e12725c02b075e01fa723c4590729390e06381469c8319e434a4c438186031c5f24a9181862a4261fcc43086e30fa71ec2cf03f538de1728e3583d60b4a713c44906f1388605780909c2b37ec3154e1185ee37de13382d29bd3072c69f40f9819a0542079c0f9001e03ca6f3c35f0845379602483c906a20de26ebc6610d29374612e82ed062e37c40ed82749b8f120423984ae9b83103c2174dbb86e210ba6dcc10b1b67156c2234dab8ab60a8258cc25d05da0a0a58bc6010d0a13ba58ac37109a52c4e23f846a96231984353855c961f16842c04b0d9d7a1094290855c96132c2413b4b0b8992131c0134b098a461572583c40f08d12c1620a846a95ff0b7c2c0445f88ea117a57ec2f506312bee163858095f3155c2c94af78d0a180257ac5790a3a1572161c25f05852bce2ae8ebd0d112bc63348ebd0ab9117e204845e8b2f155c2cb4aef80e602b40544aed801e0702544c175151201f2575c049011d2ba61d28e8707512b9e2e4863a95cb00cc03e899515c738e42e34ae183f2018a56fc03d011d2b7600a815295b7125c56cc41508d128d60b180d302a1118e2318a3495af01f4544817695ab02d4569c0431b892b460918110959f09fc07e4acd882a121c2344acb82b60542563c03707760202562c5bd00c92b0e0ae832903252b0605c818a9577088c2c0435586ae0d542a0433986720ccc2c04ab987b20e1255bc5050b1d2ad6204845a95670cbc2c04aa78aae166c2478592954b00ac1c683bb1547018c6d3807e9543171454fc65707e92a760b58110953714542c04a9988e616c228cc5190b012a5e1878a9584ce3782549c1770be20022547c34906fd2a2e0bb807f151317242f6429b85360a542a04a858baa172a53fce9102ed29f612f82bc94f7074c0304a77877601fa53ac27d061129ce2e885eb01ca05d413a86070c520c5a537c5dd001129b61ec840494d3144c2c04a67844a1602193c3270b01298e2c6850694bf09f41564a5d869e0de252cc0ff1cce05222d3c0e70b4e174252bc0170381295615b814694a73a3c0324a5187ce36f2527c1ff011929362ab858e949705a4524c0cb0221291e02380ad044a0232522ce7714c1290e06385cb0b8e173473b85e30be203f40a3817504fa0adc18983088b5f16bc2e546bf8176063235dc0611caa28da35cc59b0aae123c2c746b788ee192a35ac03f0bc91ace05d84048d6302c404646ad8ab60a9a152c55b053d0a7614e8533054916ee2b385ba8d570d4c6eb46a38ada3aaa34dc04b03811a662b38e348d27159c70846918ae637a2347c5711ba113c62b484f089df15a427744eb8ad213aa274c56909d1116e2b5845a84f3151c13c42778a8e09da13dc54704f510a62a28428884f151421344258a8a109213ac54704e9160e2b38582857b15b415e445f8ad6117a22ec56b08b91a2e2b58db2858715b416142c18ada0b0215fc56d057d108e2a284228b0b159c2c245898ace162233dc6a30d31185635186148c971acc34746478d66192a2fdc6b30bf516b634d85ac8bab1a6c2ea45a58d561692318c6ab0c8d091631882448c5f18c431746238c62188a307c6310c1d17e631885f88cf319ec33c466b8cf619aa330c67b0cc1191633d86448d0b1a4c34546838d261a0a326c6930c99190e34986428a571afc295467f8d7e1a12339c6bf0cfd189631286728caf189432b46378c4a18da338c6910ce117c634885f08b531ab42d446338d5a18ca2fac6ad0be915e635d85788d2b1ae42bc468f8d6215e2300c6b70af116c635a85788a571a5429544f98d1e13e2122c601048900262d880088b5b16b400445a98b5200222d2c5a50011290617c81fc947f02ac01e85e4947b151c75a4a3980ee37da1d0c079074102560398094812301cc04843a380f20e8a1d3c079074d075e02b81d683b3015c0ec41fd80ee07f20fbc07703ed)) (q (ReplayFast.packedGroup 6 0x1da602c80571a8619961198d6886fb014c02c8bbd00aa32cc08b80571a86073e15584d11a3900161be838d0012016402a80050226199479281cf1976046467f4665800a044c1be80090146026402a8665031a071a332c11b023230fa0e3c05900aa322408b8c48800b0df400483ed0cca1b44002838d00b2015c02a800b002e2cf465d8d51027e030c67f8a610bb217742e485c305563a0c6928d6b038207fc1108a87186d0016455809900b2015c02a84cb09a204fc0028ca11ab6339c62b8439086200b4061854114c217642ee85c90b86018469e81c7055209640ff8515150e2aec61241c7802a005c13882ad066e3b7a002c4d10996016402a8015002e001461f8cc3192a10e421882ab0a8216f42f1823f19720a1c13882b7059a0cec640400580b21da40ff8005055634a4628843908623a0c2a08d170ee60a1c19182ac800b01642de85bf1c7217d407f8103000200140618c51038e06ea3b4c09900b21da42de82ab18a23a0c68b825906461dce11f8d228ed3016400b8e3901fe040c06180c704fe311463782391c7a3172368c3ed0da21144386c40d1b751bfe2a585828ccb04e43654659844609621bec0530012016402b8b99048208cc5ed850d1761073e09c842d08a100261c580090a1214540e7805700a60df20e7c1cf09aa1bfa0e7c053039d16361758e1886fb2e8411b8b90839f08cc5db4009870e0e2c1f680a50146014c0048bbb17a60df42c684a300a6015c0e78b968b1b0054005840f160610ba255c015001603ba1bec053070e01541c58b5708a23734089813916ee2cf406180ff0bb219241be84531de62da42328bcf08bb0d341ca437d80a6015c5cb80a50146128c0e7c23f178a09042c68bd480130e2c02b80531e6a3ce41c58b450aae114408984cb1156015c0298dcd02722d7c21884990a82073c0048b35047e2cec120858d168d073e02b805316de08fc5ba82410b1a2df2004c4d1070e0e2c02b805500a612ac0048b4f048208cc5b0850d16a503a60518adc8013015c02980c301fe177c320870d06fa073c5bf8039018603fc73b85ef0bb2174c73585dd04b6028c02b8053002a00240cc8b8f01d211747798b6505a23892074c0390e2206d4074445d8812108c32c86651d12117419d817505d20af20e7c0c301fe17740e7470d8ebe1dcc1c18563069a1a743328ab50ed1073e11f805306fa07440e481cf00121c3401c8287170d2d7e02b80530b1e2e7c286823317692d1622881131156015c02a80531e7a2f045cf8b5f02722d1406180ff0bb239ac2c08b6d047e2f2a5b6c0a300a60c7418682b7058e0cec5b64f3d899622ac21884390a82160479b80a50146128c218845100ae01540298dcd02723cf413e826705523cfc6f2850705c607fc7a08b23166a2dbc5728b4e9e8301540298f4104822d827a0c24116fa2d1c5728b309e7f028c00a815108dd3cf600a801704e20b7415648ab814a028c029856f0ae2128c4554f3987da3ce279dc69f0c0e09d2768ced10ac53ce61b886f09e6f015c0298f359e6a2e4a542c07f150a039a79ac24104662f0c2868baa9e673cc45de4b3d80b22cf41c5838d18e12cf602c8053167e0e1c59e4f2b80aa014c7954f3187160e346bd4ae795ce01fa797c0e1085134f602c805700a62e6468481e11a75342e02b8053173a342c0f08d3c8e171c2c07087109e5730f47958b3900aa014c796c11516a93cae02a8c3d00a62dca61ecf2b0232046c61e4f2b988e045c6434f29802a002c07a4f27822e32d2792c0a301320632791c3171e4318bc3644c418232046c6204f1f85f23c7616e83408dcb1b943654f1b8cc63aea78cc05700a62e4c69b81e11a0d3c5e0ef81dd1a213c560ef86ce9e2701540298cb5177e046467d4f1180b2014c5de81df1ad1000e2e1863f07160dfc00180629e1f07f40fb8f0d84ce3c2e16f82d494a70fbc52986529e13010c0374f079baa0e121f3c3e707092ade2cc8ab69e0b02745314f0386a20e82780c0b9065212d625a81909dff03140a44efd8ab2164277dc0ad01193be620b835b0a813bde067801101dd3bd61ce8ada9de7031c08a8a589de302ac6e24eef86ee012c2694eed82e63bae57e85629dd30f8c1ad83a29dcf1a142744ee595d20f42771c67f0c09384616e8e108dcb1b9407086f49dc3015c0ea801d01513b7e2b982dd0b013b762068edb8ab615026eec5a31bb93b660858ed78ab63b52664c5210a463322755c55905fa3aaa76ac41508d21aac2234ed388e6120422d4ec3809202526c0cd8117860e246c44c1d8a8e307272bcb931a820e246a144e79a6235142738d4a9853344c1034c078ad21cfa103c2070dd51b8e1728590840f081c38346e1841230a2276c4ed18160eb460344ed875e0ec465f420d9c8212ba103c6e90dc6081c2768ccb0dfa1be4106854f0a8615b476386f308ee157a276c6e3040e1bf437b85a109da3b1c37944ed841a09942a1856d08fa1abc33f870303de3a4c17282f30e123b0c37c84091b6a13b423f84fb0b29081e37186e9040e332c37c84730a8615b472b820d89ea1c0a103c6e10dd2153c2a1856d00e601dc37b84790dce157434f86070c9628f4106820718511d6e27b875a9da31a7c3038eba8dc31b84768472189e61c82768cd130dc53b3e27d85909d9b01cc03b822a9a270b84039807704a6) (ReplayFast.packedGroup 6 0x340a0bac00902760cd402c80551912030c06e81c700ae339c74185bd0b7e17d42e985c9005a039c20f81751a06175467f836506c601fc5e98c1719d639d47438cda8bab016400c800b06f20eac1e5807f182d05d602b805919ce077c04c801900160fac1c68c3709a20de466d83ab032e01fc0dd8a4f182d04ee0ba813b066a002408d805900ae01542ea8d59198235c4365c0c315c9175619a8009023600b402c8057071a00140bb85ef1d1e01845e685d51d0613446a845d580b213446b54005894a001209dc24702ea0cd4004811b01ba016402b805500a61b2c0a18b2b16f235646608cd30baa390c15b8a4306260c8c09d8d949487015402c8cc1023600b40e9805500b2330402b8d59014602641558d2704b2088472f81ff1876359403e8ec1148636522eac0c3023600b42f385e31d1e175473b82ab01ca2b3c4ca825d14e52de619a800902362de2595c3350012046c5958b79970e29d2595c01500b2015c6ac823f0472365473f8d6483a7030c0e94ae583a63a0a53ac0050df509fe0518099002a002c62d808c82eb05d413f465980fe369c741427f80b2014c2ff8a6882eb029404c8ba5080a0eac19a8009023600b4051805900ae015400580170cb22cac28b827f1942309469d807f18ca05d42e58313062a39dc0e08d4d132a0b7c53a427f8a2e016402a8bd704fe077c0ee8c2d195a2de40ff82e114bf297c5724bd7823600b402c80610b7e172403f82331859291603f8a450b952de602c80530bfe295c5ac8d168dbf030c5304659866a002408d802d16f2170c2f881750626196436f857f00b2014c2ff8b651799196604c8658979b317402c8d3d03ba345a5bcc57f00b2014c2ff809900c209fc5b28b79066e19625bccc5d00b22de25d2c3350012046c5c3c44d0d952cae19a8009023600b42f78e8f00c217b42e4805900a617fc595807d03fe09fc5ac8a5718ba2de669e82ab1a2d295e0058a5696b3026419b82589657016402b8c251d06145c616433580b2014c0048055177a2d64061833516f2045407f8e770bde2cac252805300b201545ac811502ed2a0654080fe9657014c02c805516b200245de833516f2030c08a80ff1cee17bc2ec8b2b17b205dc002c4a900092cae0298059014a02642028b87006600ec59583cb17992e1e1d585c900a6016402a8b590186015c5cc807f16560f2c5e683c7170e2f5c5d2834b17a52e1e04c800b011a015c02c80531732085c5c34bd3833a16a25e5c03300fd0cd609f805700b2014c5cc80a30132062c19a8b8784662ec25bec03301cd2dde0518015058e05425b2c00b002e299c0e04a8580662a12388c53b085d10a627a855e801310a4004871116ca2e1a5a3c45116871034217471188523cda004c429001201640298711177a2eec1c38bbe8e2300242148b650e212cf602c805316ee2dec1c38b7896770e1c5ce4abb965e0e1c594477380aa014c5ab838716b91c460298b3d168510a659d8abb08520164388850b0ee63622388cb650e212cee55d838d085201646c28b6518f12b7610480809577016400484291af62d94638442987160e24004805900ae10a43b48d410a2e08cc6b3442980120e241c58abb027210a255dc00907120e2c255842995ba31d2004c009002a002c5e5842916752ace04c833704b222ae28a8aba866f0cdc559442988520e2c5a347178d52158a214c4290e211c56198818a8e23015c02c8c5704660904630850d18f510a65e9800883a307bc6d0413380b2015429d852f088d002600481330a2e2df2099c133001207441af84d11156145c1be87110e2e1c542b18479085122ae2268f28826704cc00441d1801210b4099c0571155002602c8053001210b4081cb3918d20e2c635400980a6015c02a8bdb001231ac5df8cb51a8e13440998d1f1e2633ec01781dd00c216f47318e390206298400381d1070500265ed80530716002459c4bdb80b20024634413382662f6a63fc53f18df14cc2234c6d9cba0a5a632cc5d00b2015c6848c25005e318e1048a871b4e018262ec24703be34f235ec6bd0ccd316e16f815098b30264005808e951b2a342e04c5180d218f2624cbdd07622cba622c4751d7130fe74e8eba986f33fc1c58d0097b710b47944bd3885a04e47944bcb885a04e40784bc183ba347a5dbc69f0c0e343a214c69f0cb610a25dac1d305552d1e0298057166a09041198b470a1a2cda5cfc55d0a561a725c3c05300ae145c2858c5b166d2df602b805317262dd61198baa8c8b158c1c786450d4d2db628a8581065e0ad25b4c05300ae08cc5ce4b65827212aa5b0c2e1161d2d7e2d08ede968b181c13d4b3b95ba015c62c8b3b18c614341208c7e9677015c1198c5895bb142c28b8adc960704fc7924add80ae2b7462d8c5295bb09041198c6491573154285824118d91dce02c8057071209046a147699b0a1b461c48d7e86fb3c5c78c427f80b2015c6a185171e21002600a800b01ed0016455805900ae01540298015002e00240028bbd1a8632cc6c38f3106fa31a421684510cda044c21c843119ee132c26885411a3a0aac2de8e3914c2040c063827d04fe333c13882cd1aed0df600280590012014c5de8f311b0e015465980571a86028c06e811701860df42de8e39159e35dc3b486d11e02050a368c00900a601640028bbd00aa32cc08b80dd0da1)))) (q (q (ReplayFast.packedGroup 6 0x74c07e827f033a04fc02b8053039a2dbc002805300ae04fc5b781130cc90736226813b0012073c0e980fd04fe0674522813f0226030c0e6800501fe1dbc73b823f0bde08cc0bd821d8b6a158a0e6c053163e2acc527419d827e044c061805700a60064005821d006616bc5ee8b9d16f60d340ce83ab06f2107c07385d11c7216940e689948b5f08740898769075606721a1ce410961087602b80530686290c591851704390d0e5228053165e2da45598bb284ff03f400c800b04fe112c1bc427f81fa044c00480c307560f2413f85af03a6015c0298b230a1a0904598427f81fa0f241d581d300ae014c13f86de858b11940a9427f822600240cec0c30b5d03f60e981cf02260024061813b014a02640298343058a067413f840507560f1c07e8b290b5f16bc5e540fd8692029404c8405078e015c02980fd0dbf2c8c10ec233164d03f60528099080a0eac02b805301fa2e4411b821c84ff044c09f8a5f094a113c540834900761bc41d583c700ae014c13f8b9101fa2c9a13fc05700a62a2c1198b22843b142c5d0419d83a60d0c0ce805700a608745d6823f1721087602b8053046608d45ca419d8276074c08980090186015c0298017033a2e6c5e7834900761b7c73585c90b522f4c0cb8ba71712087471e81fb16d60adc721421d83fe086c03e8b2c833b073c522813b03a60b141a1813f0226002406180a300a60d34539857f063a29ec13f8a8100762aec184827d16ca06742ec8995146e2d8a0cec05700a616a410e8abf033a06645bf4abf80ae014c5c781971701087600b821d03ed2aee04c800b05be0232540c05700a62a0253dc0a50132015c02983d3080a113c53d8a81972e08cc5d74a7b87a61bc237ac1c109a51bc637a83650de129ce0e78a4514d20b1252fc05300ae2dbc527c23316e1291605186cb9d3e0a5a25cc4b90b010b1609d81d302260024365805317a200ec1a482c501861b7c2e485d317a616a45d481971716039c1b2807f1cea2aea36fc5d901fd1b2e0e981cf027e2cf40898009000a19921a1c13b00a6074c28b850d06862f841c38bd4868704ec0e9851704820b1602b805316762e5a0e9c1cf027e04ec1c481d3058a0d0c52186cb0a2e33ba365c057148608cc6724343858a074c09d8389001200b40e7813f0226015c1a18ce5182613443b48cd50756145c67081e118c50d0e0e98517058a074c0e7813b00120d0c3b483c5075604fc08986cb0dbd1da605280990032002c202844f06f11b7e0618abf09a2335a365c02d01863a0c2de86cb183213441a68e8718211b2e7418a4f0b7d0d0e162813b0712073c09f823319dd0b160e9813b0712002408982c50d961da41a185171486142c1208d6e86871b2c1c480c30dbe145c6158343157e345236fc0a5013210141d586cb005a1b7c2ec85dd0b92170c03f82ab0a2e134460d476982261294332c0c315010b160e9813b071200240e7844d0cca029404c8405075600b401480c300ae142c28b8a69058a291461042c580ae005c11a82370462353c69a82c503f919960528099080a00a402b83cb0a162acc6ab82371a71074e09d838b071200240168029039e04fc08980570baa19943b48d5503a6018455984d11a151da61c586cb0ed2074c01482ab156634623b4c389071600a406184d115662b946b6466587120e2c332834309a230e21a1c02d0016005c36f85d90b920d0c03e4665818619941c58057184e2ed460f4665871600b401480c30ed229ec3328d0a8ed30e2c01480c3157e074c7418d190ccb2a6c1978b5903fe297a2eac3890716030c02c8057186e33a42688abf19b90df62cc8580839f002406e81cf1e56044c029813b00aa17545aa838b06fa3c9a2eac1cf001203747958113014602640c58053039e002408b898b01ba3cac02b8b9306722dd21bec4bb1e490cd6227818a839f014c0e780571e6903f601980c300fe172c73b85ad039a03f20e7c13b0716016402b81cf066a1da46a382ab0ba90cd600481cf02760e2402b83351a823a0c28b8d66866b002401681cf00c2145c268837c839f16fc0e783350cca002409d838b00aa32d406185d30b9200b400c800b14e60de462c841f16fa30d2539c3ab079201fc61a4665801204ec1c58055196a030c02b8d470b7a00b46c5834d1d0e17562688d1e866b015419a850b0a2e32dc11b8ca8866b00242de8e391d89073e09d8389071635fc02c80530a16145c6c082371acd04ee02c83350baa04ec7988a731b0904ee004805500b217546598335022e015c6a1813b0b7a073a09dc5d5066a002402a80591966045c061813b0cca2b3c17284bd02e2014c2ff8e390bc603f413e8b2b1cb20adc2c08b771c86333a595c05900ae08cc6a146658baa016402b8d430cca175409d8acf014602641948190959f016402b8d43047e35da539c50b0a2e362411b8d68949f00b42e4807e9487026400583cb011d1c56104807c8bab04ec0518099027e063402c813b027e014c2ff80a301320d8625e81c78e2a16020bac0a3013204fc25d818c82770cd40048059027633dc0ba8cf1038e016402985ff1565071e02c80551912030c02b8ce701ba071c01680190016305c2ea85cb00fa01fc0ff83ab14ae336c15581970b7e16a42e9836101ce33fc20f83788bab016402b8ce701ba071c74782ab19b6134428b8cff071a) (q (ReplayFast.packedGroup 6 0x1a7c2b14b658c9616c434f8dfb16112d8e77c83a896bb05147854b5b8d1237ec13d4b4583960a12595c0e10f312a2e2628a8a946f005451b8b2a8edf2d1434f466990fa102476986691d7a1dba5acc4091da52bc62048ed30a962bc25abc557156d2d4e20c8540946f0f8c1cd83f9014e029451b8a9b8ae60b7c54d4a3785be2c7c0fa8de300f2146c2cc8a3707aa086c045802709a614ec2978b5316ab2d3c1874b5384de3c2c069844696a3212c4268b4d108d2d3e20c810d1b652d3627e8698969703843c34b498a76043406d4b3d821a106406d4a37879228da597c4d304362cba59dc57306f92cc62868596965700541d4835105be15cc5958b2f94d20f52595c01507520d441ad821b09a52c8e2cf84c0963f15cc5b04b1d87f20f8c13f4b17809608ba33bc6770ac5005600a8b049607146c57ec2150b012b9626284fd09e12b760d084d295a32edc6d446c58d8a1612567cafd1b512b0e0df84d2957f150c2a289549577056c0544ab384a609fa53dc4fd12bd1e4634f8666826703843c84015826629ec00a4a8b8ad22c5a540c54b09fa131457984f094f7144c53d4729800a1ca253dc3d5149f15fc28a8a3789a208ba3a7c0270ddf00143774219800a1d3a00aca37149e00541e2857114ea14bc2c0821909a529d651a8ed494e705cc3c04a5f9d1a07f252bc1a703f9293e04d81fd0042054200ac39d0ae2160410a8014948b033407b401580f2005457c8a438a0e146a51bc57115fd04ce1cf83c9011604ca4cac14d0151005673f8165002a02a2099c21b09a606bc29780790266009c0698ed48ee71c2c30f476f8cce22423b4c4250a5209da3b1c5670ebf152c2af47318f46158a396c163088d1c862b3856912d91c2e75e86668ac314f42b046f181722b0a36fc03515b906760b3819c858b059c16240fd815e03f21a2c5a106891a4617686928d1f0b74348402980521a3a36dc5710ae605540b282968bab16742ea46d989ee1c8236bc56d180d1b5601e8ef088c7059c2314659811e012432c46d386a210ba367c46b0a7e378232cc013008a37041d346458ace18022fac53305a5178e133829e8bab0bf477e45a7804215cc16d8e1f082a054a2b0c2d505b60b7c51c452d8162024a26bc499160912f602580f6878311d423e8860872b02ac56f4361881e11aa155c16701f107362a581cc84ff168428d41cf86960eb41ca41c786220c3c16e8de08377069c0fb419d87c211942514197802603ba0bdc0cb05162b420bac169061d051e29785350a7604ee70f81d481fb085c074c049011902661a48ac70b9639f41bf40538086179200bc18d1bba062a005c0b500e1002623d83c0800b001409d805700aa014c004835f0712065c3b94009839e002c581805500a6001409d8009014a026402b801701fa2d3c5a58b5714ea2d742028a4307560f1458e8b5b00660d3403f85c70bc618c41ca845301d22d24062814704720adc0fe8b5081fb2c0c02a80530a5a037402b802d071605d407e8ca309a2325c6458c41055616fc2e4817b195e2acc5ac8c0b03fe01f20bdc05500ae08cc651417580aa015c0ba817b0376015452180a5013210141d580570a2e1344285819d038e07740f08c9a838f046c016805700aa01842df85c900fe30041208c0c833b046c016805700aa2ffc6468659192105ee02a8057038d002e00281cf027600240bd819d0976015402b800b0377320c28b82331909002e1c4805700aa002c0dd81c7993e145c1198caa8377015402b8a431802145c1198c048017046c01684a500aa014c2968057151605dc56b83ab0bde07fc747806116b2295c00581df03c23232005c38900aa00640058e2719550676002817b00a6015402b8197969e145c1198b5282f700140bd805500a604ec07e819709a22d320cbc055000a014c0bd81cf0a5a00242268b6d16a6015c5a781db0d9e1124385417b8276001407e805500a614b40e7800901ba015c00c800b002e00b41c58ca302f6322c620819d089e0de426883ab192e07740cb82ab0b7e17242fa807f0376302c0ff8ab3195e08040fb8ca6833b001409d80550716014c29681cf033a2db4657419d800a015409d838b00ae3c54651417b897a015409f80530a5a071a07ec0550ee60e241c58cbe800b002407e8005033a03745a3400581fa00241af800504fe045436d864501fa002413f8115018600b42d384a504fe00240e780fd022a030c07f8e770bde05ec18982b484ff03f42ea83611e4a1124002835f0012045c1c786430d4a015c0e7817500a62e7409d827f09ae15743b180e10e610d860e785610baa00141af80fd0012028c04c86db0db215342ae86a50c860e3c01683610dbd1756002835f01fa04ec004801900161b5c36d86d90a9a157434f86a50cb6190c1c7802d0dbe112471385d50da60f1456686d50dcb11d420484228dbf030c2d3c451083e169a36bc05700a6045c5b78b7b0a2e293a2b0c05318da158213fc75f01c21cb20e6ce330b05001607e80090032002c0e68115000a1b5c13f8e268b5f00cc545427f81fa00241b886e4838f028c04c81c6839b04ec07e8009039e1b942248f2500a615840e641d38b420ad20e6c38b00ae014c7928b6f16da293a0cec4490dc903f6004813b039e074c13f80fd033a073403d83eb0896006400583d106f1073609d8009039e) (ReplayFast.packedGroup 6 0x31be1fe859f18e22c8a214c80b08f2002440885450a961f8c214880e92df25944b7847918dd31c66388b05089a05340c54c718172290a637c7210a8a239c4b684f50b623af470d896898db1f143ef4c658a8a375a631c67f18312e965d28da898c311e44054c5d8376178a62dc3fd098124fe4b784fd12cd24ee49d893e98b339c44734b3b8a9610a23afc0090ebe166459d8c578dea315a600cee70c152cee16e8b3a8ebf00243af8c0110be11ec62c886e9803300462cc59f0dea3b7c62bcc1307451d7e004875f10ee159c403854710e61fbc27a83910c021a14620cc1910e1309612383eb0ed313ec28d475f801215143b4886711261fdc27b85670ebe22423b4c009184a15141c885690ed230e64348949912a22342798c1a8ed315a44a484f50ed230de2a2888f185b15342af4c2b90d6306443249498ad21fb44a487fa984f097413a4c258a8a0e4439088051026203c2798c1b101930862b4890113f627cc60fc4f5183718043428c188deb009400986f4982702746094c19898a13f427448db89ea13cc46d4c1785ba099c17b82d4982709645ed46f586b60d4437a4c1186f2134a02ccaf309d1002602c80089817300442f847b10dd300623e847910c52f76023808e801300245ee885f08f62e844374bdd88fa11e45d088628013002400a887310ea15a4403885f10e22d1627989d98a9a2f324a4c4f30ed3152c5e64467848e089a004ca810012119c5d0888488cf002400a8ba10ad21514443888908ce218a396ccc90ed116e62b4854512c625944a4846789e61d7a004c2df002a2764600839108ce203c448889310ce21243ee854b0aba1a7c34e86a90c0e184431780091ba22092004c8910a961574354862f0d3e196c3238607094a0b7c13382d305ca0c5c123800888cf0b7c4ec80151802119c5db85b9109a212c40087cf0a96157434e8dad0c222f7440b825d0e5a0c3c1698533088e03ec5a28846980316841298bdb044e08ac023808f0162141c55944678a7e119c16c4bdd9096152c16f826705a60b942c28b0d89fa211a2dcc5690a8a2c344088869112a1f7c27985790c5e183c2dc8bdd1ba2209a5eec2df04ce0b64169846705ca0c640b98db302161e5a586c56918022f745e68b0d0a96153c5958829021610546d94bdd89e621ac2a5855d0d3a36b45ee881b180f14045ae4bdd89e621ac2a5855d0d3a36b416f839104ce0b4c172858509c22f72600c8130a96157434e8dad180e1ff46008b5c980f0b7c13382d305ca1614600c4fd101924ee27e893a9517151439849d993b22a062cc8afe93b3005460081eb10e60e44603854713b227745458a0a93b3151c1c889d9151621c24ecc39113be2a044ec4c07957e25145458952980330044488aff002a30044078ba105be0e4444988670a96157434f86070c8e196c28a8009910a21641b283ed0012108c03d8529045e06cc13a4c01802a302c1c881eb0a8a30046034c0d97b60e8a600c1eb07223002605c1eb07222f744344c0795162232600c4f30ad21514600875f111d30062a28a8a97bb21ac540886497b70f5c1f1851a97b310740a7846a8d1f14cc3474bd787ae0e8a5eac3030ab2164a5e9c5470ec52f362a3855e951713cc5454bb786a60f7c1d14bb589fa39ea5d3c3e30a0d2a5e0a98a968beb17d42c9472d976a1cb25aac26706020b4a00ac05916aa029c1d4835905be00546f18ba7176b05940b48c6f1bc12e9e16f80a707520d646f1872d85a60b5c299872c96ab0b7c00a8ba716aa0b5c6f0826715fe16641874bad88121c2a5aac57305be005402c8ba71bc6054c13782d306fa2d525d3c2df0ae61684129822714ce08aa367c16502a5016600a807905be0e7c1ce86cf029e05345cd8aff0b3e15cc5b0859900b20b4c2288ed9061d2e6e5328b9b037a089a02cc2df0d9e016402a846718dd2e9612e8f3a9743167c57f4b9b94ca009c045822a972b142c2c74aff8ae62bfa5bec56f16f906be0d781fc972314541174b8f8ede15725c5ce170ac52e1e2b38342965f07d403c874316060dcc6d28b2e8da701e401380ef0da52cbe3a18b1f965e07d458f857305be16042cc837316f32c0c6f1844b170e2de21b9c01306e6022c5c4c3a907f20f525bcc0ef16f12e1e6f1802304de2d3c1d48f0b16ff029c1874b7980f210bc1a8802704de036c5a781751e152cbe0fa8743160601e45bc8da5165d2df62ab8540965f1d0c5bc8b0303ea0b7c2b9807906e210bc066802706b62cba5bdc44b01dd2de6007801316ef054c05383a88e87103c235874303fa06840d78b1495f3166457c4b7585ce2b3a3a1c39d073e01e43778994800b00143a14b1785da2b3a3a8c0050ea126560a781f505be103c4ca802701120dcc1ea842f017a2c5a5b8c0e104ed2c0e00c8b0296bb154c1768584960702941d44a4f86b60ea251bc59d0b1d1c2e2b484c50a9a2e7a362ce0914f9189e1f186c4802b28dc00a870b14ae07f401281af03420ea426980a707f20f8c1e48a4f0a3608541298581061a189a385c1fd0b3215bc01283a907f20f8c58146c583fa00941d446c38e161b0a346ce0b0b0919ee2a884fd15ca19ec34282e50d8919ee2048569098a154457286890d1a19ec335825b16ba117a150c2a116df058c06981528ed3157434f86070cb61da25b6cf3b0ac52dae2a58af296d3))) (q (q (ReplayFast.packedGroup 6 0x24207846b029a2f6400c83910bc216cc62b45e187222bfc2d9c59911be152c57988df0aee30ac60c847b110504762b485b3023a17823a1c14d05be26545cd45e18012103c1b8842f01ba150c5b285430b623af470d880c823b16cc27a811d0fd20024207846b073a0e7c0a68bd900f20b7c3a180051735047627a8009081e16cc1b886ab085e037448c8921127e251c3fa87f31c361a9c2f0844b088e1dfc07d81730239255e2b9859915f6164a4a3c52f0a922c542ae81b30edd24fe1fe8b231d520f52490c009081e11ac1ce839f029a2f6403c82df0e861bbc5cd491989ea1f8c004840f08d60e741cf814d17b201e416f87430e522e6a2d9c9190ad216cc49f892118ad24fe2b48aff124316645e98bcd1237153444745b39232150c2b483911236315c2cc86af102619fc2d9491b92320e4457f8599101a147c4094919872213cc27a883f0fda0b7c57f859910ca244c435855d09fa1a7c34e86871b5a2b9473d8b5d03d60b946fb881a922f06f40fa822c9227152c2a689f492230064483490f82e61e5a369c5731675006619a83a3004a0064009844f0da50cd604e83d7066a2c8a483c86908f6221a482ca2f1832289a47ac2ed1b522c5c34e84a71b5a1a4a475c84508f620fa46fc88908f621aa3c8c80b08f620123afc40f09df013c025842e801313bc00488728d6f093c6d1467b89fa30647248e7a80132d7c00445b98b7207da300c3a5074e0f5c1f18ab30de900562cc8600801300542cc80090c0119ae3c8886c8b6b16d42ae4015801200542cf866a8cd30f5c1d486f50a262bfa00ac00909de19a433d83910d6e28045088a071416120400a85f509ea243235bc5470d6e13bc00483910ebe15dc46f84730a3e281246fc5770a96237c4ff475f89de002400a875f0a96241c4848905090238cc2c146b78ad213bc0048a03141211cc00a890f09ea30b4506467b87220e9c1ad83510dea134c5d081b30cf628045088a0713ba282c24084f30be919ee2a3856911d6199c34f86070b0e09d429488f509e61adc33d48f593aa3b4c4eb48eb8ad2280c50489df141a11cc5a248df95e6306246ec26705b51e46239886e8d2b01e4053839b004e0c3c13782d28cf727544fe8a0308f62f4a335cba118e119a627788068beb3064724858289df002427785990bea18065408c708beb0024540859905ba0be42ca85f507c631ec1d445b398322032277c0090b6613ba212c0e1084916e62648adc89df002427783910b7213bc44945b98cd22212277c00909de16ce2cf8ba10dea0ea45af8c128a8b0f5c63c44f18752310457444ef801216cc5af86f507520e44609857f09de13c42bb847508f2284c50b851f96d63062278c3910ad21514278851f0b72247c60f8a268b7315a42a28b59090219ac3638583124213d434a451f8ad2245c60f8a1c89e30e4428f854509e216e43af854b12361e4426284090ad215142c386870d2e117c61b8ae48b7315a44888c1f142513c6578875f0a9623d448984c509fa157434f869d0d0e36b42788b5d0b0a07ac47582e51bed147e2a289570a3e16e45ac848115e219ac4b386c70b0516e62b488df183e257a28fc56911ba307c4ac44ef8dea0ea4609857f12de225464183910b7218042b48545179a1a54357851f0a9a153c335867f09de264454a845e8c0313d43fd45b98ad2246450f84f513b116ce2b4854500120e442d985b90c0219ec50b8475002a27bc27986af18c6289a33dc54500120e4400a83a5074e0f5c1f183510cf610245ac84810cd61b1c2c18db513e5160e27e85510b0519ee50e89e7139613f41b283ed1b311806004893f191224fc0048391002a251c642840905be15144f5867b09fa18043854947990a278249fc2df00120e4423c8af1002a0e9c1ad835109a606cc64286670d3e1a1c4f18b6d09fa2b94300c69904b638da2dcc5b300120e4400a83a5074e0f8c1a885b912ba258c4a7893f128612041b28d9a8b73255c2dc8af10cce251c4ac869f09e618022d9c5690012320c40980150b6627ec4e98a2509e60d942048c648b6700246418015001215cc2b483a706b20d6c1a884d30366260c27985450b65260e5b6825b04ba15042ad8982973f09745cf4a95828a07ac54a4c8b88ea11e443c4c8988ea21e2642c4f317a5255e23a847912ad320e23a847914313206070872c98f700940fb4c7987fa0e9261bc1eb186d31c637a8c13075131be01081f696ab099c6f08b5502a531060098efa986f051412d8de0952f054c54b82d6801315cc0048b3b8b322cec2c04c0188f22082339c6730d392cee2ab82c789ae0b1c2c9459784ba155429545319802343a105c5990ae6165c2c7853115f611aa004c009041621dc3f7887309ea21d41c8854b0aba1a7c3438c408ebf151c2b38b3a84171d7c5af839d18de082a300c6871831082e0048b5f0a8a0e441058845109221343f484790ad213d430086851832211a214c1730685082e2148009072230dc105857708f2221c442854b0aba1a7c3438c191105082e10585670a8a0e4444887f909ea18043428c191119082e2a5855d0d5218bc34f86070e5a03842b38bcd18e213d43ca8ed9104a0bb4613820b062d31c62a5855d0d3a36b439680e10fee1dfc76c8c070fc930de3fd8889112a224c23c856909ea30da214c75f16be0e7439088130852) (ReplayFast.packedGroup 6 0x13407a4b3b85da0bac4ba4b2f821e36ca58fc2eb057a1cd42c44b03819e03442a04193813a029c0c94afb882e0d72362ca3d05d61b124b9c25f04ba25ca57acc0f0ccd2bce0e58df08147235c0e58a2680ab0154051830d05392ba620d83a287370f44574839b1b9d0c3e04d830e95e3341c1198d1095cb0c0c5534a0f8ace15a45074add85da0c5a54bc2f9154d0ffe790858487ef0ffc1fb80a8952b16841a049ed88ee27b21b5c36b085d2a0e32b85f2950316642c946318c62171a51cc5990b21288e2cc8efc944315ac32c4a1f8a9e2e7a213c663084d286612e8b70942f15cc7458910941715ac2b489149413385413b4a058396136a4abc57312ad280e053840494030e4471447638a861d8a4ffc3e1074927f620b85408a3f0f5c1d2445588aa147a4fac65d0dc927ce2b5856913c927c629488f688530fb421449ef837627a614682d293b70c3c16a495b85f2256a4b1c3e1074525261f5847f0959197e23f85928c9b155c4a443bf88120e4c1b283ed08460efc326865e929b15a432c490b8a9e2c4437248fb9be61572471c8e309ee13cc48548e393b613d447d48db91b62534471468b88121a2a48cc10b0d591d4617b89188a431484632455f8ad21d42293c9630c1e09d429385230abd24762048eac91ff247427984f511fd24764f684f71239279e2a7854d1309278612e854f0501277e23c8475142d2776127831693af260c16949d588e628024c8c54b0a9e15344c8494d89ee25324dcc2d505ae01dc4c1499580ea01dc16b4989881a2df24c1c26d04de009a4b7c4c90361256e16b807712b525b62a38dd28d1f1a3c4a449678ad615a451049638d522bd24b0cb8907a5256e17c8dfc92af0b4c51c85409293167417c859292830dc4493c351074524962a58ea49207249427984f51205249649384f713f1248649084f309ea2402490c92509ee27da48cc55b0bc5245e791858491ef06dc13a48bd84ce38d222ac6670ec61a746d684550b051dbe0d281c08ea3159c2b58a228da7099c18182d48d87099c18182d28d2b06dc61346598a9e2f32298c64b0c520c6a274ce1105ee31721b9c47b10cd04761a883a6814b1b4c28e85271d49006600480a500320dcc00a811d09d225344b080a512b60e9c1a8835b074a0f5c04e8de309a614c44a08b010cb225b2274c373014a04741d3835106b60e941eb809d1bc6005400484d3160214c42748a21145627dc4e88a330cb30fb42408d971b3e0e245ef453186a20d6c26980a70b322adc5ed85330426258a274c3a706a20d6c26981b306b210bc06e84138ede158a1b9c0a5023a252219ac47b08e6279208ec0a516be1b0c2cc80a500120dc45af8b03023a0b7c1b98aff0a2a0cd4490842f044e246434a4335960601e420981f51b4904765af811c814b00242248b5f002a203c19a80a50b322bfc62b40a5802a002419a8bd900f202941a8837707461d44013809d0cb213a416f891689d302943a8835100f20ddc01384c9081e15cc13685410a92224444288930fee219c2b384f708f62f32052c40f085e037429882df15fe02942748890814b01e41d180a5013a19645c881bf037a009a274c35b09a6224c0d984e88a63103c21786f518ae0e8c2bf85b9110a22f416982e5112214c444948bd8a7a09b47778dd48a63103c2178b7b0a96103c21780dd01da2e3c29888f7036e22f2298ceed0f290cd619a800917b2103c1b88531085d0cd600a8009081e11ac3a8839d029a01e4541420b8ae60cd200ccb5f0415005600c8015074a2d5c4ab496380461bd40a982d892b3256423b847313dd256650b847b13cd255e00c8015074a0f8c1eb89571566029c1d3802302a60d64009802516f200224abc019002a252637a83a6920b12042c1401580322d7c00a8904928f26244dc82ed1449241600c8009120a2cbc20982df06e210bc48c8aff06e62d7c5818515044e1a560de86950752008c5bd493f910e11cc43f4921963e002248cc26716aa03346f0491183ee3782482c00916be006408e47318a861cc23a1c80b08e62022369c54316c91b3e367847308f627a2367c9f108ee2862278c3ed0959104e29f841309e21b3c16c46c395fe31c233fc8470cd31b0c2c145e1908611cc42245b38a86157a105c59f15fe082a278c53f0822104c5bb82da89d3152c5c7433584ce3b72105c545164613c40538334823b31c41b886690dea15fc1ea83a9013a029c2dc808d001e2a5a00ccb5f0012103c235814d17b2006408e8911102215a41c8854704162bfc2cc8c388417151c2b4839118ae16644a48c20823b00644088009081e11ac1ce839f00322f6403c820b023a151c2b483910ff2223427a84c50d5e19fc60c84e90b662252298c3d5008a2dea08ec40f08d60e741cf8bd900f20474105c7050e850476425840f06e210bc06e8391023a223426285770bc216641058bd509f614c441345e1911a1fe42bb8895123217d431484a718d904761b8840f085e24fc2bb80dd0722247c08e8b5b144e131427485b3120904760db88d680330024207846b17b201e41c8811d00320e7c1ce85e10da60dc4207842f01ba15dc235894712ae246434f891b8aba152c48d49198c0e1a1c13d891918321fd40db87da92331fec0db87e08da71bbc3a145e18aee0e444068e1b0d3e1a1c60c86d3102516ce27d820a8033)) (q (ReplayFast.packedGroup 6 0x15ac2b689a497eb2fd463a4bf997f231f41d88bfa97f30eec1d68bf8835706ac6084e518b96392673b8c8a9c8738f454340098746258c1d380a70012054423540f7809a03da720c11301e538f651d83f09c6f3a6c71d822c9c6b001c1bf4e3385b2059416947a18f2621c4070880c8f3f1e7c3d04e299656204a712ce250ef9389e23c87d49c4b1f640b987ce87ff15441ff4e23894604b40544e1f82823a5a06bc0d702a138760ea82a69c3302dc35a4e0b816a050403846f388ee1bca704c07900ee01d416d853f08dd380e6d48e031b411d9e37b847d08f21bcc76386fc8eaf0dc4660473b8ad615b439d47558ece1d5c23987548ecf11dc23d87668a63150c298412d8ae2028404f807900ea04b26ffc07300ee15fc1164dfd840a080c6264aa785fa2a9a6fbccf3023232c2504c25f141132262e58b839cfa0cb2593c26719112c9603b807504ce0b62590cb2517062c841008b269707080c1028b829be707bc3704ba380ee01d45c0c30311b92c965928b8104122e8a6ebc025004609c2388c3710e222c526eac83508f220c26e9c0230836348e2378d2308d1374643a8479110d36d64198475106111162b784449b6320cc2398834942b009c0a789b893db11ec41a4335866a27b450a4ac386ee2b0a6d2c22d015e023a6d1c4c9037a2c526cfc49914990ffe17583ff184134061758d011841040606181009b370f2457541f983f20cb26ccc089045d365e1e58aea9b0f0cb41d78ae69b03127c55b4d7b90ea03844084a058aaa281230dc61b03c5255e168846312ad11861738da1062e07ac233435986b211841d44d6f81ba3b426b6c2f90679359623782ab08d11b8e27d86e29abf011404a4b5396a6009a6adc5570942164a642c16719090a060e5828082f312a40bc417d82fa0bf477e806d0306334a6abc5710b0102462a38810807b00f404840d1819a03442354ce58aaa072c6724d4f80821dba6a6caed01dd0a4e0ec81d50526387a69ec02101dd2c0e58180ee9a77031c0a44d399d1a07ea69ac45302a534a601580629a4b0f5c49342bf84ca0afa691c16702a1013e027836f004d18de31b85ce9a33220c3c98173108d345e0d381d68eef032c3bb81109a2b213444481730f3134460a38e3b09a530e61a8896294df29bc61c4d0d891611aa50fc547143d0d6e29d846b08de0d6c4b14c3981fe0a120bec17d05f601b254ac2e104a62a5257ec04f187129e62a98dff0d25143e53c80190a1e2bf47274d0b9c3e075a196c34d06fd04a60ae812903190c8619683210b01340668086288cbf197c2574d0985ca197a681c2e719fd340630e8cff84be0afa140c265050133c60a286a28d431a8470d4cef882a12642234ceb8a7a14bc1514ce98ada097c2954ce7972613545de4ac5805e3a1c5624ce584ca0b9c1404ce18a7a0a9a66ec71109a51c56019871499170454762437d8ade0df2335cc8b0cd526b62b389ac8b4f09b42d34ae1871a00c403140018232000c1c585dd14c2001c0008ae099b704946204cd78b36123c2604cd588ee16c2078cdef01e1334e28280a8999f0bfc0544a0994123082664c4810d25330e70882f704260d02660c07300f20f4a65fc07500f211ba65dc6ab15720f3265cc10d05452d4e02b8b52820b041415140918156024265bce61052d1e7e175879e953705b418649c180de262a0d7ca9b035d265e4cb89c0995f34fc0ee8bb8995b13246084cab84ce2d920d7c22d035e134a4fec55b13f932a65cd851a994f07f41164ca382be276a346c2eb0d1a28f2107c1ef041d32862438b04987b30f45b98f2d1671315e0f78bcd1dc613aa22bc5d718ae115a64fc25f1519326e22682b4992f0dc41ea49ad8ada15a44d64c9586de1044217499f89ee13d44cf4c8d8a4638324d9c4f709ea26ca644c07500ee378260fc2eb183d1b866af86e11a190d0e27b83ed08f60d0a61cc079187132160b682d498f315c463c4a8d85d60afa2b2c5d7052e2a342b24c83812e096263dc29f12320ad263cc05718e3105476d412d825a11b2636c6f50745280e04d8a0298cb2e6c12c4c63813a096262ec6f50751315e7288db10406170253bc03714ed31060b180d302212bb60108aec98730d440134a25874e131c1a884d2942328445128a2e982300440128c10986f094c1174a259466274c4fd83bf144930b65cd827e9857094c499c1fd044d239649988e4951b393c546467b89e619ea55fc547157d04c614f8131054d2e7e0ea8b6487cb0f941c24929973e24a24cbc9af05ce265a610c2eb0631307e4ee8e151479304e1cf83cc97672ecc6b683891ae1303e4b1846e97bf2f6c1d24bd98ab6276a59dc8bf11ae0fb4462499b9676266a5e9c02d00c510a623d842896ab2d545c28f171a0d078e0db81e2979b06dc51e4bad81360c324b5c4f518c924ce49981ef12d52e7e51981ef135d2d4e2ad8b529723150c5d6405784d22e4202ac05700a910d622084350a812e6e04e850696e3097c385c5430e152d565b88b54972309ac0134b8f87b610125c4ce23052d2de615a898a96ef05cc49ec47b1279266e4cd82f312f524f61f684b0927724ec49e43bf89e60efa5b8c1e103b62e4a513c55b083209ac2a04a1d8b1239ec50e8481144d2d962ad8e1c96b7042c14e4b599b7211425abc2eb05791eae17387aa96ab34dc78b8baa81eb) (ReplayFast.packedGroup 6 0x3a7c6b28cbf028e1aac76a84970936031a0a3c57d15862c0a063c2e10afa14f426484cd018e0ad46b940c785be0aac17082af031e12ac75181d714ca2bc45aa8e2519ea321c6638cf716e6338c1a48389018e2b1202ace611109002616f800907563a7420a8cbf05c20d6c224842f192a112c74f83770996063c02a82af077a0c2c0c784d11e12389461e81471772346c0ee81d91a7d015663c82b500a90ef61d5830b055e33cc0a38c3d072a25dc60a83bd19f50d6e16f800907563a7420a8d650892112c74f842d032e2edc1ad841512c636ca1adc2e1055e0b7c185818f0d563a8c1ad86631a2a266c5dc8d771bee35d41c487b28cc70c2c5b98cf719e633d44cd838913a50d6e75189910aba1a7c35386070cf20b840c780dd05be0d6c331880b12e609da331c4f305c23982258cac301a203ba1adc57716e633dc67a83b9071212c442a40099d9613cc1d582df05c2002476c8edb06b606cc266866286b7134c297835b146a158c76a869d08fe12646d688490b1a224a76dc4f310713b66279889080130eac20a82df1bde348c1a880088cc72e945b6825b04be31c440a42798cc609e2765c4f3101d3b0617586bc9d73105424c84d70aae164c5be816501ad3ab676a8e9f887628d45824b13828a2c4a74ec4150932135c2ab8b07146a3a2e5db84469d0f14cc29c853f14bd394e24f8e52980715446014e8582e63082069c26b01a5374e1cf8dd2841f13d41074bf38b422fca6cbc1370d69115e734845684a3094c128477782421dda032c02b00c936062ab8d808b4f02c46cb44558a86115204cc3870131149e2a38526834f069c2d34cc385c2330a2b2c5730ac931c62b88c70986f0b8461b495b85ba256a1dfc475077d247623a891c9d070f6410049b985ba26e273fc0ad15d525762a1854712b9384e0258e129ceb0f241ca432b82ca29aa18fc31f06561602738c4651b9d399e7998d849cc31e540b988489843308417ac2f50ccd397e29085b2956f1a7c30e82be85031554140449d893a2ada0f3c1cb03cd1b4e74d82d285431564369826706060a8262dc59f18b5397646d85b28f4f0b842d087a69bef37dc5dc42a5854a0442601c4c509fa136a100c4bb0d6501ee03d8201180538666eb835481e3013421680f09c2b0a7413481d49c1710b40794d7382760a8a6b6cce3193a04645c94d5d8a9e16ca696c59d05ba35b265ec56d04ca1a5a253c6bd094e3baa65ac03706ce18dc03f4c8f85d61d8c33386bd0d52129c6474ca585d62c6435e4c8f8c5e308253cca790d821b24303861d0c5e323c75d4b1988fe129c58281451a0116ee2a982ed04ba151c2b3864b0af216ec4b686130c52188c2408b19191f30847798a8c98d735cc69681db1ab9318e23d84f0980b03844204be3999e30446694bd187c22f8a5e7cbd1075e2f3a5fec4ed197901ee03d8201191e08246524bfb815a024a184c3090b250e861eb83a097e70b846ab4bf1815a2fbe022808e9473155c51c4bed826e38625f5c25f1d092f9e2cf858081a7305c70882f701a63a6c1534be5845208bc16f862707a12f8e1a883a8963714743984ab18a9a21ea52dc4a1165d065e0118196940f038440449df80f20f8473349d5996a31ac08b8bbe8f4f094c19e46098c121a523d2c9df13aa281a3cfc3cd0d620f4a14fc53d0a5e0a7a10ac0cd02a5051e3cf87a505da0bcc3d3406180c22fac119824117c901865588be7042a025c7058b1b00c2296c5f98e6117f6051c7384ab1842a02e470a4a5b980a0762242c4a909090a46018838d00c9085610a829104662faa148c2150522075210acbef042a01845588bed00ee296a558c21500c208e47708bea94b72ac45f1421594b608545f88c62842b296c2868bfd0a2a160410a8e7497e30cdc5f84c43871601925f1cbeb0a1a310a148c1a704622fb20a3cbf104fa0a44144814717c5396622983a89cab11ac1d44e3383fa3c2c0fb4bf79e1606ec16d4147823239fc72a8a5b00c60e2c5fb81470865370e1f783ab1b8634962298482988709045fe4be98cae3b22030c06117d62fa472f8bfc97d301841208bea97cb38cc5f746bb870e2a3a030c06102d22fcc7388d2500c339745f1806103aa2f9c0af8bf302b62f9474381a9034e3a2c5f6406196363a1c08c86bb17fa07540cf8be9005e01842de8e39188639645f946bb96361aec73fc02f1c762fa235dce831d0e39fc35d8be5048605945f94e8b85b60ae43e64e879cba3a1a621c0ff02ca310a72ec09b1cb93a1e58d8e3b1d363a1c5f6823d17f9396611a8e589d0f2fa40f08e589d073a0c7438be69d0704645f181691d053a1e0ae8be302322f9c0af8e8384862fca73fc27d1a2e39d611e8bec9ce3345c11d8bec9cc308d41218bef17fa02f41ee8ab09cbf08cc72c4e5d9b8a00440ea4e598a1a2fba72ace551d95382e7058e159c2a2fba705ce0b17e138ce2868bfc9c2b08c41198bed1d362faa560c15f158101ae007806a9a4b0a445f8435987c20d62602c28d17e128761e28d248283050474c49a593ba385447b49718b3202a46698971156d1ec62b489a48f5716142a58a1c886710f421985408f4b1e7c3d587b08f3f1e7c3d249979336265a5ffc2df1c6508065ff8205040230125ffcbff040632423dece290f7931f602b8daa98eb1dfc3f780e10fc530462cc8d5a934b))))) (q (q (q (ReplayFast.packedGroup 6 0xc22255c4c514090c2623f830888d7051c00482e108d617842b6854f0956210c4008409174a287c2ae81b309861a7c32d8de709a512ae170846b10820b840a3846b0012103442480dd0a9e17842b685b309e621046dd883e88d70b9c6d4869f0d52187431783f79b420f76118831685eb0bd418c435b9c5221da179c44901e50bc629e8b48828f11340a342bb85760666178884d05e6205a0a3c00905be11240a3819907ba0fdc43f82ab10ea0d6c41d43f7895636d43da883087bb202440888070ffe200c2a58c211d8215740b8847f0d3e196c372836518b62012157c3190c5218ac3038ebd161106660a3844900120b7c2bf86ef033220244098811100e1ffc4018557091e164c15785b70a9a2032157c781100e0abc17286e70d3e1aa432d862f0dca0c641b28171022a201426083f7060e3ad43fe41998dde051c224800905be15fc0cc8877106221d43c686f70aae123c2c7859304be0b9423584b10aba1a7c35486070c3a18bc13a82bd06320c5c0d981eb02e2045412384c11d6208a41ee881d01620c1c05444b18a9a1e82235cc3f0a9a21c20ccc19910fe1e3c4198ab1140e30fa0ccc47503321ed441d419986b60664155435b9e3631120ccc25f08ea12943968b2b01c6038406f8557091e164c3c482e5055e1a7c35486070cb618bc13a86e506320d8c30e82bd03322a4a157ce1b0f41051e224800905c2210c420884b10021e1c23a8c8080130b7c170835b001211240a382af109a212c41588010f0e097c6028924855f113400441478012113416f844919420514170835b028e11ac15784b10cd2038430f887688d7051c16f82e106b611ac258c8130ffe12ae33384a785d61aa434c862f046e1ea2235c2df05c20d6c0048ca1028a051c51a848708d63b4441e446b924a187c12e8ed710290abe3cc87810c3e1e120a3c2df001211242268ca1146a121c170835b112a3b5c0a342ab9af61e5a0a3c0f306160abc4cd879718ce28d46588147022e2b2c0358bb880130b8416f80090556156c23584b10ace16ec2a984ab191e205417684a70cb1154e25882e105be0024155855b08d620ac2a988168b7712c417082df00120aac2ad846b106a154c41044b185c20b7c1ad888905c20b7c1ad884d05c20b7c229800906b60aac2a4855b08d612c4178883c8963204c426883d105215b412f8659187e198c5678ef31d6111ae1ad8895110e20444258453096220ec2dd882685570b8416f835b00120aac235889506b6222441e88770ada11e4545446b85560b8416f835b001211ac22585431112204c41e884d0f3221742b6842910d63b4406e870c88d70d6c44a42ab855619fc23544b190762044258882688d7002420a846b08fe3a9c1c888910bea223233fc415055611ac23f858d839a090c35e42ab85be00240a2867f08fe0aac34986a30ec60b8416f86af101620d4422858d0e6a327a357c47b0d5e20fc38683548d5f11e435787ff100e3a1422587808d5f11ec6528dd50e1a20ba351c2df0cfe0aac170835b0d46237c44484790e1a21da351c2df05c20d6c41e8693001215b4398469385be0b841ad889505be19fc23f814505c20024349844b1076212c4088d01121e221a349c567157e374432586af0d823a2441d884b05d63234546467f85be29d22ddcb190b75198e331854f0aba1a7c30e867f107a340c426467f8d4623d44154663902a20a430f8816857f0b9c15f44ab8ffe323c400435b8afe126426b85570b2612ac1ad462386aa0bac6ea43bd8a7a35ca1aac84108f22112161c355070907ce51f8f091d2e0f52004c62305be11fc1de84ab001215dc22982e10cc619fc3498893107a1f8443b8813111e097c39685630e162db401c80df0d3e102c0da861d0b5a179c77f81f305851a4e35e81cd05d620e427e88368cff213433f88488cc70b8416f83bd0956188c23f8811109620ec448888d112a097c27e81f3163d188e1de82df160a28d476b461f8ee6327a255c4150afe12646cf84d71d7211a41f184aa877b0b7c170857f077a0b7c17086630d26187c178c2e705e1187e004861f10ee0b8416f8663103a154c43a461f92e6250417082df0cc615dc229861f04be2254414872d1d6236a47798ab68c3f250434982e105be198c20a84530c3e33fc0a2846b08fe12c435e88268c3f0b8416f86631282097c349861f1d7a188c33388268c47188c364861f0c2a37c41208b5c92e70b8416f866312821a4c2bb841508a60c64314862d0c3a19e467f8145194211ac23f84af111212c441049418ffa0b8416f86631022204c2a9c55305e61af42ae847f0d3e2c1430e8cf08d271a4c3ddc2e110951a4e17082df0cc6105440b854f0aba1a7c34e884d0c3a36b417986a316261a4a331c82b102a198c41c47b782e620d23dac72d0cd320c407087848cc720f441d850185da140434c44b185ce099453c8690895728d47268db2877b126426b85570b260d6e0b28308828f319c6798115196100262258008818f08fc11d8d3080130024063837105be3a742248e9f085a051c23f837106ee01bc1ad87b70f761ee433487b486b70b840c782b51879051e58382df1d3e031c1b884151d162c1c1708449031e031c21682df1d3e0dc41bb80090ab60abc4a0809d0bca30f43c540c7882a10bc22580c70a5e10e425840c785be105421784490896) (q (ReplayFast.packedGroup 6 0xe8a06dc14f083a036a15dc0771b950abe0b282cd01ad066615d8199107909de17c82dd05a509166d48daf16b908a600c8b068433166428d858f016e2e3a0e2c47d10a101866fe8060828f0c2c4c189da81d3122423640e587a203a41e6400984d62342002c2df0afa00240a3800504320914443883b01ca21d40e2822902e6112c3cb422981ba3aec30386290c1a19e4443893f0afe282418c889505ca155c32f41c588961e5c0b9885b081a10bc382870710761c3464a837710d20ba449e88270cfa0b9c3178e0e81cb039416f8005107615b40a38009127e08640e281b31839071600281c510d2002443f8147110e22441df885a838b08642a38005028e0b7c41d856d001224fc07285b10cba08a2072c0e50cf2198420f8005055e0aac004887f0812086416f883b04be15b41228147110e223449f85470afa15fc0e281b314ce1f7c51e86050c2233944138891098a13cc29588690aa222546c086e51dca0d7c1f583d312c212b46f1841708fe36e20e2c00501ca19840e28229855e0374002888d001221fc382870705be20ec12286e506be134c26387df12c2022c13b8b0b049a209a072c6170c5a1b1c306862104320b7c002883b04be091444687df19ca09d441381b301ca071676c886881cb0abc06e80050e0a1c1c00482df01ca071426984c705e225840458b0a838b00140a388870ab60864122800910fe1024382870705be20ec49f857f06be108c32d8675038a22546c082bd05ca0c1c53e80a914ca07ac0448228857b36046ad859114ca334c28584c2855f001416f883b04320abc3068eba855f0014004887f0cc2311213ec5510902383213bc2e719ca184c30a861d0c560fda126c0e505e1091600287ba81b3055c0aa8b6f01b2008c0538385088d0866002881083e3059c0aa41c588e615fc24082eb0f52162461284ac8337155c1a78e53070900160cd80051da2051c16f883500120b7c0a38db1033600140e282df0e5a20c20e2c2df05c220ac00482df028e066c002857f106636c40e287b708961e120e2c2af05ca071475282770a92152c306846b10790716291825d0aba2054353855b0cf212bc6e3847f0b2620f20cdc0091012051c40582df0ffe0b84400874307ba204c2ab81c503361e020e2cb69000a0024404865b188a112c403413382be356a080c0b3160100160998147000a1142072c15701b2008c15e4005800a04cc0048809100e044c0a380050432156c004874305c204042bf84091002200c40587c907ba158c409869f0d4e1aa413e865b0b0e19e406286e506be00ec1b1836501ca20142e885a5038a116c50084ac838b11fc2c9858f05ca13ec12681f1038a091213ec005028e08642ad80090e8604042b6857f0e62158c34f861d0b0e117c345847f0b260b9416084e5101d0866002827d0ff904ce2be82df0012037413e80050e5210342178c9506ee1ff437382e8800b09f406e800905be0b842be8133043210342178c9506ee1bb4002881705d3103402b8edd16160bc415ec155014e059c1c28b2e84330b84099884105c2002409988430812040412f88490e16211a0cdc173096104ce080825f00120864099819b05d6199c34f86a90c3a18bc15e82310f51066e440840911261c2c447413385d200240a380dd0266112c335810104be15b413e819b103e2db439881b30012112c43e800910f6158c35386790df2155c37782df0afa1c2c279840710c2360424f836d06ea0e1402b8a5b0a8205541788b0a893f00240a3866b09a6131c5278385079a25245ac419b84321bbc07180df0012051c06e8133089619ac080825f0ada09f4204856316da1cc434f81b30cb61b941af849f06c60d9427885630d3e150c0ff854d0e161a5c0cd85ad09f113c600482df10461c0443284d30a76131c2648cbb12c2296c045815505e2009a24fc8590e16215a10cc2e90266112c080800910da0f7410c887687bb1204760421985d2158c354862f0d4e19e434f861d0202097c5b681b30266112c13e881d10a2086424f82e507ba0af224fc55b0dee00240a3866b0afe164c6ad8efd08fe127c27884ad14ca334c42f83eb098702245f244b18ac61a9c33c857f1dd63424257446b8cf2197a174c1330896051c43781470012040412f8879081222143858882844718942f9817682670404099822302e60ba477542238266040412f856d01ba00243c7847304461e343d084090e161e52111c70d0f161e4c5a287948267051c09981010ada09f406e800905be0b84410886f10f21034217822306e2218c23b8d1913b213cc44242238ab61bf437d857f1842222477582e50b26356c21d8155081a10bc1bb8c9500ae2df406d8b0a8203051c16f883505be00240a38db105c220ac080844b04fa15fc3c28173106620542ad82230d4220da111c47f090220f42c982e51dd5040616f87ff05be20b416f846b0f9a00244198409028e038c06f827d102a19a4085811305c220ac2ad8db10afa158c34f865b08460d7c1b28363105e20dc41c870b04b6098413985a90bb2040411183d307aa0f5c5b14223844a088c1268c9088d70b7c418427d84fa11ac00482df10661ffc485856b08122e941af8a1f03660c2626184d284fb0b8416f846b105600240a38db104fa15fc41a883108961e146d481730d4e2b3c58b867905ca20f425785571ab6) (ReplayFast.packedGroup 6 0x158c354862f0636338c0ef8b471d462dca2daca8b13be368c0eb8982897b079c40b43438366037438842458a9e309c2da81db13c1079e12284bd06861e042a7855d0f921a942fb81e68c1b373c00c41e78fc6200c127805f03ce20321a1c2450686153c2ae869f0c0e343c3d68695089231d225ec60d048b0d0c15984bd0f7a1f242a7855d0d4a1a0c40684c5140a091427d86b910251ef62a7855d0d4a1a0c34f86071a1e1eb422487a1098a281412284fb10021ae43de480194321ae443b47ad8c0e11243be8a190fa912f62a7855d0d3e181c40084bd0c27001429b44bd9a1e2d2c60287ac8687153c2ae86a90c5e1a94341869f097a18341a1861314e61f1418c8b1711c20b9447384c515ee2812309c18f0a9e1574354862f0d3e181c1598c270c260c6c0ed81e119c62dcc0eb801100dd0d0e2a18e2508a21f243038569184e343c0d980dd0e221f443ec87d306861f1a306c54f0aba1a7c30387cf10021a543f444bd831e0acc25e81b30c1a2e945398e3f130700145558ce28c1b12f40d9854f0aba1a7c3038c27100112f6228818f0a9e1574354862f056612f4306898314e6001418d8afd95fa33624c1c18f0a9e1574354862f0d3e181c1598c270c26001458346138a9e157435286831a32131412281cb140a34543098982960f0c6c57ec24703b6089c68b8ce28c1b153c2ae86a90c5e389418d8235063112f6400854f0aba1a7c3038d0f01ba1c444758569097a20fa18bc2470a1a183418b4aab9556160428a823319d914de5f38afd0a6d2c1612a8e87044d2bf6784898a8a6f2f9c29b898b1d4610ba57bc4fb14712bc6779828295df21643ca888516ee219a574c7910c952b3e27b847d06ca25ca210c4210e152b1671982da9583267c478486390c6218255dca8b102d2ade27e84ea82fb0aa40be41678602059a508c54719d10ba62cf82e88357067c0d545a582ca1692208c3fd07a90c1e2cd830686d710441b549938afa264c11647a58f4a2842558c56915ed02462a18090952711e42d9417d8b4205f2546c2e1185519fe704867e8b2f151c2cb49958ada307233ac9950ce92a2e41081730f0529ce539880a8f6b1e4c1d180a701f21ed253cc9ad0e6129d640e8475103d29ae43e847710cd2476622833b1239299e2bf8226848b13f4122422184423882532c0dd1b81220e43884791105218e2398862905720ac4384a5b900e11f44024a4d90e611f4433459382d2164a51dc4a1149928560a68a1508da14fc6424a15829a11ba42ac2e110aa0942109c61f04262ffa182c3051821284e3e984f30fb9282640d84f31049281e43b847d10d52806600881c87bb0f743e949fd80961d3a4efc81b08f620821b9c3731109275e2b389c38ad2224a4b8c81d08fa206a491c9230fa9231e4b88e27118d26e623b847b1425266e2628409143d260e75789e092ef02c45ee478788960ac206bc40d08d211bc3c3849b01ad25ce72f85258a4a108a4b8c4790fb1258e23c888892af2154113494998c2201a4a0c4991da9249624c8ad8924711f43e9490f836e2bd247ac54d12450c9e18e832691a31fac27b884e915b1fd427b886490df258c00c485597ba08aa428c0571db9211620083f90151210629e8b9e906302740538190860f156418384950b2520ae23e88648f7713cc1c98c1a8da7099c3698918841b150c10647b7881a111a3dac36107c21e4a3d4c02503f51e4e2078d648f1b28d423647878ae2103c2a0445798a2115a3c2c30101511dce002822c8e8713b443647358a9611cc24088fa8e533aac1f485d4820b09ac082470581960a8a17dc2fb01511bbe02b85408b771bbc42941c58b7607144e144278c2227820b5c4750812109c75d416784ce05ac0b38bf7054d1bf65b782a68def0be416e85590dee3aaa37dc2571c091bde4ab8e108ddf11dc42746ed90aa11ec42745d189321742364c6c90dda0ebc1d68c2e8ddb35f41dd8c328aa7154c62483ad07762cb2364cc351b160ec46bf446b9b0211aa13bc5910a6609da363c0af01250aee37782ba88b71bbc22d44ad8dde12b2013c6ef004d106e377841a8d7b1bbc70946af8dde26e20a3c6ef028d0cae377832a8d471bbc4ef446b8dde11aa350c6ef1cb51a4e3778afc8d171bbc63e46818dde25c233fc6ef142919f63778b0a82fb1bbc0be404f8dde013a33ac6ef13ad19a63778cce8cc71bbc669465f8dde31e202bc6ef00ad197637789828c5b1bbc73946298dde29aa310c6ef1cf1187e3778a648c2f1bbc57746158dde37e2054c6ef0151184e27d860d85ca28e22fac6870d0117861f384468917122c6868ae908d917462ab8eac8b7711f4427442589323aaa13cc4750812038413c84248b6f0ddc777842e8b6302547618107808a10ba06dc26f020e036a2d4c56910b1169616781548b130ca45604553979e2ca22a4c3891aa914ae1a4836689f30be454a44f198a62cdc0ee8c4c89db15ac66a44c389863472272c2ed1bd1130e26a8d20897b13cc39842d18a820b4469c44b18a9a153c45644ad87f21004711449f9d36178a244c307182111ae5f18ccf1471117e1d78a8688b701d455d441d875e0fbc51d8080883727f45a940278ae2150420e841b004d105e2768bfd18120eec66243f7897a03dc26943dd88f61f62174c4030a350b3609c8e0a8583054c16d42bd87c6))) (q (q (ReplayFast.packedGroup 6 0x1574122ca4d07823af4122402f805e310a395c08d015e154a38ec5430ec616cc2a689130f8226f44e78429145109361268a268de7258c43b44758fde11d43f845db909605cc443455397360ba20b2c1f702c9105e4e889c70726272a169c5db0aa6045c20b416585a605946f0407b80f6045c59046e9988210ec1b0468196e61a0467a435d8a7e0d7236cc013004a01e401383a48da3369411346bf8eb61b6438e4681871233da33bcdd3025a1d3a339c07900e61b243a646598922123430a45498cb215241c4838d1b2919666c98bc5071636422f0c38d071635aa2edcbf917ea31ca2d6cb3303b62cd22c2c4c909a515265e38387179114065c98d430716351a271c1890cc511ce25f86be88d334741c58d1e840b341c61182051a61109e6b48d6707122eaa209c413084d11863b188cc884f2e745cb83871731104e209838d07163542209c5491ab1102e5d7838717610d8e3ce85db070e17fa1a1ce6706861b445df435d8a7a0d721a1cf31070e2eea184c1d505450c1633e885085cf19cc2ae42bf9372278c23989ea850b1bcc37c426188f611dc43c42458e86217a11fc7ed08ee1fc2109c80908ea201a0f3c7d708ea1f520dac559150100e633b893c802b005401c8824802b005422681e681d7206c23b881e802b00540da8039140200e40f3837101be06cc41084730ffa207c071ca650825037e3ab8711162a03ac076867c802b00e44108569002a1cc401c84f50fc9005601c87fd007206d440b80050ac61a746d6869f0cb6207439680e301be2064122842306be0d8c41184c50e16096c13085ad0bce00542a68a10802b1ba42b186a50d061a7c2c3865b102a15cc00a881f123a20a42ab884d1b020c141098b63108a16143404015802a20a427e8c03047e1a62122c4070812207c1be8823105213f42c1869908fe11a40cc41b58072277c0da41d184be2e420dac0390ad2282439840c990e611e44424039819200e4407854f0aba1a7c30380fb8fee1a543ee40398a9e0324205855d0d3a184434f861d101e2e940d9825d1d4a00e407d8873036a20e42b682e7057e2dd40e88af0836b032401c880f0a9e102c2ae86a90c5e1a746d68ba5036621344498b5d046e2b7207dc25d0a9e3a941a18ba480730c24064840b0a9e157434f8607101e205c2ba8d0f174a00e40d9825d0d3a18440f3811310e6074406f887d0fba222c12281b503962bcc20a82e5050a29bc4498a3901f60d1c2ab84990bc10c260648817149a219c064830910e5102e06488488613153c2ae869f0cb60324407865912e609961b285a883a310244858a1f06be0c22064c42703ce044c225840b04ca11340e887ef0fe6153c2ae869d0c221a7c2b48a9301921f9a0e8c54f0aba1a7c30e856909ea07446ea8d5c81930b9c064426583ce109c20588470dfe044c1328005089a153c2ae86a90c5e1a7c30e880b08c220d2132c54f0ad22a4c2ae869d0c221a7c0cc80c90a0220f2064c61d0a9e099415f84e3050603242048a588d2309745c8446188c22e92205c42703ce1a443b4844d0e561f3c27a840b0fc51f3e22585691aba102c4a4472b8896153c2b4872b0b6613d400a85690fea1f8c4cd87f08ed3112c226854f0f9e15a439585b309ea1fba395c66b002b249424c80148d23079c47085730a9e109c2ae869d1b5a00145f388470d221cac205896514f62d72395c573000a2f9c2a7855d0d4a1a0c2cc8d81060a21340d98ba5114a257c39584c50c3e21143b48a048d23079c21388470a9e157434e8dad0dfe102c40982ed0d22332423f88091177006456c440b8a9e157434f8607174a343c06f80e30a02153c2ae825d0d3a1844089888f0e16102c3f081b5039629ba426c005109a08b603b8073045921360028d81060a187c6cc80a8908f112c37f87ce90031b545c947cf8a9e157434e8dad180e21da37fc00506f9161604483ce884f079c213844b089a0d542b487e909bf13d4398442783ce11340f3854f0b0a109c426855d161a137a213c44b0a9e109c2ae84df8d4a1a0c42384ab0f9d109e2cc855706aa13ec51c858f05ca11fc21385690a9e15742d9869f09be161c37f8ab512711bfe34e8611108e20044f044278a9e24dc4db88bb0aba072c213869c8b0b00141be854f0aba1a746d6884d0dfe2c340cc85848dff105458686ff08fe11a600a846891cf131427e8a0491c3079c22688e08e8713cc3a148e18a9e15a40f38113102e302c2d984f3100a36a434e86110d3e181c2b4854f04ba2e94687803910be037c3e98865036a13142cb81cb081629ba40bc44b03cd20060e587ce88c306cc23044e38a9e150c70184e319791ef627988ee8f5b332c3aa478388f621e2309c6d515aa08ba29bc80508ee2022136c2df04da07d46f08bff042912f62078c0f06c1079e0f3882503ce153c2ae84bd0d3e181c29b880f184e06dc3fb453783ce1f7225ec1e7056612f4002854f0aba1a9c33c869f0c0e203c6138d0f0366037449587110a6e2bba25ec1e710910c6e1b68c1283cf079c3c184bd03ce0c6c3e587e50ffa158c354862f0d4a17dc12787c5036e07a408d84128637079c18d87fd03ce184c2bb8c811039184e0f385690e62280453a859f0ae216d6002858086370acc30984bd031e0acc0f38abb000a158c354862f063615a42da87310f96282457e83711c7e) (ReplayFast.packedGroup 6 0x34c2d0833d08f613e4251856f05fa156475585e10d5a1ec401c840d052610ec153853d09a616dc1b780570eaa1efa2f0ceab0ab20bf42b782a90b42103414985e10876338426944a388f600e415484f90b420cf406986470d5a08fc4d680390946337406e85630d3e181c12887310f223aec6d846f791a2249211fc23f0a9623d2251c40d0afa03c41b78377049a132c1828edd013e02846de828b094636ca356c57d0f6a103c6918cdd0996289a347cddb0d66290a323c0390b420aa42f0864389a614d42c045e19e1215942c044f98b4215cc16e82f7182e0d0437b815b08e6376c521447b8892034a11fc9ad047e0ecc2d9433d97b631b2128c8db0f7a13d427b8bcd1185036617b81fc81a700e406c80d308a232b42d0810b173e14f413584d307ee0944036814305fa04a2128cb9f0a720c840ea8b5a825338bc45940d381b200e41548450804f38440fa80d305ba2c9c17b826703aa178c47782a7004e02140948a9481b311ec01c84d30a7a132412880d905c224ca06cc03908f6134c29e852f0a6a14ec06c8d73021a11ec26985350a5e14ec01c853d01b235cc08584f881b30cf423d803909a614f412882a901e613e429782f102aa124406c44f988f600e42d18aa701e6134c26384c90126154c03884ed80a21d3c3b386bf07871d8c384433d878600e2128c5a305ba0bdc417833d05ba2334128447b80722a9c2a98aeb186e108601c8aa70786157c1af8421140e113423d854d0aba1a7c32d895e89630cc42c0447b8f42283439689688843152c333869f0cb617821e1c55b11c2121c16e8eac871f099c6384283924623f445c425184ce0bdc60b8b6f0d59076e27b8762807312c401c881d096200e4656801503b6094461b839513ce157434e86110d4a1a0c00a87d510e621c4473825303ae2d54158813f151a2a5417282f913c2072c5064251896200e44f3855d0d3e181c40387d483b712c401c8a5b128a203c2798964807312c401c8cad03ae00540ed8253186e09441ca81eb104a206c3e58823098a13cc5aa854d056204fc2ae8a8d152a1a7c17c8687156e20a20edc1db096200e44b8828310360d9440c428385061a7c2ae83138a9a208a141c6070cb6108c3e589f10fc9076e3fe80398a9e076c2ae86a50d0600e42588cad03ae005446d880f04a630dc27983951296227c5aa88e7056204fc4a884f91519076e01c84b114b6259201cc4b1195a075c00a80390626153c2ae869f0c0e309c34e861104ba15dc6408cad0b42284c34a83b305c2094c61b8251072a2d546e68341151a0b9416782b713c20a0c0ee81db14e22d9a189c54f0072157434f8607096232b40eb801514261a541d98253186e1b545aa8187889a0ac201cc4b1030e302c65681d7002a0e3c01c894d0fb900e665685a1062600e41708253186e094436a8b551b9a29041a04039923a1fac3f980390fd90e3e2588187181600541898763111221743f0886b0073247401c418784ba153c2588187149a20ac2108ea4830f153c25880150aba1a7c35286070d061d8c0c3844d0d7213ec6878a1912561e84255877c830f153c2ae869f0d3a184432d885d0fc2223c4358365039624744af89e10ff6061c1728a9480bb1264326403986ca11ec2b186a50c861a7c323803907da0e3c1e1805d00be2a22258c4b1002a06e461b825104a61b5468b878716a912c63e581b9002a2fcc347844907ba284c2588a21118112c650984b10aba3af40dc801517e6150c27687d68d1f11241ee81b9002a229444e889b113e158c2a783ed0d4e23ec33c847f127a05c41288bf3152a228c2d2873511521a3c2068557102906e60dc87e503721124457892513061fb42a7855d0d4e19e423d8c6308fe23c46ae48af83720ece4cd87ec8373267c0dc891d089225cc27b84f512fd06e63e387cb002a11244cf84b10aba1a7c4db86071a1e037461381b90d4e19e435286430b420f741898731124a15ac2b6856911a60d7c45a83b3118226e445743b387da24f41c7811b076522d62b6856b119e22d44dcc2dd1aad26de27b87d2933f11243c888db12cb259439848f18ad215b44788229141525ce2b18e1712e5266e27987f6930711243f94973836e1a544ef852691a7370446949658ad2203a271c18109c5258e7848ea319b91ed60cb87b491731d8c398856d11711e0e75e84ed0d3e15a43c1864a92c3150c32587630ad227e24afc79910263cbc43b49379aee35e41c58bb8924b16a43768730900f201c3f78695103924760db8ba49217302c4b9876310ed1186491897308c123f63e984f70f8d1496292864a91df1bf478548e18b3e355a466ce9b13d122ce56a8ca915a522c628b83ce90a323f427a89e48127024c5cd852c8bc30f042f088e30dca23f42798914908f15dc21188e28e3b237c38e482f8b46355a410c8b10dca22ca3decac1133e1ef23c5ccaf1a3512be4f6882e804f19f401341738ac61cc435388ff11a219e4257817318c61e2a40bc50d102d1efe35f87308f731efc1c987b8902f142c05f86628dc707bc74986e3156108860238220902b15bc52f452d8d8e14b428d47cf814e05422f0c8e309ee13d437289e488172ecc2f0840a8f830044046479d87c6163a3b4c56d0ad226aa3adc599172a2c8a3a6c961008a1ac404683cd013a293a3a1c3c10a9a20aa1e0c5430b66)) (q (ReplayFast.packedGroup 6 0x14242c0459580e601e41e8423f88ee08fa28cc0050a3208ba292c3ad155d14861c383f08a3b38e47318e3501fd064e0c986b289f3328c78544ed82ca054c48844ad832e03bc02b870489471c4401c449f89fa36721b5c36b09a5125e1b683750996015c3a7841b0db610aa02ac55b00ae01543a7447d83aa0c8a23dc4c9037a134a191c55b0645119e2ac856f067b132c19e446184ce106a0d5c1ab03a910ae1358b3c884f32dc19c42d185a20b8a210c5f509d50f0e42283d0877b037c01c4373881e15c43af876e86d7014433e4341908a0f5219fc36d06ea015a19ec37708560dbc377432f87fa3b92102c2f704090bc617887f2864709ac65c431f832e0daa18ccef9074d0366115822f0342036218bc0470d610b462ac82d085eb21140548b1d01c90bc623c87ee85a30c0c2f142bf86220cfa150c2b106850a7e351879c853b008c0a94293800a0b8a141c55f0e6109f62d1859500da12dc13f426184c2218a132c5a10df508fe2b487ba84530ff4256420b9d660b420b9c25310a905be2ab894082530aa417b87a682172a0c76441059bae3be206dc3430ce5021623e836504c9018629781050cf901560868d72807300e404280610892009c22580d300aa27cc431873080ab150c2b1878300a9034e2e88499045101560c7837300aa1cc415a8aa88073021422585630d4e19e4224802701a620fc013806100721564042856310ce13d4354862f081a1fb400282b505060c5c40a822681a713cc02a8885127a2162030c085004e00e42ad8449021613242258563031e1a7c353867900c234540b9820b02520ad40ea80d3053e2aa45128b6f08760b9438e8cf9198e33f406d816e82e7345446f89030dee1c744b08569127a28b2030c039010a112c08584c9004e05cc10581d50cce1a746d684490ab604a415a80d3053e0b94030827d0ec5082e00285350ab60ddc3688077049a112c086812882e700e4013810b010a11242ad820b02e60a4c2258129047e034e069843b045105ce66587ad089605ca149c3770ab619f4086844b085a0bc4149823f847e218c0b9c23f0ace1d8c0b988ff09022142149c567029e3b5423f81731d8212ba11fc56704c21d8c0b988ff09e613dc2408914841723ac3b189b3076504a615a8250821700e40428449004e134c105837706de04a476e826900ae1eb422582b5021608fa094c57b0252112c5bc42838ab20b7c181849f0d8509962a182650d3e157428e852084cb196c29242458a6a134a06dc31905ea18ac75e855d0a9a244c2798a30810b036c22880db004e091400282b5195a00e4470826509121ae415081fd194e1b44039808484cb091465680db004e0ad401c8ba1021700146538073072a262c13284d30506042a132c1d50ab6094414f81690619036e122800506fa036a042c0850cc5036e2268c0b053a009c122844d04ca00e465682bf05ca036c14942bf800a075448c86d30a7a2c146538aeb09a50a4e2b1869d1b5a09f613e84f310d6219427e87aa84fb2214449888b04fa21f2085c4d30092106a06dc00503aa00e4085855b01b6329c149853d054e0b940fe846704390a4e00284d318e20a0e5828aea81b700e40028267164a32ac3698c7105ca0c04263821d10de04e412380db045e089c33e8085059e18a424b846c84cb20fc2798848848b09141328450848b009c15f82830a86158c1228292857f23842438acd00320b8a132c44d0506302c13280390b321cc4149856d0ad212645ea883885271cc42b5856910f90a0e47188d10ac61a7c1d9865b09ea2b3c4334265889a0a4c0138c0b05ca1bdc14182bf0e62147413242bf8ac61aa431788e306ca284c41f89dd07650a7658d829c84cb157434f85b312c20994507429d8b661d8c4e14293852600e465684d30a7a075448c4293889a0d7c141c5630d3e181c32d82831216236c423852911ee0eca141c8fd08c1094629d8535077908167088c171d360812126c37706de0c1206bc2970646262a013c02704a6009c01c8251053a009c12b8071065e262c18f833901ad08fe11f8a7881af0a74013803901ae168415f832f050608fc149833f06ee0dbc2be80f1067a093418287ad07850cf66658e9f0d150cbe2d08323065e0cd614b8580857f112406b423f971608fa14ec44b01ad0a0e16e82f71c22305c6ab81bb837608165b7829c81af009c1298039004e035c1418251057e03cc3638cad04ae134c0ea8071098e081467542bf8506035c01c8cad1082134a149c4d31a220a7a141c0d70072134c2978027064614d429d82930a7a0a9c26384c9055203cc363825700e214345118205821a13b206bc4210072009c12880d70409094628685d4847f09441d94205935a302c398828311b60ecc3de890f1205035e01c8e11195a07da069c7b51b81018619a86cf169a0afa013c03900c20b8411780270b3a0bf475587290682058430b4027804e0b841178a8d0022161404785a71859009e2b98ddd05c208bc013852f09a6169c6168aea80c300e4251806105fa3aac21d8e151b55018601c80d30946168419e85b708f613e44b185650d1e035c2ad840d00da393c04986f7047e018426985850a7a07546b98205087e01ee119842680c31b84206836f06ee03c4265824d00c20a6c182807b0d99035e2ad840d1d3e0ef406b45b78896034a251c0390552) (ReplayFast.packedGroup 6 0x13ac611802f01a235041aa8d47077602d469b82c707e219442e485ae8a0702d4161c2351a6d034601780b51a6e13ac61183551a8e03441d78d45046e0af46a540d1805e02d469b84eb18460d546a382c701a2341c71e86de81a3034456484390862133c2a0402f89d6308c1aa8d470586350c068809d012e140c671862d0b4a00bc29084d11a8114861aa8d470a42194c73e86ba805f34dc683802f1b4e1b7a2d2c3ab01a213ac61183551a8e0ebc6a283bb18723502281cb9306aa10f46a344eb86aa351c06882c31a8602ac5c980ad19c610f621d8001193910762688b54858710dc068c09d159203440e78d43052310f416141cf813602741aa8d471a9212a4671861718460a446a28503013602741aa8d470952338c30b8c23017234dc0e7809b013a0d546a384a919c6185c61180b317260b1c721429186aa351c2548ce3017234dc04d809d0c2e308c0598b93058e073c644845e839f07fc104820309d6341a068c3551a8e352416380d11a86073c611829119c602cc05c8b931a6e00ac2c58d45075e10741248a528b1702cc5c9802b017234dc1aa8d47058e140c1f78a530ca22d542e48a8703fe080c275450386aa351c04e83ab0776249c6a0429185220b1c2428b93016a34dc1188d310bfa194c3288e7d0b92140c1968d448a070d546a382bd0dbe341c6f581ff01050af61d583bb057a0d446a0448586aa351c163809d090a194c33783ef07560ebc1dd8d451a823494781448580b605c416383551a8e39f47478d29022635b408d8c5501961aec1c0c6031a810a466a582371a6e02e467182c706aa351c76486530c9e0a440ca850309090df62298f0285230b1c73e8380839f03446a181cf1a8a0d340558b9306aa351c163837d052235021bec0310a4a0eb4329863506d10a466a280af01560d546a3829109a200be5c98b55005e341a148c34d058e18e20e7c3551a8e0b1c55080af1a6e027411a82371a7e352c0e783a31dd21b642c58506839f02bc69b82311a6202ac5c983550522351a068c3551a8e35240e78d4506a6034461180ab015e2e4c69b8237046217f46a58d310ca60af4747829181120f246f58d4116aa0a42068c0d10b9e195c2fe40d19a92073c6a28353012e0df45c980b51a6e08dc1188d4b1a620af41d58de30dbe2f2c6838c5501a206844fe437d839e35142d28d3701720df22d2c353058e08dc2fe8d4b0ca60af474783ab00ca0924543437d839e35141aa8d47058e0df42de85c5032a195c6e1437d80b60b1c1be41cf858e17f432986511d1e19240e78d37015e02e405a8c2317260df61be8d28839f0d546a38235046e08c469f8d4b1a62175c0e7845308b2169466645fd858e0d541fa8d468baf29446a042c78bfa02742eb82c68c37090c69f45d78c3635241aa8d47071a2e4c05a80ab016634dc6118ce30776175c2d7461b886e17f61aa8d470a02350c05a83871a6e35042bec57d0bf708dc6a5457d8afa352405a8d37046a3c1469f457d816a34dc0558c2306aa351c0598ce30afa17442ebc5cf0cae12a41f945d186aa351c04e83ab075e249c6a2457d808616bc1d583af1a8a0d442be8379085a31522d7c6df1796341c62a81371d3115f638a84d11a0d13ae6f58d3086ab0d542858d4a88f310ec6b6437d887e35b21aac0bd05e308dc69b42c79b7a3502131cce3172635b408d8a4918a9083e0db8c1e83d3083c68285fc81933744064866b0ae216842c082e105e225245af8dd503d2175c37940c9819200546e842118afe0a4c24c82c683d3231c2cc866b0ae216044418949019228040e581e905be0b74178861b06a907a62e8866a81930324441866b0ae207a46e8837d0de6199c34f86870b0216842bb84c509fa1a6427582e5117a188a0f4c9490afa220c0f4869f0c4d07a644188c70d46302c0db824f075615dc2fd8607042223dc13d82630d1e093c31785f90f8a07a408d8a8508f216ba351c35505c20b744a48dd5118e097c178888311ee183c347c6a90c4f386c6e845d795ea06dc463457d800a0bc2014c02918a1115e5c68cdf1a5634bc0008c9884830a5c22b8e2b131508ae2b9822b048206f40fe42418ae608ac52b857d0ae214d426986130b56175c1178c510c4e09044cc45d78ae6295c2d582170b8308cc2eb422b8a6a15f411584d3044e2b5414b85c105ca1434556422b8afa134411587af0daa175c11885c0845708ac28b83d48cf3150c33c88d10f4518c6462894f036e24021a5c34b0762391c318807e8d17004469e438b9b1e2f0c1c58d888c371a54127861a8c8f13d462b428f849e06dc107828f179913962798c1882af055c01c885a833b134c263886e82af216c345819d02ae1bd443741578b3e06f416f81d51aae055c78684e4833b16dc33c86a50d061a2c37688570fa22174323819d04ce20644738858833b3c2c0ce80188d1720b440181b30b6e28f430786a910b619e62ae86670a9a273a339c85909e6213a272ca2509ca38c41d3464791a21d8c42e44e589ca180415644e589ca1e9c00a44e589ca02741d2462b904e22340e587de89cb289458084d10b6e1aac30082ad0c560d0c4be89d3117e26c427289cc8c570f5c2a284048beb0ab4162cb550fbd055e1d3802302ae0b1400c45e3837e06f43a745e1935226ec28d45b795f212644ff45a3939a274c27e89d08a13)))) (q (q (q (ReplayFast.packedGroup 6 0x1144336813719c62e4c0008d4707963a54611407d809a00dc1a78379075601f466680f7004203040658c9d069e005c35583e514a235146a48abd08b21764735864902960e6415b81fd09cd01f601b804d148900de0158d4700fa112c01b407d889600ac6a3842d1a82014c20f8017005e1ad45c9803115c216f42df8e390c6614ac1b38d43000e10fc07f8c9c80a700bc1c68d97172500de2168d4101ba005c1db83bb0772308c51f8b93071a1e6c05287b28057142c28b82f11a95005e00b8d470056338c089802f097606340af8d3f048608d46a585111a6d005e0158ce3022600bc0408037002e062a01bc037022628fc0158ce302ba32740898b93022e0bcc62a4017810212940298d43006e0fac0158ce3022600bc56481810106140400b8bfb1df60eac02483ef1a8201f43294017959200bc089802b19c602040c080168107005c7364081806e044c51f802b19c600bc089818d02ba32740af818f006e2e4c08b8c550f4e3aa2029c037022628fc01b83eb0056338c089802f15922e4c040805318aa3aa409a808306a60f7c00b815b1d01020e1e68bf080a7014c5c9408181063154029c117044500de0298081193a00dc6a08b93022e3154041c42d1c81014e01b8d41022600bc0294081887e308c0158ce302ba044c0418a4918aa00cc0408111001e0fac0178d43013235146c385e50a0102660158ce302ba044c62081110046003c010802f013234fc11d8d3103fa1abc0c5409982ba044400d83290c421bc45bf85570b360a7a041c081064600ac671815d022600bc0c583290ea234fc1528acb04d208ec7878d30810300bc08980371a82014c20e802f022600dc6a080531a6e0fac3e8850114a217ea033ce3d00fd00de089802f006e0e340388b92806f308c1dd83f10ca2172453b402b822600bc0158b93006e327408a86b518a900de0158b93022600dc6a38065805e014c6a0843f1d32002c6a18a3f1a0e34dc6118209013100de0158b9302263a5a01aca3f184500ae0b8805b1ada10fc02d817108f2352408d8c551ada032c0898d4300563334079841f085a0d846a08e5700620d240778197008a308c1a58cb5077635141d583a11a8d00ae02d8171006a046c62a8d6d0196044c017816318820a9401b802b184500de03a80f9042a1e1477a8bee8057350c065802b006e351430180671a820cb41d88ae6806f058c065802f0c06019c6a08a8f0c76172453b86a11a8d00d602d817108f2046c62a8d6d0196044c01a8c2300ca0a541338037146a333203ece7d151d00de0a2803680cf032c301805b087e395a032c0351846016c0b88479023631546b680cb0226292c62080378702333469f802b1a920d2c6a2823b1a6208d41218d370a1e352a01ac05b02e2046c62a80451ada032c08980ee805f025c04d802f0a6601946718035184602ac5c980370226046c1318c55008a12b201bc035184602ac5c980af1a6e00dc6a4806519c60d546a382c7046234c403e821b16aa019c5f485c480fb00d461180af1a6e00bc0d681fb05960b0a01ac0371a92019467183551a8e12a4163807d07de194432a85c90be205e40bb807f022600d40158d0717260ed469b824b010501f61aa8d47077617446a04065805e027404d86170172308c69b806518aa02d42f3807d03fe080c0688d31199a06b40fd80c514a901f605a85cb0136027430b8c2301662e4c015807d06aa351c563845f010235046a283ab1e0502d60328c550136027430b8c2301662e4c01b82c71cfa3a3c6948117193a10fc6a181cf065a082a032c09b013a185c61180b3172600ac01785330a7e0b1c1aa8d47012e2b2406780b500ca068c35e8347038213440ff8d4107762b1c31b836880cb026c04e8617184602cc5c9802b017234dc1aa8d47058e2d546838065041216fc11b85c91a96117c04082bd1a8902d605c8d370136027430b8c2301662e4c16383551a8e012c0268b551a0e350403282091b4e2b1a03ec453006e0b1c0ca8c23016a338c05980b9172634dc08581cf1a8610fc64e807d1a76333415782c3846a34fa03ec02b0bce17a474785cd00ca092403e42af855e00ba111c43f1939082e2c58d4482170d546a382c7006e352424186710caa0fd205ac3551a8e00dc6a4802f013605c425480b51a7e088c64e84830cde189473b85f3191605dc62a820b1ad902d601b8d4906aa351c2548171032a308c085817702f20c5469b80b5172635b421f84851a85042e01b8d4906aa351c163810a832b0d546a380371a9200bc04d80af015a34dc67184a90586088c69f831502f217ac0ca84828447035414a81110906044c11142c386aa351c01b8d49015a338c25480ab058e35b40bb8a9f0be5082e09b8ea281a300bc29e85330a7e07fc101820a806f0d546a382c31a8213ac01b8b9315c216f473186bb01a113ae2758037806e034621b8d42806f0b0c6a080ab184600dc1aa8d4707761aec31d85c901a113ae21d82c31a820d546a384371a86027404d8d6d0c2e308c1dd85208417082c69842c3805e0d546a382c3086e10ec6a18c9d0a0615f45c980030bba13aa2bec0b50afa34da281c1131e12044c0178b93022e3154067860289d72af41578ccc858734fc04b809d09d6338c31682c289d734fc2758503172513ae1aa8d47087b10dc21e8d4281a302ac03f8c22805f) (ReplayFast.packedGroup 6 0x1fc2cc859f025a01ac16f8a1501122b6c054407f85be15c42c0839d117601e403f849b0c3d01fe03f839f1176119403c82df010237b43a7869301160f5424d884481030b7c1178a67011607d43a7407f91760e7c1ce846500f20b7c010800f04de19fc6428de10c52187c044822f0682355c2d08599028e133c32f406b85be28541e140678606099c16040658396001a031c53b099e10ba029c54d05ce136a021cce7178500ee11c86c4806f0bac34c40338a8e1822018cc93170a046466c402f989e317c0f08b388057001411740178d9223140e58980800f00cc5c980071a82005c1c68080802f00dc62a8033172600b400b80310bba170c5e9400780662e4c016800719c6000c6a2802f14a2352c0158d4700621764121823d0b9208dc69f8d311a6e0ca412c81ff042e117c6114033800e338c0178082805b00cc6a1800719c6000c6a2803718aa005c029803b1b922e4c280802d008500ee0298d47000e338c01984a50076049c032403b80a6351c5c985010075014e0038ce30976001c671803302ba00bc095818c8077001c67180031a8a00dc62a8017005a014c0318d410b8a195c1f783ab075e39fc611403380ce00cc0018d451a8601fc2ec864908ba114c01d8d4908b233340038ce302b601ac0a9403b9a86000c6a28c9d006601fc2ec864908ba114c0038ce3005e058401d82bb1a6202940558d3f016a33340a981f1001e008c16e8674816b00dc62a801705722a42055c3e914c500ee6a180031a8a0d3464e803300760e0c03f85d90c920e5c27f8d4a814b001c6718161005e12d204cc2cf03f901fe64e803718aa005c762403b806e315400b803a80cf32746a180031a8a00dc62a801700ce00ec1964067806e31540198c9d0186000c6a28d43069a005c280850b1a9603fc2ec85df0c9219041cb84ff070500ee31f85dd1d8900ce0198080806b12dc5c740338756000c6a2800719c60ebc1d68c231cfe3502003c02f005600cc61180351a82001c1d58aea800f00ac0198c23006a350401d8c9d000e019c5288d4b046e08f469b80fd1a61019e01580331846350c0338501025e28fa033c00317063512003c02b000e351c254865307e500ee01b8c55000e00ac6a384a907e639243294035805600cc61180071a8e12a40018d45002e014c40040079a9210dc003802b0066140436a8c22800f352421b8d430006351401b8c5508760cb404c8c9c8007019c01a8c23000e338c01b8c550066000c6a0803b002e02941d580ab1726395c5514067800e338c01a8c23006e315401983d7002e00bc21f8031193a176433285c9094a03042024035806a0f1c6a3800719c601fc6a484a90756019c0ac407f80fe01e401780a902da34fc06382351a6e085c3e081f680ff00d41e38d47000e338c00b83e11a9201fc2548176813337646454035806a351c0018d41002e0e545c98ae100ce16f203fc0670bd500d60038ce30d560292003c007184600d41eb83c7040100d66a380031a82005c03385bd15c22e4c09e803480cf000c6a08e631c721aec0188d42806b00d4003c067000e00ca033cb93006e31540018d410076005c0338e5715460eac05a4067806600dc62a80031a8200ec74183ab013201fa003c13d1d2d000e00380031845010e0fc80628067351c01b8c55006603140218d4300ce35044d18f090006338c0978d45193a0ebc6458ae300fd010e01b8c550066005c21f8c9d0062030c2ec85c90ba629dc03f80e71a820eac20f804314b9019e1dd838700cd03166a3803718aa00cc00b8b93154a35040628aa3075e000c6a240c59a8e2e4c28086ab1a8a392c04cc5cb1cee00c601b8c55002e10fc04c4007805e366a001c6ab0006351c1eb83c5014a0804671400380062e4c066844b1e11000e0628d43006e315401980170006018c2f485bd0b7e398c2e4837f000e033c64e843b1a9200c467180d1199a3bfc03f845307560472018c4a9006103466a180c5002e00dc62a803300c616f4731837f000e033c64e816300f200bc09580d107c602a2068cd4b0c36162417840cf802e000c2ee80fe819b379461180c506a2350c01780430bca0de41d5803718aa005c0978c9d179614742e340c586a20fac01b8c550a02010c73a89a31e12112c1bc8c2319c604bc1d58bcb1ca2327205acb93002e35045528d4707ae0802055c0c10b9639dc05a80ab199902d600b8abd193a04bc74b40ab806e315400b802f1d8a32740b186a0814b0f5c01780a501561012052c03718aa005c66680c5014a2e4c01680cd0bde17b47478e6b00c6052405a8e56819b0f5c00b802f02ee129420240a5999a0f5c0178405014a2b7c61140c1806e31541d583c71796308a05ac4531b6d02ae25280ab0976338a055c03718aa005c01781770bde1a8473b81630131029601b8c550066129400b80c50976338c0bb8ad70bda07fc73581490676114c15b81ed07421ea469840999d8a3272041c13d00e1014e57089870a4900de000844d05e500c600b8a7f1a5100060008d41006e11443368137024a338c5c98c9d006200046a08053010300ac6a340318062005c01780630b7a16fc2e28e631c7218cc32b8a61000e0da41d580811a8e29b45478d42810310f47648d488003000401b80f680fb145c20e4001819632740668ccd002e2af42ec85c9006e37bc1d5807d1a86)) (q (ReplayFast.packedGroup 6 0x38446d40ff86b609ec40940fd81821dfc3c787990f2a13d422a4017802e2232063c44d018d005e00b8006818f00a4017859f1d2e1302035c4d106ba178a016c26711dd00a6247848d0a0e00b4014865901f900a6014848f005a01ac25980c718ca040c07f8437089a0ad41c5885a81ff11340054081889a0202063c48f091a167c2598a4280d7123c24684910c3e154c2468491015100b604389ff0b3e01dc0068073012e371401680050ee609042c0402d810e123c0138285001a157c00e8075038200e43ba877b0eba1de4399874b0a8e01aa013c09700ee05cc006801d0382009c3834029805a028404f8097001a0074043848f005203fc06381c1007100a62478097001a371400f801d08fe021c2cf81d5005203fc01c898d0b6a320a07fc7750ef613f43bc402d89f603fc081848d0922187c0898115111a021c4ff8125086e00b426a8d85022e360a092c087089206aa08bc6c718620ebc43441138226326a08ac51701fd044e32c80fe8207021c4ff8039020608844dd82408207040c248848d0c3d040e043803913760884089851709a238c41f286b9010e27fc64d81028227021c01c8e3107ca044c4ff80870072134428b89bb04420cdc08141138926125430a410b8cce1a7c303827b0a6e236c3b140fd8b3e03f2080c4fd112103fe2cf84fb01fb12cc28d40e9819e38c455c40c7800a18a44ab4087805e0ff466b8086815b1bd46e740a5930a23244a986951211023623a81e70426247453a4087805e316c1fe859f010e023447085810a6a08ac2698bd1014902360178c5b07fa167c00280a5015a020c1f0808d002601fc1d440ad805e167c1fe8c5b00fe0e6a043c08709a21042043c087044a031a043c59f015a1602017c59f005e13440438411148e160422280ad8456031a043c02f0202167c043818917ba109c07f8581066202b42cf8087084e00bc080818917ba03fc6ee8e31181a160419884d101fa03a41c28acd0976040e364810281d3021c017810103122f7407f8ddd01fa167c2138e31181a2d7c5768acb0b020cc426883fb01d2146c36483e702070d0c46885bb0ec6272207fc5710c02090207ec88d010e109c5af802f020213442cf8e310976146c27d83e701f20d0c1b184b081f326744e888f9128622fc061c4c50c8d021e25d802f0b3e03f40438aff037a07f40618553000a255a061c087000a1112043c02f0b3e03f428d8e3b020213440618505088a38c46368a4707ce03e415a80870d92271c168801481f314140b8818502fe03fc22d86630b521c3c46887450e36122c3a98285049e14c2061c59f01fa146c017810109a2030c71883e701fe16a422780f881ff04fc1a140f981f2216a07ec02f0b3e32dc2c0821f1c0103e60e2867881ef1dac39787590e7a11dc4ca40cf957236fc06740e78b46274c4d883ff1339039626284f308421362017c44d005d03461718580819f0d5c26940cd97ae287405cc4c709a501ae27e84c50aa213cc11f8e2d15620b94175894703d623744d3402f805e3994035802f1c020014017859f017201c44c5858080d700bc1948333019900be03581810312033c038802f00723b1c068898b064103463d382f4819f167c1928331066903362cf8334805f01ac0c4807108920bcc155802f0fbd03160508506815b34b405684e3154e30a2056c56f064209f2035c59f00d6146c1fe80391d2e0fec174818b08b6057c15a898b097e0a4c16281d91d362372035c59f018614140358039002a3b1c183861706820cbc2658ae51d7101ae0628403015a02cc15a806b09a616142088ee903aa1b245aa88c480d7030c2cf80c5015a1414265806b065e000c75c406b94a2031420180b3056a03c422482ab00d50316061859f0266062a061c5531d42062a060c837101a2bd4447408789a2020615a834280ff121c260406b8206216a001c06b00fe15fc06080030022099c48880810182004403f857f00d6000c13381650b3e166409680c3108a0f3200cc55b18f5000e03f806b0b3e030c2cc812d0182021c001851301c9000e03f80c30182004c00885a100d615fc00c8e71122214f400140878136021c1a040038006134a060c0c300d61e7c03f859f0b3216842bf806b0181030e0628ad9019a01fc28980c507a201242bf80c30cea19fc20a84391d210336035807f0a26167c06280e507a201242cc812d0b420c3c06184cb0cbd031603f859f00d616642d0857f06ea0302061c07f0a260c6a060c019025a105424d839f1ce219745ec8a1680ff01fc03580c109a203141e640c180fe2d7c266838f0007005471f80c1055a223406181cb0005031e1fe84d107aa011c39540c5862e0f4a03fcb5f00fe02d600a888d055a030406181cb0169030e00a8826818300543ef40b583b2001a03fc07f016a099c2658c70816b0c6c2ca806b079a134c2c283d5073a0064738852f02ce02a404181f7170101fe03f826716be0fe420080b51982134c3c2852f18f502d613385710b0228741b68375082a32fc23782c9029e25bc3a7407f8ae201ac74d807f016a01d40a680c117aa211405240c180ea118c2b888450276156405240b580d611b446e830302da08a4052407f9d361bd400c8e7106b201fc46e40ab9c3e04e402840a587a20394041c0af19510206232801880d715c416f806b0b0101fe14c813a80d7) (ReplayFast.packedGroup 6 0x15642b7853f04b614f413584d30a1606cc2c88d9f050e0a6c5ef835d0d7a050c61e81270f2d02be2cc8e9b00b716e42ac847b03fa099c1818bd5005310ec15340258b3236041c280250026066c26384d3038200142b78580803b003405484891b021664422801d03360e1435580250026131c1e784d30112070200ec489001a02a400e80af108a016c014817d08a100a6244800d015200740578d810c2e166401480b38ade02b614985808103102c1198412805315641338303005231ec0d381d480b736042258df501a60c7c1d4401f91aa232c45b816b114d007600f87df001a1224422801d003e0d0419f84cb16fa101c3ee87cd0fb62dc43e4401f801a122442283d5001a1224422801d003e1da46c0835f06e21344265833f01922df420380f10ff221d44b58890803f003424488451b0216642ac801f0c3e14346cf858f015a0f3c265833f00a710c45be401f803e00342448845015216642b7851b07aa13ec1ba837109a2132c19f80c9005631c420d8e4f0f6225bc0e18081017e016c02980f9036e07942fc87168103070c01580c90166014c04081b701f3137c40740819b9a0202029c7f700a61fd207bc0f91119007e00f885a81e3187c015401f801a122442283d5001a007c265833f16fa101c4018857105a2dc442c401f8912211400ecd8100063b92006c00d003a17542858594803b1c0c23886f9001a1c1c3ab801d0e8e1d2408d81d10e4d00765d1800d0e0e1d5c37386eb00e6007400f87610e2615341478beb0e3e06cc06dc005194d007e12f84090e161c02006cba30dae11c404b8d8101c21014006801f01e203dc3a587330ee21db43ae87530a8e0efc214876508961b7200fc01d03aa01e42ea8d130a1a3adc01c87710eda1de43ae87530e320e4c1f68c6a801b1afc0028ecd012e00346e28073174600746538d81080a007c00d85990ab215bc26684d10a1a3c1c2c8858f01b60a1c218854081e3203c39f877901e2265207bc0e10e7600e40d985b30a9a03da095c57912da183c12f827b116e06dc479412796da1e0202bc56f144e156402b874f0a82067c63d82a708863aaa092c3a31a45039e073888c82372e8c39c4053898a014a08ccebb1069045e18f874c822b13c42d681e103be312a089cbc1177d042e51e88348207156c2128c7a8153360424480a881ff000c18f870d06e200bc3a68eef0f3d03f60d980dd094503c60d98038805f00bc43740e58a5e094201ac0bb006903863d680c8818f0a2446640a389fa1a32043c0a3131d02062348b84809b15fc0268045035e08ba03fc2b50611016658a8038805f000c30640298b3a3c7a013c087004e2384017859f00fe2b3400283fb18d9009e04380e10072133402c8027018e005401c81b3101e02040de81bf0052099c2b98b250835031e013859f005e0384043803900b2031c04081bd05c2330c12981fd0aa6255a063c02f010e038402c80270102061c1a2408194d6224c3fb81db10cd00a64498af51071009e2cf802f0052038404087b100b2021c53580c7004e0052063c08701c200e402c880f005206cc7558ba51049016604380e1089215a402c85770e8502160fe895681032f5400a8f1f05f22cc202cc569010e0384224808500b2009c04080c710ca208c1b2854f16220392063c0e1010e00e4042844909a201642b48027010200543008e3f098a031c3e48809100a1ff41c983650396354a063c0e1002a021c01c81b30a9a15745f580c7152e20ca063c69f0cb61a7420486e50b2e0d9440d408190a6215c40186911031009e04380e10072134401380c70052167c2ac858f0a160204339885713b2200a040ceab06f6020202cc85f10e221b4279854d098a0e4c35c84fb00b102160708449010e021442f887110da03f443b4085810e038404286610d4e246a042c08501e20d9442e885310ae03f61c98b6b09c903c643587d310ca386c35286830392300a042c0850dca2182072c6e510f5021627986e5010a214a070c449010e2234070889110d2216c43a887f01fa0d9427289f50d11038644a885b0892031c0438d81074a11343ef80fd055603cc3cb805f168103062a884fd01c9024e4e889c7082e19ec4e94027805e00a401380930a2e2c8a049c0930d56031c043859f0a360ba40678ab90026023c12084b9000a38c2049c029005e167c28584c0804f113422480c7010e00bc01380930ab60ac467b8bbd196604640608d850f123cc426880f100720452060c02f0126156c1588cf7018e2ef40138cb30232021c2a285171b0635a40708233007238fc0034093805211240138c7f018e17fc043859f0632030428584b90d720014079855f01fe00e40d9810301260d6c76f82b518d103fe155879710b62cfc02f87de818300a40178b228127030407e82ab18ed009e1798449018e17fc0148087005e167c07f84b916de044c01c8cad022a0ac415a810b169e305c7558a8d004e10d404984cb06d504561558c68822717fc26884cd086a042c67b8bbd18d20d0c08d878882170a2c15840ff8892110406385ff0052021c017800516461d6c2a2850b0abe03fc01c81b3099a10d412d81030f32204c43b82791101040e085854b12f231d427a83c081ff22344488895093e03f6448887f072621a2070c7b90f85030607e855f018215342ae869f0c0e03fc08583c111c6))) (q (q (ReplayFast.packedGroup 6 0x18c2b1869f0d3a196c6d684230079018e55f89ad111a22542a88811112213f42628e7b08ae1b04139869680931f7c2b1869f0c3a196c410842314fa2282023c6d5001a08ac45581d900a600542fa400d808e00140068642805722542a8810100c50036015804d195a009c0068005008e01244c985808093169c03e4047804e014c015857b0b3214542bf822f14ce07ac74d85130daa01340418039008e32b4446804909a614ec29e891905ca02640fe819d08de02040494049805614542bf822f009a32b46ff857b09960124575841b04ce2c12041c039111a1aac04184d300922972041c37b007214f41488adb0f4a21a4060889080fb020c575402b80a60ab40ec808f00fa2b5436a802a80fb009c01c808f000e021c03e87de812b145c015407d800e22340e5807d12fa26041f68112811f11ec0eb8053055a00e4034c62b000d018e44a89171095016e0e6880b090224e401b892e80af158c34f8607102628f441e40539a260b842d0805700a6016c17d833480b7094c034827f1bbe2e6a029c25300ae016c2d082e1013a014c4ab81fd0022023c031406980ae016c12982e1012a11ec0548069013a0212054c2e1045629a2034c05704a60b8401386b3080a2a5405880d880af01a45b0822b00ad01a60348ab3012a16841708642812b13442d38c3680d3377c2d082e100d20ac42c08ea10d9501a66ef87a7068a057c5af831080af094c2d0856f016639a2029c22b0b01013e2b58a98807b21cc43b8bb510e100ce4058a2b123e07a441a400f8b3202a42ab800f0422355a007c0a9004e003400a8069124225644b3800f0e6e1c8c39980330e31005e1b780b8801f155c2b7840d004e0034685804f00d2360463680a9002a003c013844b085a005c6af8052801f009c00680a9055a005403485570ade1034685804f1b0231b42cc844b0f2e005c01e8057001e03544c480950996014a01ec10b032638044ea8b551675005e01e8e971e12005a02bc43b0b260442027c0a9004e003400a840d1b02155c2b781a515da353c718804f070a112c0c782b300ad034e00a801680d30dc4013800d1b022d0c0348c5d079a0f4c2008e6e8153112c06983710996134402c8377012a2d7c727870708ce0ac423582570151034e0698027024a1414033855718ba0034103846b0136049c5a1840d004e003428284fb0a1604a42698039098e112c07b83851d460a82094c04b0251049e4228df4824b16e42cc812505f209da092c1250baa081c0138d110b32155c6c08a3b08d6103430a8265043204a42698039024d04a62b7876e824f133422582b1058904962ea82070b721664092852f0b220bfc6c0846b0896185413282b10a5a133401c80a8824b1754008800f04e2262208ece5d17d61ef4398411b8ebe0c12033c2dd0c9a256c17c805d0942054c6378066823327dc48081ef1341042e61e81430f2d040e026845081f3186470e40f589ea097c37140f18aba1a7c3038a3d106503467188aed024902fe1ec829080cf05540a9800f00cd011e15a80f3031e008c02340bd804e003205bc28913dd02ce5ee8977010502be37a802e815b37ac708405b804e305c17b85a11c220b742b98253152a04a40ad8ddb08e6185c13f8c371c76134402d850681571a1432240a991221fe46f9883a80df0464405406988961ba40b740678cea0a7416b40639d7e08ba00bc2ad002d01360338005089601340e9858080af216c0118680809b156c02b840d00ce35cc0868edd000a01342178063045a0932026c067000a16042ad8057081a35cc0868edd09922e7c077804b0099019e29a8ac3089627042258535158601a4037806680d308ac2b8855b081a0e9c5128353023a147c4ff8c9502820d8c2238a1b02ad019e4c58297051a16ac31e80690b81015e02b853d1586112c135806680ff03bc217406781de2d0a02bc26b00ae01cc29c824c80af0014134826709a2329a02ac51907a9014e01c818f056a008c0038cf519b22dcc67c8c1503ba0ec446240478556311a020c10d04d600842ad807e8047176c3cb401b9c160b34010801b00461064007813713160152012c10b1015007e24c878d19dd003600e8d810b3215640128029124e003424c8cef17aa1e32006c5990ade16d400e800d0052134401c835f091215bc02384cb144e093465681ab03ee019c020817d1e1203d4155801e808312242b780290996289c00e800d09a2093465681f700ce010200fc115003d011e0068d81091216642ac86150a1a164418180418b3215bc0684029815a288c2868025003a02b42db80ab036a126451184fb001a34440298029015212242cc856f099a289c02b81530bc6011c020804b0b72205c46e80af0b020b8c0c18450815f12643d8817104c211fc225843b015e102c11a8548815f1e2446880f705a608344e240ad8b3215bc17e8303015902ae2638afa8053344426980ab00520bf42cc80b280531564269853d1a2200a40da40ab8a7a15641818103054e2dbc2b04053815e1564029826706060b6c08186fc80a7014c2858a2280a700942ac848900a605440868b4f19de07c2029c55900a6142c2cc843b0b1d014e006801d004a156405b82fd0546142c02982b5027210aa029c00d015202c42cc85590b1e0ad402984cd015619f2029c025001a007402980b7815202ec05e80b70b32) (ReplayFast.packedGroup 6 0x1f82034c069007101ee01387d880f30d8401d403580c210dc01a834280d7155c24e805798da007e2ab8599017a15c400f8d9f1c320f9a024c0030075010e61d8d710412349a014c0270052011c064801b0ac61a943418049101e1c8439884f5008501262b186a50d061a7c30380c9008e275c398804901f62092024c4f50f8e1fec3fa88e70fc9010e00d880f18b2010a014c01b00c200a402483710e1a39bc64b851701d2365c02b83bd0b0a0ac40eb807b000d015e34d844b0d15012600d81b8805300542d0801b001e264404d82571736146c13280bb007206cc5768deb005201240d18b5f04e100a65af8028809300542af804902a6071c78e811c8077009c01d884310fe01ac01d895d002a158c34f8833003602bc05e855f00ae192c43e84f50fe101ce00d80af01fe0dc438680ed0f3d015e064826106e21c343cf804b00ad01ae43f80471236129c44040699ade1c4201dc03b004e21e2031c1a115da13b201dc809094a21fc01d806300d20a0c064804d16be21fc01d88810a9603c40d98057007101a643e84f500a61fc2031c87f1012014c40f8ba50fe206dc3eb4061804e200c42d8063019201a4030804d1031018603180c910b6158c34f860710061bb43f5870d01ba018413d4069974a03f4568406390b6006c2a185a90ac61a7c325885909ea1faa030c1b70fa1011e05e804680bb158c34f80c900b7150c32580558aea15a4293880e808f005401dc053017a019c0238557040e00ec6c0850b0079010e40784f500c2225a01dc03b0aae019c6c08043008e0f340238067040e00ec2ab8d81008637d404687b11c9e15bc1af836d06ea076401e80550996134427d855d0d3e1a94303865b0d06018c12d805d00b61cc202ec08d00ba1cc2031c54112de10643a7405d80ba1fdc3f886e511d212ac0524061901e203425588d880bb13d447b880e80b71f1c27a87dc80af016406f84a306e2045a02ac54f0625012629b8ba501d5011e013803b00ce1ec4130803903661cc408e854d1159010e2b78105075100f62ce859104ca19a201dc49909ae017451a85571da900be41c84f50fcd00b640784f50fc500ae0648c7509be25e2014c40f1c622bb406887cf09790076303856d147a2ba200dc6ff0003014c000801b0052009c029801d000213340de81b3005e00ac1c8803b111a204448389ad0a8e00f4305860f0d0a15e4021802d13f613cc519402d9122139401689b4808726ac4d784e5134100f62a38a3d135626bc4d084e509e602aa01dc3910366246c34f86070b0e009401d8275147a14a412d852318e203c4769883c8077150c4d68791101e1ffc01d864a805f027c07081d5061a00bc2a1803d04b60062017c88d0e821dec3bc8733005a1d2a015c029004e014c00e8001036601340648abf0056096c135806b06f600f444a888d102209d43058683020200ba01ec9ad12361a7c303864b04ea203c3ff803b89e621944a88935006f13f401b402f8aa2136426e84c5101e26fc01d89aa8057007400081bd000a075401484cd037e014c20d80190af62e2401585e118a100ae5d68084805300040de81d500a600340008573005d0076015800109a2009c014801d004e014c00081b3005600f411584d1099a06f40df8005009a289c06486770506015c021825b083601cc03c88b11d99010e2b1869f0c3a181c13a880f00b624ec27e84e116ae24c201ec02b04560004017c4cd037a06fc017401d805608ac00084cd037a06fc00e802f964a118200ec8111076014c42580010366223401584d1004e0074515802d005228ba016c5510145007600081b3147a18146d6888d005608ac26681bd037e009c00e8a270cee2254448890510fd00ae0298001003738fc006c2ad002a01a2004c92d0396229a000c03d001a21340298009002a000423d81d5055a01a2004c053001a00f416f80470002134c263802f0a5e14ec23d81d5045a000c016878507f20f3c045867d0036010417282df0012026411382470055006e00084d3007a0b7c116800d098e00bc02380030a5e11ec0ea802d0f0a0fe41e7808b0602049c079813900c10006006803d05be08b40018053004e132c1b6837106ea184c32e86ff009209b41fb8a4503aa006c16a8015055a276c5bf888d00023a846de84c3008607743ef4049801a0dc40138451004e014c006803d05be011c116837506da197402486130996000c02a8b6f02860ab424b81f5018e06c202ac02700a6003401e82df008e08b41ba836d0cba012430982d905aa07d424b82ad02ea050a024c2df1062116c0c884f906020b52023c2551b3100f6006822b00a6009c37f803d008e012401084c90b0a0154031824715aa00143b98e37035a1144219843507ee01f45b28143061600540b88997126e039a03ec2ad00320b94015c02b043a2d44424402b80562232031c22f0afe146c5d383d080ab00f404a4049807a036a023c00d04560dc402a403d8dfe003402980730116011c01e847b09a6131c33e8063009a0122031c52f0a7a0e1408680f8809300f4269852f0a7a14ec23d8053008e1bfc01381d502062d6454d8130807b0014013800d06e203241e485a70996011c039833f06be014c36a80890dfe08ac2c085090a2a299c0f58e9b00320b9430c832b03fa0c340b4816d02be36f4010846d07ee2d642038049022a)) (q (ReplayFast.packedGroup 6 0x10340078005002e00441b880df1882292454e8e45014e39541e94011803e002c3bb800f000a047c0088377089203b402282b105c6292c0fd806d0a2e0104017401f80161c94065867d085a134a007c00b001e048c158400f801e002c39280cb06ee19f43bb801f1312047c0778109007e0764015403f8b420afa015c30b011a06643c5401f80161c94065800f06de0ddc3a7867d0a7206a400f8a4902f604842c0851500432d54046401f8a6614e40848b02801f002c065844b001e3bdc138400f80161c940658245086a19f4022844b149213240eb8cdb087601e405384c71cb211242c083d314061684069400b889600fc02680b300160dc41b78f0908923b0c0158021001e007c12080d70ac900ae000807500ee025c0508099013a01bc0628c17080a02bc0048025005500862ad833c80171034026855b0016010c269853d048a00fc21780ef0b4216040868021063a01ea021caed00fd00be02b8d61176e1b2405d400b88920ddc008803f009a103400089d7008e00bc083800a805f1034277400b80060ddc00880b3002a07ec0058e970a2e014406e8013004a2c840424013805e13d4006400b86ee00440fd8041015e000400180130166325c02e800b00a2010c286802b01ba0094006402b802a2f845d484fd01490036006802a8087002c0fd801504fe0f9c04280491642010c0f780331ac5002e000800a80830fac64b80588017002c6168070807f0104224844b0166016c01f804b008a063c011805f07d6325c15a80ab004a2dca02fc023031e0ddc15a8cf519f62dcc067803319ed0106020805b8e1a1124225804d0006008c0008059010a022c044803909ee02445c3405981160024044404196f6112c02040579afe2efc0198d84808f07dc708403d9b16363422c8cd08077063c159842d017100de1c3806080670e24030402580be018200fc453074d007620a803a801f15c401d400d8a8e02c2001c0270146027c0648015081e36ec06e800d0aee000c0248793015e0e4460c86891bf63aec016400d8072000605e80b50dfe02f403381d90002014c0064001805a00540078547015e131401385990192155c000804701ea00ba000c557010a02bc2628001036e007404d8059051e030c0f4808109f6091c51b803d07b609fa00ec0af0b32155434a860b0c0a1a0c3088e0705ca3b3c5024001815e1664000808f006e016c04a81d900ca0ab402980930d2a1814308828105ca00542ab8ecf0185000600d80270002007403e8063049200ca00ec01b001e00740308015077e00ec00d806a8003006c0308027001e00540128001036e018c02b8068800302bc00d800f036632b40eb80611c9e0054013880b000202a404183ed1a660efc066801f0075015602a8001000d009600d8061001e0054013807d004a015e1df8d8100ae00ea02ac1b700ca0152004c3ed00c1000600080088067000401940bb8002046205cc001021502ce00087968163000409540878002021a011c001004502be000888c815b000431840ab80022cea054c00111c9029600089288147000449f409f8002241a04ec0010eb9026e0008736813300043b8409580022602049c0011201023e000894e811b00043ef408b800221a2044c001110d021600087f8810700044aa4081800225ea03ec00111ad01be000871880d3000448640638002247a02dc00113410166000897480ab0004476404f8002212a024c0011075011e00088b68073000444a403780022312017c001113100b600088108057000445340298002209a012c001119500760008874802b2244000c029002a013400a8001003a01a401c401d802a332c2b8802915da38c408d40018076158c34e8dad004e011c024802b003a00042b1869f0c0e3af42a1807d09ea013c01281b71015000601480150002099c70882dd182e0bdc10289ef16de0a9c297806300b100ae0298000802b00540144021804211f200ac0010ac61a7c30380270192011c0248015006e2f340db805504f6014c2b1869f019200b4017802b1c22305c17b8003055206ea01bc0150002014c2b1869d1b5a1a94341869f004e0324023802d0fee15a401b802f04be1fec3fa854b098a160c27e870b09b211fc203837b16b100de023800100a6158c34e8dad004e000c00e803a805f150c017864a805b014c2b1869f0c0e150c01c81b3015a28f44d687bd0c95005600080530ac61a7c01380c9008e150c390802d0c9500060238015006e00040164037808e005402d80490002158c34f8607005e2f343fb87e90ff600dc3fa405b802a009c02380490036016c02ec3b309ea13dc433405b8036158c354862f0d3a36b4001803b003a13d4424889305de277200ec7f70ff61fcc48287f4802b00542b1869f008e009c2a1800100de00e40d98eb715da017400e805b095e09843c88573049a038a02dc56300b61a7a037c0470ac61a7c2a1806f0506192c00189ac80df009c2b1869f0c0e3af42a180c90e1a01cc06e806f009e01a401d407d8fee203c5e6883880d301a401483710ae2112c2ad8373162a14f40398e9f01ca0ad4193807b9a220a9a034c04d0051012602387e1003601a403e804900f612042c6407d80f612941ee87c703b61f4a034c7c900fa158c34f86070f9a28f40d9806880fb01ec2528047019201f43b187dd09ea00043e3407d808e) (ReplayFast.packedGroup 4 0x2802d011a00040298003036e0212001c0270002014c00180c9000e26540244001809e006c0168085000200e40018008800f006c00340098092083c04640038ae6000c16e8b0e8007000c0148001005a0974042804f00720bb44d2808c800715cc2ad826700060b7460b8e1109d20bdc05b82a7021a043c69a801d1d1a011a003c01509ea0212001c267005a0214027808d000200e400382e50032070c12785470006005427a86450bee078a003c5670a8e000c35b84f500290016225800b000a1124386800d09a2003c6208f090562262c2658435087603540ec80790222001c0538a03010e0df401e80090115003e78482b1131600ec05c833903b20082006cb43000b112c002804b00363532002c44b085a1034008801b0b62002c1588ea309a614f412280b3004e00140068291017e1aac6ed86c9015a00c2006c0110036017400582b10b0a075c75184d30a5e00044eb80b3015e009c001800501ba1edc007803516be003402a8030802302bc000800301ba002c1b880df0b0a02cc158801b002a01cc4eb81f303ae004c01280551709003e159818f004633d467b80370066003c5f68b72801f0acc0c7802319f5001600580050896032c6208a4b0d1603bc1bb8ac50a7a134a002c0cb0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28063 : (runProg 6 (evenMask 217) (s28063,get4 s28063 0) p28063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h78 h84 h90 h107 h108 h110 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s28063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z5766 u124 124),Z1077,Z1077⟩,⟨(R u120 Z2072 120),Z6904,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3543⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5035 u14 14) u78 78),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1363 u28 28),Z6200,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z7181,Z2404,Z2404⟩,Z3786⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z5266 u124 124),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1591,(R Z6568 u28 28),Z1591,Z1591⟩,⟨(R u23 Z2840 23),Z7463,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R (R Z4104 u14 14) u78 78) u115 115)⟩,⟨⟨Z794,(R Z5462 u124 124),Z794,Z794⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z6794,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R Z7747 u28 28),(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126)⟩,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4959 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z5833 u117 117) u124 124),Z1114,Z1114⟩,⟨Z2143,Z6960,Z2143,Z2143⟩,Z3595⟩,⟨⟨(R u71 Z326 71),(R (R Z5078 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,Z6296,Z1390,Z1390⟩,⟨(R u107 Z2446 107),Z7220,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3860⟩,⟨⟨Z574,(R (R Z5305 u115 115) u124 124),Z574,Z574⟩,⟨Z1635,Z6717,Z1635,Z1635⟩,⟨(R u57 Z2940 57),(R Z7530 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5540 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,Z6817,Z1919,Z1919⟩,(R u126 (R u120 Z3305 120) 126),Z4800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4981 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5968,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7048,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3651⟩,⟨⟨Z387,(R Z5140 u84 84),Z387,Z387⟩,⟨(R Z1471 u30 30),Z6392,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2504 u110 110),Z7273,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3882⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1656,Z6742,Z1656,Z1656⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7589 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4416 u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5652 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1946,(R Z6845 u28 28),Z1946,Z1946⟩,Z3353,(R Z4897 u115 115)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),(R (R Z5004 u14 14) u78 78),(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u57 Z1244 57),Z6044,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2332,Z7121,Z2332,Z2332⟩,Z3713⟩,⟨⟨Z456,(R (R Z5203 u90 90) u115 115),Z456,Z456⟩,⟨(R u126 Z1541 126),Z6476,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2723,Z7412,Z2723,Z2723⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R Z5399 u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1713,Z6763,Z1713,Z1713⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7647 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4572 u115 115)⟩,⟨⟨Z982,Z5725,Z982,Z982⟩,⟨(R u71 Z2018 71),Z6877,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3437,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4944 u14 14) u78 78) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1088,Z5773,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6911,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3566⟩,⟨⟨Z289,(R (R Z5041 u14 14) u78 78),Z289,Z289⟩,⟨Z1369,Z6232,Z1369,Z1369⟩,⟨Z2429,Z7195,Z2429,Z2429⟩,Z3805⟩,⟨⟨(R u107 Z526 107),(R Z5272 u115 115),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1600 u87 87),Z6584,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7494,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4120 u14 14) u78 78)⟩,⟨⟨Z804,(R Z5486 u124 124),Z804,Z804⟩,⟨Z1822,Z6800,Z1822,Z1822⟩,⟨(R Z3235 u64 64),(R Z7753 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R (R Z4739 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4965 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1125 u118 118),(R Z5846 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2162 u44 44),(R Z6972 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3615⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5087 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1426,(R Z6311 u28 28),Z1426,Z1426⟩,⟨Z2463,(R Z7238 u28 28),Z2463,Z2463⟩,Z3864⟩,⟨⟨Z578,(R Z5312 u124 124),Z578,Z578⟩,⟨Z1640,Z6723,Z1640,Z1640⟩,⟨(R u57 Z2947 57),Z7549,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u65 Z851 65),Z5565,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),Z6824,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3319,(R Z4822 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1183 23),Z5984,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7075,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3663⟩,⟨⟨(R u1 Z405 1),(R (R Z5152 u84 84) u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1481,(R Z6412 u28 28),Z1481,Z1481⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7308,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3886⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z5366 u90 90),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z6748,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩,(R Z4452 u115 115)⟩,⟨⟨(R u23 Z924 23),(R Z5662 u100 100),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1957,Z6851,Z1957,Z1957⟩,Z3373,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5010 u14 14) u78 78) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u121 Z1276 121),Z6080,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u110 110),(R Z7130 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3737⟩,⟨⟨Z464,Z5212,Z464,Z464⟩,⟨(R u23 Z1555 23),Z6500,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2740,Z7418,Z2740,Z2740⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u71 Z748 71),(R (R Z5411 u90 90) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u50 50),Z6771,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4630 u115 115)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5731,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z6887,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3446,(R (R Z4924 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R Z5788 u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6932,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3572⟩,⟨⟨Z296,(R (R (R (R Z5052 u14 14) u78 78) u117 117) u124 124),Z296,Z296⟩,⟨Z1375,Z6248,Z1375,Z1375⟩,⟨(R u107 Z2434 107),Z7204,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3823⟩,⟨⟨Z540,Z5285,Z540,Z540⟩,⟨(R Z1605 u87 87),Z6636,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u120 Z2914 120),(R Z7512 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z808 u78 78),(R Z5502 u115 115),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,⟨Z3259,Z7769,Z3259,Z3259⟩,(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4969 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5865 u115 115) u117 117),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6994 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3620⟩,⟨⟨(R u71 Z364 71),(R Z5105 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z6332,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7248 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3874⟩,⟨⟨(R u108 Z582 108),(R (R Z5335 u90 90) u115 115),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1644,Z6730,Z1644,Z1644⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z859,(R (R Z5596 u100 100) u124 124),Z859,Z859⟩,⟨Z1931,Z6832,Z1931,Z1931⟩,Z3323,Z4837⟩⟩,⟨⟨⟨Z87,(R (R (R Z4992 u14 14) u78 78) u100 100),Z87,Z87⟩,⟨(R (R Z1208 u8 8) u56 56),Z6004,(R (R Z1208 u8 8) u56 56),(R (R Z1208 u8 8) u56 56)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u124 124),Z7088,(R (R u108 (R Z2294 u100 100) 108) u124 124),(R (R u108 (R Z2294 u100 100) 108) u124 124)⟩,Z3690⟩,⟨⟨(R u65 Z422 65),(R (R Z5167 u84 84) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,Z6432,Z1490,Z1490⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z7357 u28 28),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z4006⟩,⟨⟨(R Z646 u78 78),(R Z5372 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3029 57),Z7605,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u23 Z935 23),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6858,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3412,(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z5016 u14 14) u78 78) u115 115),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1282 u90 90),Z6136,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z7145,Z2347,Z2347⟩,Z3754⟩,⟨⟨(R Z488 u78 78),(R Z5231 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u23 Z1564 23),Z6516,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2745,Z7437,Z2745,Z2745⟩,(R (R Z4078 u14 14) u78 78)⟩,⟨⟨Z758,Z5423,Z758,Z758⟩,⟨(R u114 Z1755 114),Z6782,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7713,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4668 u124 124)⟩,⟨⟨(R u23 Z1034 23),Z5737,(R u23 Z1034 23),(R u23 Z1034 23)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6891 u28 28),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,Z3472,(R (R Z4929 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5822,Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6940,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3579⟩,⟨⟨(R u71 Z319 71),(R (R Z5071 u84 84) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,Z6272,Z1385,Z1385⟩,⟨(R u107 Z2439 107),Z7214,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3837⟩,⟨⟨Z551,Z5291,Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6708,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2924 120),Z7517,(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u1 Z817 1),Z5513,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6811,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7811,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4975 u14 14) u78 78) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5910,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7011,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3642⟩,⟨⟨(R u71 Z368 71),(R Z5114 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z6356,Z1461,Z1461⟩,⟨(R u108 Z2497 108),Z7258,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3878⟩,⟨⟨(R u108 Z588 108),(R Z5344 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1652,(R Z6738 u28 28),Z1652,Z1652⟩,⟨(R u121 Z2960 121),Z7580,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4372⟩,⟨⟨Z881,(R Z5630 u124 124),Z881,Z881⟩,⟨Z1936,(R Z6839 u28 28),Z1936,Z1936⟩,Z3339,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6028,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2310,Z7102,Z2310,Z2310⟩,Z3707⟩,⟨⟨(R u65 Z431 65),(R Z5193 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,(R Z6456 u28 28),Z1498,Z1498⟩,⟨(R Z2634 u52 52),(R Z7401 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4030 u115 115)⟩,⟨⟨Z651,(R (R Z5392 u90 90) u115 115),Z651,Z651⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3057 121),Z7613,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4536 u115 115)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5712 u115 115),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5029 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u28 28),Z6180,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),Z7153,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3762⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5256 u100 100) u124 124),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1583,(R Z6544 u28 28),Z1583,Z1583⟩,⟨(R (R Z2795 u50 50) u56 56),(R Z7447 u28 28),(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩,(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u15 15),(R Z5439 u117 117),(R (R (R Z782 u8 8) u14 14) u15 15),(R (R (R Z782 u8 8) u14 14) u15 15)⟩,⟨(R Z1760 u100 100),Z6786,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7736 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R Z5749 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u120 Z2059 120),Z6895,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3515,(R (R (R Z4935 u14 14) u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5767,Z1079,Z1079⟩,⟨(R u120 Z2076 120),Z6905,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3547⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z5037 u14 14) u78 78) u115 115),(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,⟨(R Z1364 u28 28),Z6212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z7189,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3789⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z5267,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨Z1592,Z6572,Z1592,Z1592⟩,⟨(R u23 Z2843 23),Z7469,(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R (R (R Z4108 u14 14) u78 78) u117 117)⟩,⟨⟨Z801,Z5463,Z801,Z801⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6795,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R Z3232 u64 64),(R Z7748 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,(R Z5834 u117 117),Z1116,Z1116⟩,⟨(R Z2157 u44 44),(R Z6961 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3596⟩,⟨⟨(R u71 Z327 71),(R (R Z5080 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,Z6300,Z1391,Z1391⟩,⟨Z2451,Z7222,Z2451,Z2451⟩,Z3861⟩,⟨⟨Z575,(R Z5306 u115 115),Z575,Z575⟩,⟨Z1637,Z6718,Z1637,Z1637⟩,⟨(R u57 Z2941 57),Z7532,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5561 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),Z6818,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3306 126),(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4983 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5972,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u107 Z2228 107),Z7050,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3656⟩,⟨⟨(R u1 Z389 1),(R (R Z5144 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),Z6400,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z7275,Z2507,Z2507⟩,Z3883⟩,⟨⟨Z593,(R (R (R Z5361 u90 90) u100 100) u124 124),Z593,Z593⟩,⟨Z1657,Z6743,Z1657,Z1657⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4422 u100 100)⟩,⟨⟨Z917,(R Z5653 u100 100),Z917,Z917⟩,⟨Z1950,(R Z6847 u28 28),Z1950,Z1950⟩,Z3355,(R (R Z4899 u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z5005 u14 14) u78 78),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u57 Z1245 57),Z6052,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z7123,Z2334,Z2334⟩,Z3715⟩,⟨⟨Z460,(R (R Z5204 u90 90) u117 117),Z460,Z460⟩,⟨(R (R Z1547 u78 78) u90 90),Z6484,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2726,(R Z7413 u28 28),Z2726,Z2726⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨(R u71 Z742 71),(R (R Z5401 u90 90) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,Z6764,Z1714,Z1714⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7662,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4582 u124 124)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5727 u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z6884,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3441,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4945 u14 14) u78 78) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1089,(R (R Z5781 u115 115) u124 124),Z1089,Z1089⟩,⟨(R u57 Z2091 57),Z6912,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3568⟩,⟨⟨Z292,(R (R (R (R Z5047 u14 14) u78 78) u115 115) u117 117),Z292,Z292⟩,⟨Z1370,Z6236,Z1370,Z1370⟩,⟨Z2430,Z7197,Z2430,Z2430⟩,Z3806⟩,⟨⟨(R u107 Z529 107),(R Z5273 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1601 u87 87),Z6592,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7496,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z805 u78 78),Z5487,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1825,Z6801,Z1825,Z1825⟩,⟨Z3255,(R Z7754 u28 28),Z3255,Z3255⟩,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4966 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),(R (R Z5848 u117 117) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2164 108),Z6984,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3616⟩,⟨⟨(R u71 Z361 71),(R Z5091 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6312 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2469,Z7240,Z2469,Z2469⟩,Z3866⟩,⟨⟨(R u108 Z579 108),(R (R Z5323 u90 90) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1641,Z6724,Z1641,Z1641⟩,⟨(R u57 Z2948 57),Z7551,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5582 u117 117) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z6829 u28 28),Z1924,Z1924⟩,Z3320,Z4825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4989 u14 14) u78 78) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1184 23),Z5988,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7082,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3672⟩,⟨⟨(R u65 Z415 65),(R (R Z5155 u84 84) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,Z6416,Z1484,Z1484⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7309,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5368 u90 90) u115 115),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u1 Z1666 1),Z6749,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3019 57),(R Z7596 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4464 u124 124)⟩,⟨⟨Z926,(R (R Z5685 u100 100) u124 124),Z926,Z926⟩,⟨Z1963,Z6853,Z1963,Z1963⟩,Z3375,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5011 u14 14) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1277 121),Z6092,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u110 110),(R Z7132 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3739⟩,⟨⟨Z470,Z5214,Z470,Z470⟩,⟨Z1557,Z6504,Z1557,Z1557⟩,⟨Z2741,Z7427,Z2741,Z2741⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z6773,Z1743,Z1743⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7705,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4632 u115 115)⟩,⟨⟨Z1023,(R Z5733 u115 115),Z1023,Z1023⟩,⟨Z2030,Z6888,Z2030,Z2030⟩,Z3469,(R (R (R Z4925 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5818 u115 115),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6933,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3574⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5053 u14 14) u78 78) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1376,Z6252,Z1376,Z1376⟩,⟨Z2435,(R Z7205 u28 28),Z2435,Z2435⟩,Z3830⟩,⟨⟨Z546,(R Z5287 u115 115),Z546,Z546⟩,⟨Z1606,Z6664,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7513,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R Z4152 u84 84)⟩,⟨⟨Z809,(R (R Z5504 u117 117) u124 124),Z809,Z809⟩,⟨Z1879,(R Z6808 u28 28),Z1879,Z1879⟩,⟨Z3260,Z7771,Z3260,Z3260⟩,(R (R (R Z4746 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5871 u117 117) u124 124),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3633⟩,⟨⟨(R u71 Z365 71),(R Z5107 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u84 84) u124 124),Z6340,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u108 Z2485 108),(R Z7250 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3875⟩,⟨⟨(R u108 Z585 108),(R (R Z5338 u90 90) u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1646,Z6734,Z1646,Z1646⟩,⟨(R u121 Z2957 121),Z7573,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z864,(R Z5604 u117 117),Z864,Z864⟩,⟨Z1933,Z6834,Z1933,Z1933⟩,Z3331,(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1223 120),Z6008,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3691⟩,⟨⟨(R u65 Z424 65),(R (R Z5168 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,Z6440,Z1495,Z1495⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7378,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z4010⟩,⟨⟨(R Z647 u78 78),(R (R Z5377 u90 90) u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3031 57),Z7606,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5707 u100 100) u124 124),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6860,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3413,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1296,Z6168,Z1296,Z1296⟩,⟨(R u62 Z2351 62),Z7146,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3757⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5233 u124 124),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1566,Z6524,Z1566,Z1566⟩,⟨(R u62 Z2780 62),(R Z7444 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z777,Z5424,Z777,Z777⟩,⟨Z1756,(R Z6783 u28 28),Z1756,Z1756⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7718,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u23 Z1038 23),(R (R Z5745 u115 115) u124 124),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6892,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,Z3475,(R (R Z4930 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4955 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5828 u115 115) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6948,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3589⟩,⟨⟨(R u71 Z320 71),(R (R Z5073 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1386,Z6276,Z1386,Z1386⟩,⟨(R u107 Z2440 107),Z7216,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3854⟩,⟨⟨Z557,(R Z5293 u115 115),Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6713,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7522 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u1 Z821 1),(R Z5519 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1898,Z6812,Z1898,Z1898⟩,⟨(R u126 Z3293 126),Z7816,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4977 u14 14) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5918,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7017,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3644⟩,⟨⟨(R u71 Z369 71),(R Z5117 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1464,Z6360,Z1464,Z1464⟩,⟨(R u108 Z2498 108),Z7265,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3879⟩,⟨⟨Z589,(R (R Z5347 u90 90) u115 115),Z589,Z589⟩,⟨Z1653,Z6739,Z1653,Z1653⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4392⟩,⟨⟨(R Z887 u50 50),Z5631,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1937,(R Z6840 u28 28),Z1937,Z1937⟩,Z3341,Z4858⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124),Z141,Z141⟩,⟨Z1235,Z6032,Z1235,Z1235⟩,⟨Z2316,Z7106,Z2316,Z2316⟩,Z3708⟩,⟨⟨Z436,(R Z5197 u90 90),Z436,Z436⟩,⟨Z1499,Z6460,Z1499,Z1499⟩,⟨(R Z2635 u52 52),Z7404,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4042 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5393 u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7615,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4540 u117 117)⟩,⟨⟨Z971,(R Z5713 u117 117),Z971,Z971⟩,⟨(R u71 Z2012 71),Z6868,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3425,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5031 u14 14) u78 78) u115 115),Z247,Z247⟩,⟨(R (R Z1314 u28 28) u30 30),Z6184,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z7157,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3763⟩,⟨⟨Z493,Z5258,Z493,Z493⟩,⟨Z1585,(R Z6548 u28 28),Z1585,Z1585⟩,⟨Z2825,(R Z7448 u28 28),Z2825,Z2825⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5441 u124 124),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨(R u126 Z3195 126),(R Z7741 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4732 u124 124)⟩,⟨⟨(R Z1074 u117 117),(R Z5752 u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 Z2064 120),Z6896,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3528,(R (R Z4936 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z5769 u115 115),Z1082,Z1082⟩,⟨(R Z2078 u100 100),Z6906,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3563⟩,⟨⟨Z285,(R (R (R Z5038 u14 14) u78 78) u117 117),Z285,Z285⟩,⟨(R Z1365 u28 28),Z6216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),Z7191,(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,Z3801⟩,⟨⟨Z522,Z5269,Z522,Z522⟩,⟨Z1595,Z6576,Z1595,Z1595⟩,⟨(R u120 Z2859 120),Z7489,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z4114 u14 14) u78 78) u124 124)⟩,⟨⟨Z802,(R Z5468 u115 115),Z802,Z802⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z6796 u28 28),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R Z3233 u64 64),(R Z7749 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,(R Z5837 u124 124),Z1119,Z1119⟩,⟨(R Z2159 u44 44),Z6964,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3613⟩,⟨⟨(R u71 Z329 71),(R (R Z5081 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,Z6304,Z1392,Z1392⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3862⟩,⟨⟨(R u108 Z576 108),(R (R Z5308 u117 117) u124 124),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1638,Z6719,Z1638,Z1638⟩,⟨(R u57 Z2943 57),Z7539,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4256 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5562 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),Z6822,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3317,Z4812⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4984 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1151 23),Z5976,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2233 107),Z7061,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3658⟩,⟨⟨(R u1 Z392 1),(R (R Z5146 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,Z6404,Z1475,Z1475⟩,⟨(R u57 Z2518 57),Z7278,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3884⟩,⟨⟨Z599,(R Z5363 u90 90),Z599,Z599⟩,⟨Z1658,Z6745,Z1658,Z1658⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4424 u100 100)⟩,⟨⟨(R u23 Z918 23),(R Z5656 u100 100),(R u23 Z918 23),(R u23 Z918 23)⟩,⟨Z1951,Z6848,Z1951,Z1951⟩,Z3359,(R Z4900 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R (R Z5007 u14 14) u78 78) u115 115),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u57 Z1248 57),Z6060,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z7127,Z2336,Z2336⟩,Z3733⟩,⟨⟨(R Z461 u14 14),(R (R Z5206 u90 90) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,⟨Z2729,Z7415,Z2729,Z2729⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5402 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,Z6766,Z1723,Z1723⟩,⟨Z3124,Z7668,Z3124,Z3124⟩,(R Z4584 u124 124)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5728 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6885,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3443,(R (R Z4922 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5782 u115 115),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6916,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3569⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1372,Z6240,Z1372,Z1372⟩,⟨(R u107 Z2432 107),Z7202,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3808⟩,⟨⟨(R u107 Z535 107),(R Z5275 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1603 u87 87),Z6600,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7502 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z806 u78 78),(R Z5490 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1831,Z6805,Z1831,Z1831⟩,⟨Z3257,(R Z7760 u28 28),Z3257,Z3257⟩,(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4967 u14 14) u78 78) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),(R Z5849 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2177 108),Z6985,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3618⟩,⟨⟨(R u71 Z362 71),(R (R Z5097 u84 84) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6316,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7241,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3868⟩,⟨⟨Z580,(R (R Z5325 u90 90) u124 124),Z580,Z580⟩,⟨Z1642,Z6725,Z1642,Z1642⟩,⟨(R u121 Z2954 121),Z7552,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R u65 Z854 65),(R Z5583 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6830,Z1925,Z1925⟩,Z3321,Z4828⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4990 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1187 23),(R Z5992 u28 28),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7084,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3675⟩,⟨⟨(R u65 Z418 65),(R Z5156 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z6424,Z1485,Z1485⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7322 u28 28),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z641,(R (R Z5369 u90 90) u117 117),Z641,Z641⟩,⟨(R u1 Z1672 1),Z6750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3020 57),Z7598,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4472 u100 100)⟩,⟨⟨(R u23 Z928 23),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6856,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3376,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5013 u14 14) u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1279 121),Z6100,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),(R Z7136 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3750⟩,⟨⟨Z481,(R Z5220 u124 124),Z481,Z481⟩,⟨Z1560,Z6508,Z1560,Z1560⟩,⟨Z2743,(R Z7434 u28 28),Z2743,Z2743⟩,(R (R Z4072 u14 14) u78 78)⟩,⟨⟨(R u71 Z751 71),(R (R Z5414 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1744 114),Z6776,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7707,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4644 u124 124)⟩,⟨⟨(R u23 Z1025 23),(R Z5734 u117 117),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z2041,Z6889,Z2041,Z2041⟩,Z3470,(R (R Z4926 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4952 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5819 u117 117),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3575⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5056 u14 14) u78 78) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1379,(R Z6256 u28 28),Z1379,Z1379⟩,⟨Z2437,Z7208,Z2437,Z2437⟩,Z3833⟩,⟨⟨Z547,(R Z5288 u117 117),Z547,Z547⟩,⟨Z1614,Z6672,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7514,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z810 u78 78),(R Z5505 u117 117),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6809,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z3261,Z7777,Z3261,Z3261⟩,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4972 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5886,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3635⟩,⟨⟨(R u71 Z366 71),(R Z5108 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),Z6348,(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨(R u108 Z2487 108),(R Z7252 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3876⟩,⟨⟨Z586,(R Z5341 u90 90),Z586,Z586⟩,⟨Z1649,Z6735,Z1649,Z1649⟩,⟨(R u121 Z2958 121),Z7577,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4354 u117 117)⟩,⟨⟨Z866,(R Z5606 u124 124),Z866,Z866⟩,⟨Z1934,Z6836,Z1934,Z1934⟩,Z3333,(R Z4854 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1224 120),Z6012,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2297,(R Z7097 u28 28),Z2297,Z2297⟩,Z3692⟩,⟨⟨(R u65 Z427 65),(R (R Z5170 u84 84) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,Z6448,Z1496,Z1496⟩,⟨Z2632,Z7398,Z2632,Z2632⟩,Z4018⟩,⟨⟨(R Z649 u78 78),(R (R Z5380 u90 90) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3033 57),Z7607,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4524⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z5709,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6862,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3415,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5019 u14 14) u78 78) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6172,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),Z7147,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3759⟩,⟨⟨(R Z490 u90 90),Z5239,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u23 Z1568 23),Z6532,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u62 Z2781 62),(R Z7445 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R Z5429 u124 124),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨(R u114 Z1757 114),Z6784,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z3181 62),(R Z7733 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z1054,(R Z5746 u115 115),Z1054,Z1054⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6893,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,Z3489,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4956 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R (R Z5830 u115 115) u124 124),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6950,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3591⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z6284,Z1388,Z1388⟩,⟨Z2441,(R Z7217 u28 28),Z2441,Z2441⟩,Z3858⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5294 u117 117),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1633,Z6714,Z1633,Z1633⟩,⟨(R u57 Z2938 57),(R Z7524 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4212⟩,⟨⟨(R u1 Z823 1),(R (R Z5530 u100 100) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z6813,Z1899,Z1899⟩,⟨(R u126 Z3294 126),Z7822,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4795 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4978 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5956,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7043 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3645⟩,⟨⟨(R u71 Z370 71),(R (R Z5123 u84 84) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R Z6364 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2499 108),Z7266,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3880⟩,⟨⟨(R u108 Z590 108),(R (R Z5348 u90 90) u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1654,Z6740,Z1654,Z1654⟩,⟨(R u121 Z2962 121),Z7583,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4404 u115 115)⟩,⟨⟨(R u114 Z897 114),(R Z5646 u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1940,(R Z6841 u28 28),Z1940,Z1940⟩,Z3351,Z4867⟩⟩,⟨⟨⟨Z157,(R (R (R Z5001 u14 14) u78 78) u100 100),Z157,Z157⟩,⟨(R u57 Z1239 57),Z6036,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,Z7111,Z2318,Z2318⟩,Z3710⟩,⟨⟨Z440,(R Z5200 u90 90),Z440,Z440⟩,⟨(R u126 Z1530 126),Z6468,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2638 u52 52),Z7406,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u71 Z736 71),(R (R Z5395 u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z6759,Z1706,Z1706⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7618,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4548 u124 124)⟩,⟨⟨Z973,(R Z5715 u124 124),Z973,Z973⟩,⟨(R u71 Z2013 71),Z6869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3427,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z5032 u14 14) u78 78) u117 117),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨Z1341,Z6188,Z1341,Z1341⟩,⟨(R u62 Z2365 62),Z7158,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3764⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5260,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1586,(R Z6552 u28 28),Z1586,Z1586⟩,⟨Z2836,(R Z7450 u28 28),Z2836,Z2836⟩,(R (R Z4096 u14 14) u78 78)⟩,⟨⟨Z790,(R (R Z5452 u100 100) u124 124),Z790,Z790⟩,⟨Z1768,Z6792,Z1768,Z1768⟩,⟨(R u126 Z3199 126),(R Z7742 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z5761,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u120 Z2070 120),Z6900,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3530,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1083,(R Z5772 u124 124),Z1083,Z1083⟩,⟨Z2083,Z6909,Z2083,Z2083⟩,Z3564⟩,⟨⟨Z286,(R (R (R Z5040 u14 14) u78 78) u124 124),Z286,Z286⟩,⟨Z1368,Z6224,Z1368,Z1368⟩,⟨(R u107 Z2428 107),(R Z7192 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3803⟩,⟨⟨(R u107 Z523 107),Z5270,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1598,Z6580,Z1598,Z1598⟩,⟨(R (R (R Z2877 u87 87) u115 115) u117 117),(R Z7491 u28 28),(R (R (R Z2877 u87 87) u115 115) u117 117),(R (R (R Z2877 u87 87) u115 115) u117 117)⟩,(R (R (R Z4116 u14 14) u78 78) u124 124)⟩,⟨⟨Z803,(R Z5484 u117 117),Z803,Z803⟩,⟨Z1819,Z6797,Z1819,Z1819⟩,⟨(R Z3234 u64 64),(R Z7751 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4964 u14 14) u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u118 118),(R (R Z5845 u115 115) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2161,Z6966,Z2161,Z2161⟩,Z3614⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1393,Z6308,Z1393,Z1393⟩,⟨Z2458,Z7233,Z2458,Z2458⟩,Z3863⟩,⟨⟨Z577,(R Z5309 u117 117),Z577,Z577⟩,⟨Z1639,Z6720,Z1639,Z1639⟩,⟨(R u57 Z2944 57),Z7547,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4264 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5564 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),Z6823,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3318,Z4813⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5980,Z1182,Z1182⟩,⟨(R u107 Z2241 107),(R Z7072 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3661⟩,⟨⟨(R u1 Z398 1),(R Z5150 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,Z6408,Z1476,Z1476⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7297 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3885⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z5365 u90 90),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1659,Z6747,Z1659,Z1659⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4432⟩,⟨⟨(R u23 Z922 23),(R (R Z5661 u100 100) u124 124),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1954,Z6849,Z1954,Z1954⟩,Z3372,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u8 8),(R (R (R Z5008 u14 14) u78 78) u117 117),(R (R Z166 u3 3) u8 8),(R (R Z166 u3 3) u8 8)⟩,⟨(R u121 Z1274 121),Z6068,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z7128 u28 28),Z2339,Z2339⟩,Z3735⟩,⟨⟨(R Z462 u14 14),(R Z5207 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1554,(R Z6496 u28 28),Z1554,Z1554⟩,⟨Z2735,Z7416,Z2735,Z2735⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,Z6768,Z1734,Z1734⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7689 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4624⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5730 u124 124),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6886,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3445,(R (R Z4923 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),(R Z5785 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2115 121),Z6918,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3570⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5050 u14 14) u78 78) u115 115),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1373,Z6244,Z1373,Z1373⟩,⟨(R u107 Z2433 107),Z7203,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3813⟩,⟨⟨(R u107 Z538 107),Z5276,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1604 u87 87),Z6632,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u120 Z2913 120),Z7503,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z807 u78 78),(R Z5492 u124 124),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6806,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3258,(R Z7762 u28 28),Z3258,Z3258⟩,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4968 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),(R Z5852 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6993 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3619⟩,⟨⟨(R u71 Z363 71),(R Z5104 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1443 u90 90) u124 124),Z6328,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7243,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3873⟩,⟨⟨(R u108 Z581 108),(R Z5332 u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1643,Z6726,Z1643,Z1643⟩,⟨(R u121 Z2955 121),Z7560,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4296 u90 90) u115 115)⟩,⟨⟨(R u65 Z856 65),(R Z5586 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z6831,Z1928,Z1928⟩,Z3322,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z6000,Z1193,Z1193⟩,⟨(R u108 Z2281 108),(R Z7085 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3689⟩,⟨⟨(R u65 Z421 65),(R Z5165 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,Z6428,Z1487,Z1487⟩,⟨(R u114 Z2596 114),(R Z7355 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,(R Z3978 u84 84)⟩,⟨⟨Z644,(R (R Z5371 u90 90) u124 124),Z644,Z644⟩,⟨(R u65 Z1689 65),Z6751,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3022 57),Z7604,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u23 Z930 23),(R (R Z5701 u100 100) u115 115),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R Z1972 u110 110),Z6857,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3380,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5014 u14 14) u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u121 Z1280 121),Z6108,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),Z7138,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3753⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5224,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u23 Z1562 23),Z6512,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2744,Z7436,Z2744,Z2744⟩,(R (R (R Z4074 u14 14) u78 78) u100 100)⟩,⟨⟨Z754,(R (R Z5417 u90 90) u124 124),Z754,Z754⟩,⟨(R u114 Z1746 114),Z6780,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7711,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4666 u124 124)⟩,⟨⟨Z1032,(R Z5736 u124 124),Z1032,Z1032⟩,⟨(R (R Z2052 u8 8) u39 39),Z6890,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3471,(R (R Z4927 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4953 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5821 u124 124),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6939,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3578⟩,⟨⟨(R u71 Z318 71),(R (R Z5057 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,Z6260,Z1384,Z1384⟩,⟨(R u107 Z2438 107),Z7210,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3835⟩,⟨⟨Z548,(R Z5290 u124 124),Z548,Z548⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6680,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7515,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5508 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6810,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z3263,Z7809,Z3263,Z3263⟩,(R (R (R Z4749 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4974 u14 14) u78 78) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5890,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7009,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3641⟩,⟨⟨(R u71 Z367 71),(R (R Z5113 u84 84) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1447,Z6352,Z1447,Z1447⟩,⟨Z2489,(R Z7256 u28 28),Z2489,Z2489⟩,Z3877⟩,⟨⟨(R u108 Z587 108),(R Z5342 u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1650,Z6737,Z1650,Z1650⟩,⟨(R u121 Z2959 121),(R Z7578 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4364 u124 124)⟩,⟨⟨Z875,(R Z5612 u115 115),Z875,Z875⟩,⟨Z1935,Z6838,Z1935,Z1935⟩,Z3337,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4997 u14 14) u78 78) u100 100) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1228 120),Z6020,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2304,Z7100,Z2304,Z2304⟩,Z3696⟩,⟨⟨(R u65 Z430 65),(R (R Z5176 u84 84) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,Z6452,Z1497,Z1497⟩,⟨Z2633,Z7400,Z2633,Z2633⟩,Z4022⟩,⟨⟨(R Z650 u78 78),(R Z5390 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7611,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4528⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z5710,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3422,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5020 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6176,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z7152,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3760⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5243 u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1580,(R Z6536 u28 28),Z1580,Z1580⟩,⟨(R u62 Z2792 62),(R Z7446 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u15 15),Z5435,(R (R (R Z780 u8 8) u14 14) u15 15),(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨(R u114 Z1758 114),Z6785,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z3191 62),(R Z7734 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4714 u117 117) u124 124)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5748 u117 117) u124 124),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,Z3512,(R (R (R Z4933 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4958 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R Z5831 u115 115),Z1113,Z1113⟩,⟨Z2136,Z6954,Z2136,Z2136⟩,Z3593⟩,⟨⟨(R u71 Z324 71),(R (R Z5077 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,Z6292,Z1389,Z1389⟩,⟨(R u107 Z2444 107),Z7219,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3859⟩,⟨⟨Z573,(R Z5296 u124 124),Z573,Z573⟩,⟨Z1634,Z6716,Z1634,Z1634⟩,⟨(R u57 Z2939 57),(R Z7526 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4216⟩,⟨⟨(R u65 Z840 65),(R Z5538 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z6815,Z1902,Z1902⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7824,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4980 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5964,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7046,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3647⟩,⟨⟨Z386,(R (R (R Z5136 u84 84) u100 100) u124 124),Z386,Z386⟩,⟨(R Z1470 u30 30),Z6368,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2500,Z7267,Z2500,Z2500⟩,Z3881⟩,⟨⟨(R u108 Z591 108),(R Z5351 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1655,Z6741,Z1655,Z1655⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u114 Z909 114),(R (R Z5648 u117 117) u124 124),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1945,(R Z6843 u28 28),Z1945,Z1945⟩,Z3352,(R Z4881 u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z5002 u14 14) u78 78),Z161,Z161⟩,⟨(R u57 Z1242 57),Z6040,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,(R Z7118 u28 28),Z2320,Z2320⟩,Z3712⟩,⟨⟨Z450,(R Z5201 u90 90),Z450,Z450⟩,⟨(R u126 Z1535 126),Z6472,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2722,Z7410,Z2722,Z2722⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R Z5398 u90 90) u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7633 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4570 u115 115)⟩,⟨⟨Z976,Z5716,Z976,Z976⟩,⟨(R u71 Z2016 71),Z6875,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430,(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z5034 u14 14) u78 78) u124 124),(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨Z1358,Z6192,Z1358,Z1358⟩,⟨Z2401,Z7166,Z2401,Z2401⟩,Z3784⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5261,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1589,(R Z6560 u28 28),Z1589,Z1589⟩,⟨(R u23 Z2838 23),Z7461,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R (R Z4102 u14 14) u78 78) u115 115)⟩,⟨⟨Z791,(R Z5460 u117 117),Z791,Z791⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z6793,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u126 Z3203 126),(R Z7743 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z5763 u115 115),Z1076,Z1076⟩,⟨Z2071,Z6903,Z2071,Z2071⟩,Z3531,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28063 ok28063)
